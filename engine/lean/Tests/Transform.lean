import EurekaEngine.Transform

open Lean EurekaEngine

namespace Tests

private def initBase (env : Environment) : IO BaseEnv := do
  let input := Parser.mkInputContext "import Init\n" "<header>"
  let (header, _, _) ← Parser.parseHeader input
  return { name := "core", headerText := "import Init", imports := Elab.headerToImports header, env }

private def transform (base : BaseEnv) (tool : Tool) (source : String)
    (opts : List (String × Json) := []) : IO Json := do
  match ← (tool base (Json.mkObj (("content", toJson source) :: opts)) none).run with
  | .ok r => return r
  | .error e => throw <| IO.userError s!"transformation failed: {e.toJson}"

private def output (r : Json) : IO String := do
  let msgs ← IO.ofExcept (r.getObjVal? "lean_messages")
  let src ← IO.ofExcept (r.getObjValAs? String "content")
  let errs ← IO.ofExcept (msgs.getObjValAs? (Array String) "errors")
  unless errs.isEmpty do throw <| IO.userError s!"{errs}\n{src}"
  return src

def sourceTransforms (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\n"
  let macroDecl := "macro \"lemma\" n:ident bs:bracketedBinder* \":\" t:term \":=\" p:term : command =>\n" ++
    "  `(theorem $n $bs* : $t := $p)\n"
  let source := header ++ macroDecl ++ "namespace T\ndef untouched := 7\n" ++
    "theorem first : True := trivial\ntheorem second : True := first\nend T\n"
  let selected := [("names", toJson #["T.second"])]
  let asLemma ← output (← transform base theorem2lemma source selected)
  unless asLemma == source.replace "theorem second" "lemma second" do throw <| IO.userError asLemma
  let restored ← output (← transform base theorem2lemma source (("target", toJson "theorem") :: selected))
  unless restored == source do throw <| IO.userError restored

  let proof := header ++ "namespace T\naxiom given : True\nstructure Point where\n  n : Nat\n" ++
    "def data (n : Nat) := (n, true)\ntheorem proved : True := trivial\nend T\n"
  let replaced ← output (← transform base theorem2sorry proof [("theorems_only", toJson false)])
  let compiled ← process base {} (replaced ++ "example : Nat → Nat × Bool := T.data\nexample : T.Point := ⟨2⟩\n")
  for n in [`T.proved, `T.data] do
    let some value := (compiled.state.env.find? n).bind constValue? | throw <| IO.userError replaced
    unless value.hasSorry && !compiled.hasErrors do throw <| IO.userError s!"{n}: {replaced}"
  let selectedProof ← output (← transform base theorem2sorry proof [("names", toJson #["proved"])])
  unless selectedProof == proof.replace "proved : True := trivial" "proved : True := sorry" do
    throw <| IO.userError selectedProof

  let inferred := header ++ "theorem task (n : Nat) : n = n := by\n  have h := Eq.refl n\n  exact h\n"
  let typed := header ++ "theorem task : True := have h : True := trivial; h\n"
  for (src, expected) in [(inferred, inferred.replace ":= Eq.refl n" ": n = n := sorry"),
                          (typed, typed.replace ":= trivial;" ":= sorry;")] do
    let actual ← output (← transform base have2sorry src)
    unless actual == expected do throw <| IO.userError actual

def eraseLocalProofs (env : Environment) : IO Unit := do
  let base ← initBase env
  let header := "import Init\ntheorem demo : True := "
  let signature := "(have P := True; P)"
  let cases := [
    ("by\n  have h : " ++ signature ++ " := trivial\n  exact h",
     "by\n  have h : " ++ signature ++ " := sorry\n  exact h"),
    ("have h : " ++ signature ++ " := trivial; have j : True := h; j",
     "have h : " ++ signature ++ " := sorry; have j : True := sorry; j"),
    ("by\n  have f (h : " ++ signature ++ ") : True := h\n  exact f trivial",
     "by\n  have f (h : " ++ signature ++ ") : True := sorry\n  exact f trivial"),
    ("by\n  have ⟨h, _⟩ : " ++ signature ++ " ∧ True := ⟨trivial, trivial⟩\n  exact h",
     "by\n  have ⟨h, _⟩ : " ++ signature ++ " ∧ True := sorry\n  exact h"),
    ("by\n  have f : Bool → " ++ signature ++ "\n    | true => trivial\n    | false => trivial\n  exact f true",
     "by\n  have f : Bool → " ++ signature ++ "\n    := sorry\n  exact f true"),
    ("have h : True := (by have inner := trivial; exact inner); h",
     "have h : True := sorry; h")]
  for (body, expected) in cases do
    let actual ← output (← transform base have2sorry (header ++ body ++ "\n"))
    unless actual == header ++ expected ++ "\n" do
      throw <| IO.userError s!"unexpected local proof replacement:\n{actual}"

def normalization (env : Environment) : IO Unit := do
  let base ← initBase env
  let source := "import Init\nnamespace A\ndef seven := 7\nend A\nopen A\ndef read := seven\n"
  let run (src : String) (passes : Array String) (failsafe := true) :=
    transform base normalize src [("normalizations", toJson passes), ("failsafe", toJson failsafe)]
  let failed ← run source #["remove_opens"] false
  let failedMsgs ← IO.ofExcept (failed.getObjVal? "lean_messages")
  unless !(← IO.ofExcept (failedMsgs.getObjValAs? (Array String) "errors")).isEmpty do
    throw <| IO.userError "removing open A should leave seven unresolved"
  let rolledBack ← run source #["remove_opens"]
  unless (← output rolledBack) == source && (← IO.ofExcept (rolledBack.getObjVal? "normalize_stats")) == Json.mkObj [] do
    throw <| IO.userError s!"failsafe lost the original source: {rolledBack}"
  let normalized ← run source #["remove_sections", "remove_opens", "expand_decl_names"]
  let repaired ← output normalized
  let expected := Json.mkObj [("remove_sections", toJson 2), ("remove_opens", toJson 1), ("expand_decl_names", toJson 1)]
  unless (← IO.ofExcept (normalized.getObjVal? "normalize_stats")) == expected do
    throw <| IO.userError s!"wrong pass counts: {normalized}"
  unless !(← process base {} (repaired ++ "example : read = 7 := rfl")).hasErrors do throw <| IO.userError repaired
  let docs := "import Init\n/-! Module -/\nopen _root_.Nat\nopen _root_.Nat\n/-- Claim -/\ntheorem yes : True := trivial\n"
  let docsResult ← run docs #["normalize_doc_comments", "normalize_module_comments", "remove_duplicates"]
  let docsExpected := docs.replace "/-!" "/-" |>.replace "/--" "/-" |>.replace "open _root_.Nat\nopen _root_.Nat" "open _root_.Nat"
  unless (← output docsResult) == docsExpected do throw <| IO.userError s!"{docsResult}"

  let notationSrc := "import Init\nnamespace Choice\nscoped notation \"SEVEN\" => (7 : Nat)\nend Choice\n" ++
    "open Choice\ndef a := SEVEN\ndef b := ( SEVEN )\n"
  let expanded ← run notationSrc #["remove_opens", "expand_scoped_notations", "expand_decl_names"]
  let expandedSrc ← output expanded
  let counts ← IO.ofExcept (expanded.getObjVal? "normalize_stats")
  unless (← IO.ofExcept (counts.getObjValAs? Nat "expand_scoped_notations")) == 2 &&
      !(← process base {} (expandedSrc ++ "example : a = 7 ∧ b = 7 := ⟨rfl, rfl⟩")).hasErrors do
    throw <| IO.userError s!"scoped notation lost its meaning: {expanded}"
  let scopedOpen := "import Init\nnamespace V\ndef x := 7\nend V\nopen V in def read := x\n"
  let split ← run scopedOpen #["split_open_in_commands"]
  unless (← output split) == scopedOpen.replace "open V in " "open V\n" do throw <| IO.userError s!"{split}"
  let invalid := Json.mkObj [("content", toJson source), ("normalizations", toJson #["typo"])]
  let .error (.user _) ← (normalize base invalid none).run | throw <| IO.userError "unrecognized pass accepted"
  let badTarget := Json.mkObj [("content", toJson source), ("target", toJson "def")]
  let .error (.user _) ← (theorem2lemma base badTarget none).run | throw <| IO.userError "invalid target accepted"

def normalizationScopes (env : Environment) : IO Unit := do
  let base ← initBase env
  let run (source : String) (passes : Array String) :=
    transform base normalize source [("normalizations", toJson passes)]
  let group := "namespace Ω\nopen _root_.Nat\nopen _root_.Nat\n"
  let source := "import Init\n" ++ group ++ "def first := succ 0\nend Ω\n" ++ group ++
    "def second := succ first\nend Ω\n"
  let dedup ← run source #["remove_duplicates"]
  let expected := source.replace "open _root_.Nat\nopen _root_.Nat\n" "open _root_.Nat\n"
  unless (← output dedup) == expected &&
      (← IO.ofExcept (dedup.getObjVal? "normalize_stats")) == Json.mkObj [("remove_duplicates", toJson 2)] do
    throw <| IO.userError s!"duplicate removal changed the scope of a declaration: {dedup}"

  let disabled := "set_option autoImplicit false\n"
  let enabled := "set_option autoImplicit true\n"
  let options := "import Init\n" ++ disabled ++ disabled ++ enabled ++
    "def before (x : α) := x\n" ++ disabled ++ "def after := 1\n"
  let optionResult ← run options #["remove_duplicates"]
  unless (← output optionResult) == options.replace (disabled ++ disabled) disabled do
    throw <| IO.userError s!"the later option setting must take effect: {optionResult}"
  let reopened := "import Init\nnamespace Ω\ndef first := 1\nend Ω\nnamespace Ω\ndef second := 2\nend Ω\n"
  unless (← output (← run reopened #["remove_duplicates"])) == reopened do
    throw <| IO.userError "deduplication silently moved the second declaration to the root namespace"
  let nested := "import Init\nnamespace A.A\ndef deep := 8\nend A.A\nopen A\nopen A\ndef value := deep\nopen _root_.Nat\nopen _root_.Nat\n"
  let dedup ← run nested #["remove_duplicates"]
  unless (← output dedup) == nested.replace "open _root_.Nat\nopen _root_.Nat\n" "open _root_.Nat\n" do
    throw <| IO.userError s!"two opens with the same spelling resolved to different namespaces: {dedup}"
  let invalid := "import Init\nopen NoSuchNamespace\nopen NoSuchNamespace\n"
  let rejected ← run invalid #["remove_duplicates"]
  let msgs ← IO.ofExcept (rejected.getObjValAs? Msgs "lean_messages")
  unless (← IO.ofExcept (rejected.getObjValAs? String "content")) == invalid && msgs.errors.size == 2 do
    throw <| IO.userError s!"duplicate removal swallowed a diagnostic: {rejected}"
  let noBody := "import Init\nopen Nat in open List\ndef untouched := 0\n"
  unless (← output (← run noBody #["remove_opens"])) == noBody.replace "open Nat in open List\n" "" do
    throw <| IO.userError "an inner open escaped into the rest of the file"

  let header := "import Init\nset_option autoImplicit false\n"
  let guardCmd := "set_option autoImplicit true in\n"
  let body := "open Nat in\ndef keep (x : α) := x\n"
  for outer in ["", "open List in\nopen Option in\n"] do
    let result ← run (header ++ outer ++ guardCmd ++ body) #["remove_opens"]
    let msgs ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
    let line := if outer.isEmpty then 4 else 6
    unless (← output result) == header ++ guardCmd ++ body &&
        msgs.warnings.any (fun w => (w.splitOn s!"line {line})").length == 2) do
      throw <| IO.userError s!"expected to retain the command-local option and report the nested open: {result}"
    let stats := if outer.isEmpty then Json.mkObj [] else Json.mkObj [("remove_opens", toJson 1)]
    unless (← IO.ofExcept (result.getObjVal? "normalize_stats")) == stats do
      throw <| IO.userError s!"wrong count for the removable outer chain: {result}"

  let raw := "import Init\n/- a comment\n\n\nwith paragraphs -/\ndef text := \"α\n\n\nβ\"\n"
  unless (← output (← run raw #[])) == raw do throw <| IO.userError "no-op normalization rewrote a string or comment"
  let original := raw ++ "open Nat\ndef one := succ 0"
  let rollback ← run original #["remove_opens"]
  unless (← output rollback) == original &&
      (← IO.ofExcept (rollback.getObjVal? "normalize_stats")) == Json.mkObj [] do
    throw <| IO.userError s!"failed normalization did not return the original source: {rollback}"

end Tests
