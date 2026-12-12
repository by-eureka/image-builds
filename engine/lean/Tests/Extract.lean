import EurekaEngine.Extract

open Lean EurekaEngine

namespace Tests

private def extractResult (base : BaseEnv) (tool : Tool) (source : String)
    (options : List (String × Json) := []) : IO Json := do
  match ← (tool base (Json.mkObj (("content", toJson source) :: options)) none).run with
  | .ok r => pure r
  | .error e => throw <| IO.userError e.toJson.compress

def extraction (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let source := "import Init\nnamespace A\ndef num : Nat := 2\n" ++
    "theorem pair : num = 2 ∧ True := by\n  constructor\n  · rfl\n  · trivial\n" ++
    "theorem later : num + 1 = 3 := sorry\nattribute [simp] later\nend A"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    let d ← IO.ofExcept (docs.getObjVal? "A.pair")
    let content ← IO.ofExcept (d.getObjValAs? String "content")
    let compiled ← process base {} content
    unless compiled.state.env.contains `A.pair && compiled.state.env.contains `A.num &&
        !compiled.state.env.contains `A.later && !compiled.cmds.any (fun c => c.messages.any (·.severity == .error)) do
      throw <| IO.userError s!"extracted file has the wrong declarations or errors: {content}"
    let deps ← IO.ofExcept (d.getObjValAs? (Array String) "local_type_dependencies")
    let tokens ← IO.ofExcept (d.getObjValAs? (Array String) "tokens")
    let actions ← IO.ofExcept (d.getObjValAs? Nat "proof_length")
    let unfinished ← IO.ofExcept ((← IO.ofExcept (docs.getObjVal? "A.later")).getObjValAs? Bool "is_sorry")
    unless deps.contains "A.num" && tokens.contains "constructor" && actions ≥ 3 && unfinished do
      throw <| IO.userError s!"wrong dependency, tokens, tactic count or proof status: {d}"
  let original ← process base {} ("def extra := 7\n" ++ source.replace "import Init\n" "")
  let declarations ← collectDecls original
  let some pair := declarations.find? (·.userName == `A.pair) | throw <| IO.userError "missing pair"
  let token ← IO.CancelToken.new
  token.set
  let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
    (tryLeanIO 0.125 (sourceDependencies original (some token))).run
    | throw <| IO.userError "an interrupted dependency index returned a result"
  let index ← sourceDependencies original
  let withExtra := selfContained original pair #[`extra] index
  unless (withExtra.splitOn "def extra").length == 2 do throw <| IO.userError "missing the requested local dependency"
  let opts : ExtractOptions := {
    names? := none, indices? := none, elaborateProofs := true, dependenciesOnly := false
    elaborate := true, theoremsOnly := false, ppOptions := {} }
  let doc ← documentOf original declarations pair opts false false
  let ordinary ← IO.ofExcept (doc.getObjValAs? String "content")
  unless (ordinary.splitOn "def extra").length == 1 do throw <| IO.userError "unrelated definition in standalone output"
  for options in [[("names", toJson #["A.pair"])], [("dependencies_only", toJson true)],
                  [("elaborate_proofs", toJson false)], [("elaborate", toJson false)]] do
    let result ← extractResult base extractDecls source options
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    let d ← IO.ofExcept (docs.getObjVal? "A.pair")
    unless (← IO.ofExcept (d.getObjValAs? String "content")).isEmpty do
      throw <| IO.userError s!"unexpected source for {(Json.mkObj options).compress}"
  for (src, expected) in [("", #[0]), ("α\n", #[2, 3]), ("a\r\nβ", #[1, 5])] do
    unless lineEnds src == expected do throw <| IO.userError s!"incorrect UTF-8 line ends for {src}"
  let states ← extractResult base extractProofStates source
  let rows ← IO.ofExcept (states.getObjValAs? (Array Json) "proof_states")
  let goals ← rows.mapM fun r => IO.ofExcept (r.getObjValAs? String "proof_state")
  unless goals.contains "no goals" && goals.any (fun s => (s.splitOn "⊢ True").length > 1) &&
      !(← IO.ofExcept (states.getObjValAs? Bool "truncated")) do
    throw <| IO.userError s!"missing intermediate or final proof state: {rows}"

def extractionSyntacticShadowing (base : BaseEnv) : IO Unit := do
  let source := "import Init\ndef count : Nat := 17\n" ++
    "theorem bound (count : Nat) : count = count := rfl\n" ++
    "theorem unused (count : Nat) : True := trivial\n" ++
    "theorem imported (id : Nat) : id = id := rfl\n" ++
    "theorem mixed (count : Nat) : count + _root_.count = count + 17 := rfl\n" ++
    "theorem localLet : True := by\n  let count := true\n" ++
    "  have h : count = true := rfl\n  trivial\n" ++
    "theorem dropped : True := by\n  guard_expr count = count\n  trivial\n" ++
    "theorem witness : True := trivial\n" ++
    "theorem sharedSite : (True → True) ∧ True := by\n" ++
    "  constructor\n  all_goals\n    try intro witness\n    exact witness\n" ++
    "theorem sharedSiteReversed : True ∧ (True → True) := by\n" ++
    "  constructor\n  all_goals\n    try intro witness\n    exact witness\n" ++
    "def Left.member : Nat := 7\ndef Right.member : Bool := true\n" ++
    "open Left Right in def singleGlobal : Nat := member\n" ++
    "open Left Right in\n" ++
    "theorem overloaded : (∃ n : Nat, n = n) ∧ (∃ b : Bool, b = b) := by\n" ++
    "  constructor\n  all_goals exact ⟨member, rfl⟩\n"
  let processed ← process base {} source
  let messages ← processed.leanMessages
  unless messages.errors.isEmpty do
    throw <| IO.userError s!"shadowing fixture failed to elaborate: {messages.errors}"
  let decls ← collectDecls processed
  for (name, expected) in [(`bound, #[]), (`unused, #[]), (`imported, #[]),
      (`mixed, #[`count]), (`localLet, #[]), (`dropped, #[`count]), (`sharedSite, #[`witness]),
      (`sharedSiteReversed, #[`witness]), (`singleGlobal, #[`Left.member]),
      (`overloaded, #[`Left.member, `Right.member])] do
    let some decl := decls.find? (·.userName == name)
      | throw <| IO.userError s!"missing fixture declaration {name}"
    let (localDeps, externalDeps) := syntacticDeps decl
    unless localDeps.size == expected.size && expected.all (localDeps.contains ·) &&
        !externalDeps.contains ``id do
      throw <| IO.userError s!"wrong syntactic dependencies for {name}: {localDeps}, {externalDeps}"

def extractionNumeralTypes (base : BaseEnv) : IO Unit := do
  let source := "import Init\ntheorem answer : (1 : Int) - 2 ≠ 0 := by decide\n"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    let doc ← IO.ofExcept (docs.getObjVal? "answer")
    let type ← IO.ofExcept (doc.getObjValAs? String "type")
    let checked ← process base {} ("import Init\nexample : " ++ type ++ " := by decide\n")
    if checked.hasErrors then throw <| IO.userError s!"could not prove the extracted type: {type}"

def extractionLocalOpens (base : BaseEnv) : IO Unit := do
  let source := "import Init\ndef Library.seed := 7\ndef Library.Nested.entry := 8\n" ++
    "def Library.member := 11\n" ++
    "def Library.Library.unrelated := 9\ndef unused := 10\n" ++
    "open Library in theorem simple : True := trivial\n" ++
    "open Library in open Nested in theorem nested : True := trivial\n" ++
    "open Library in open scoped Nested in theorem scopedOpen : True := trivial\n" ++
    "open Library (seed) in theorem explicitOpen : True := trivial\n" ++
    "open Library renaming seed → renamed in theorem renamedOpen : True := trivial\n" ++
    "open Library hiding seed in theorem hidingOpen : True := trivial\n" ++
    "theorem termOpen : True := open Library in open Nested in by trivial\n" ++
    "theorem tacticOpen : True := by\n  open Library Nested in trivial\n" ++
    "open Library in theorem proofScoped : True := open scoped Nested in by trivial\n" ++
    "theorem Library.qualified : True := open Nested in by trivial\n" ++
    "theorem proofExplicit : True := open Library (member) in by trivial\n" ++
    "theorem proofRenaming : True := open Library renaming member → renamed in by trivial\n" ++
    "theorem proofHiding : True := open Library hiding member in by trivial\n" ++
    "theorem outside : True := trivial\n"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    for (name, needsLibrary, needsNested) in [
        ("simple", true, false), ("nested", true, true), ("scopedOpen", true, true),
        ("explicitOpen", true, false), ("renamedOpen", true, false), ("hidingOpen", true, false),
        ("termOpen", true, true), ("tacticOpen", true, true), ("proofScoped", true, true),
        ("Library.qualified", false, true), ("proofExplicit", true, false),
        ("proofRenaming", true, false), ("proofHiding", true, false),
        ("outside", false, false)] do
      let doc ← IO.ofExcept (docs.getObjVal? name)
      let content ← IO.ofExcept (doc.getObjValAs? String "content")
      let replay ← process base {} content
      let env := replay.state.env
      let needsMember := ["proofExplicit", "proofRenaming", "proofHiding"].contains name
      unless !replay.hasErrors && env.contains name.toName &&
          env.contains `Library.seed == needsLibrary &&
          env.contains `Library.member == needsMember &&
          env.contains `Library.Nested.entry == needsNested && !env.contains `Library.Library.unrelated &&
          !env.contains `unused do
        throw <| IO.userError s!"the extracted source for {name} lost its scope: {content}"

def extractionPrivateOpenItem (base : BaseEnv) : IO Unit := do
  let source := "import Init\nnamespace Library\nprivate def hidden := 7\n" ++
    "def unrelated := 9\nend Library\n" ++
    "theorem kept : True := open Library hiding hidden in by trivial\n"
  let result ← extractResult base extractTheorems source
  let message ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let documents ← IO.ofExcept (result.getObjVal? "documents")
  let kept ← IO.ofExcept (documents.getObjVal? "kept")
  let replay ← IO.ofExcept (kept.getObjValAs? String "content")
  unless message.errors.isEmpty && (replay.splitOn "private def hidden").length == 2 &&
      (replay.splitOn "def unrelated").length == 1 do
    throw <| IO.userError s!"the private open item was lost: {result}"
  let compiled ← process base {} (replay ++ "\nexample : True := kept\n")
  unless !compiled.hasErrors && compiled.state.env.contains `kept do
    throw <| IO.userError s!"the extracted source with a private open item failed: {replay}"

private def compoundMacroScopes (base : BaseEnv) : IO Unit := do
  let setup := "import Init\nopen Lean\nmacro \"leave \" n:ident : command => `(command| end $n)\n" ++
    "macro \"enter \" n:ident : command => `(command| namespace $n)\n" ++
    "macro \"activateNumbers\" : command => do\n  let a ← `(command| open Bool)\n" ++
    "  let b ← `(command| open Nat)\n  return ⟨mkNullNode #[a, b]⟩\n" ++
    "macro \"emitTwo \" first:ident second:ident : command => do\n" ++
    "  let a ← `(command| def $first : Nat := 1)\n  let b ← `(command| def $second : Nat := 2)\n" ++
    "  return ⟨mkNullNode #[a, b]⟩\n"
  let body := "namespace Outer\nemitTwo unusedA unusedB\ntheorem before : True := trivial\n" ++
    "switchNS Outer => Next\nactivateNumbers\ntheorem carried : succ 0 = 1 := rfl\nend Next\n"
  for (first, second) in [("end", "namespace"), ("leave", "enter")] do
    let macroText := "macro \"switchNS \" old:ident \" => \" new:ident : command => do\n" ++
      s!"  let close ← `(command| {first} $old)\n" ++
      s!"  let opening ← `(command| {second} $new)\n  return ⟨mkNullNode #[close, opening]⟩\n"
    let source := setup ++ macroText ++ body
    for tool in [extractDecls, extractTheorems] do
      let result ← extractResult base tool source
      let docs ← IO.ofExcept (result.getObjVal? "documents")
      let doc ← IO.ofExcept (docs.getObjVal? "Next.carried")
      let content ← IO.ofExcept (doc.getObjValAs? String "content")
      let replay ← process base {} (content ++ "\nexample : Nat.succ 0 = 1 := Next.carried\n")
      unless !replay.hasErrors && replay.state.env.contains `Next.carried &&
          !replay.state.env.contains `Outer.unusedA && !replay.state.env.contains `Outer.unusedB do
        throw <| IO.userError s!"incorrect replay of a compound command macro: {content}"

def extractionMacroScopes (base : BaseEnv) : IO Unit := do
  compoundMacroScopes base
  let scopedVariables := "import Init\nopen Lean\nmacro \"setupVar \" localName:ident : command => do\n" ++
    "  let binder ← `(command| variable ($localName : Nat))\n" ++
    "  let option ← `(command| set_option autoImplicit false)\n  return ⟨mkNullNode #[binder, option]⟩\n" ++
    "section\nsetupVar k\ntheorem keepsBinder : k = k := rfl\nend\n"
  let keywordScope := "import Init\nnamespace «if».Nested\ntheorem answer : True := trivial\nend «if».Nested\n"
  let scopedNotation := "import Init\nopen Lean\nnamespace Words\nscoped notation \"aTruth\" => True\nend Words\n" ++
    "macro \"openWords\" : command => `(command| open scoped Words)\n" ++
    "macro \"activateWords \" marker:ident : command => do\n  let opening ← `(command| openWords)\n" ++
    "  let definition ← `(command| def $marker : Nat := 2)\n" ++
    "  return ⟨mkNullNode #[mkNullNode #[opening], definition]⟩\n" ++
    "activateWords tag\ntheorem marked : aTruth := trivial\n"
  for tool in [extractDecls, extractTheorems] do
    for (input, name, consumer) in [
        (scopedVariables, "keepsBinder", "example (k : Nat) : k = k := keepsBinder k"),
        (scopedNotation, "marked", "example : True := marked"),
        (keywordScope, "if.Nested.answer", "example : True := «if».Nested.answer")] do
      let result ← extractResult base tool input
      let docs ← IO.ofExcept (result.getObjVal? "documents")
      let doc ← IO.ofExcept (docs.getObjVal? name)
      let content ← IO.ofExcept (doc.getObjValAs? String "content")
      let replay ← process base {} (content ++ "\n" ++ consumer ++ "\n")
      if replay.hasErrors then
        throw <| IO.userError s!"could not use the extracted {name}: {content}\n{(← replay.leanMessages).errors}"
  let source := "import Init\nmacro \"enter \" name:ident : command => `(namespace $name)\n" ++
    "macro \"leave \" name:ident : command => `(end $name)\n" ++
    "macro \"activateNat\" : command => `(open Nat)\n" ++
    "macro \"activateNumbers\" : command => `(activateNat)\n" ++
    "macro \"emit \" n:ident : command => `(def $n := 19)\n" ++
    "enter Trial.Inner\nopen Nat in def spare := succ 1\nemit unused\ntheorem inside : True := trivial\n" ++
    "leave Trial.Inner\ntheorem outside : True := trivial\n" ++
    "activateNumbers\ntheorem withOpen : succ 0 = 1 := rfl\n"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    for (name, reader, keepClose, keepOpen) in [
        ("Trial.Inner.inside", "example : True := Trial.Inner.inside", false, false),
        ("outside", "example : True := _root_.outside", true, false),
        ("withOpen", "example : Nat.succ 0 = 1 := _root_.withOpen", true, true)] do
      let doc ← IO.ofExcept (docs.getObjVal? name)
      let content ← IO.ofExcept (doc.getObjValAs? String "content")
      let replay ← process base {} (content ++ "\n" ++ reader)
      unless !replay.hasErrors && replay.state.env.contains name.toName &&
          !replay.state.env.contains `Trial.Inner.spare &&
          !replay.state.env.contains `Trial.Inner.unused &&
          (content.splitOn "\nleave Trial.Inner\n").length == (if keepClose then 2 else 1) &&
          (content.splitOn "\nactivateNumbers\n").length == (if keepOpen then 2 else 1) do
        throw <| IO.userError s!"the extracted source for {name} lost its macro scope: {content}"

def extractionCommandScopedNotation (base : BaseEnv) : IO Unit := do
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  let config : ProcessConfig := { ignoreImports := false }
  let setup := "import Lean\nopen Lean Elab Command\n" ++
    "notation (priority := low) \"SCORE\" => (2 : Nat)\n" ++
    "namespace Bonus\nscoped notation (priority := high) \"SCORE\" => (7 : Nat)\nend Bonus\n" ++
    "elab \"temporaryBonus\" : command => withoutModifyingEnv (Lean.activateScoped `Bonus)\n"
  let body := "temporaryBonus\nopen scoped Bonus in def localOnly : Nat := SCORE\n" ++
    "theorem ambient : SCORE = SCORE := rfl\ndef unrelated : Nat := 9\n" ++
    "activateBonus\nactivateBonus\ntheorem extracted : SCORE = SCORE := rfl\n"
  let consumer := "\nexample : (7 : Nat) = 7 := extracted\n"
  for activation in ["Lean.activateScoped `Bonus", "do elabCommand (← `(command| open scoped Bonus))"] do
    let source := setup ++ s!"elab \"activateBonus\" : command => {activation}\n" ++ body
    let original ← process base config (source ++ "\nexample : (2 : Nat) = 2 := ambient\n" ++ consumer)
    unless !original.hasErrors do
      throw <| IO.userError s!"invalid scoped notation fixture: {(← original.leanMessages).errors}"
    for tool in [extractDecls, extractTheorems] do
      let result ← extractResult base tool source [("ignore_imports", toJson false)]
      let docs ← IO.ofExcept (result.getObjVal? "documents")
      let doc ← IO.ofExcept (docs.getObjVal? "extracted")
      let content ← IO.ofExcept (doc.getObjValAs? String "content")
      let replay ← process base config (content ++ consumer)
      let lines := content.splitOn "\n"
      unless !replay.hasErrors && (lines.filter (· == "activateBonus")).length == 1 &&
          !lines.contains "temporaryBonus" && !replay.state.env.contains `localOnly &&
          !replay.state.env.contains `ambient && !replay.state.env.contains `unrelated do
        throw <| IO.userError s!"extracted source changed the active notation: {content}"

def extractionCommandAttributes (base : BaseEnv) : IO Unit := do
  let source := r#"import Lean
def key : Bool := true
theorem key_true : key = true := rfl
def spare : Nat := 12
attribute [local simp] key_true in
theorem temporary : key = true := by simp
elab "enableRule" : command => do
  Lean.Elab.Command.elabCommand (← `(command| attribute [simp] key_true))
elab "noChange" : command => pure ()
noChange
set_option pp.universes true in
enableRule
theorem picked : key = true := by simp
elab "disableRule" : command => do
  Lean.Elab.Command.elabCommand (← `(command| attribute [-simp] key_true))
disableRule
theorem afterRemoval : True := by
  fail_if_success have : key = true := by simp
  trivial
"#
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  let cfg : ProcessConfig := { ignoreImports := false }
  let original ← process base cfg source
  if original.hasErrors then
    throw <| IO.userError s!"attribute fixture did not elaborate: {(← original.leanMessages).errors}"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source [("ignore_imports", toJson false)]
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    for (name, keepsRemoval, reader) in [
        ("picked", false, "example : key = true := picked"),
        ("afterRemoval", true, "example : True := afterRemoval")] do
      let doc ← IO.ofExcept (docs.getObjVal? name)
      let content ← IO.ofExcept (doc.getObjValAs? String "content")
      let replay ← process base cfg (content ++ "\n" ++ reader ++ "\n")
      let lines := content.splitOn "\n"
      unless !replay.hasErrors && replay.state.env.contains `key_true &&
          lines.contains "enableRule" && lines.contains "disableRule" == keepsRemoval &&
          !lines.contains "noChange" && !replay.state.env.contains `temporary &&
          !replay.state.env.contains `spare do
        throw <| IO.userError s!"extracted source lost an attribute change: {content}"

def extractionCommandExports (base : BaseEnv) : IO Unit := do
  let source := r#"import Lean
namespace Source
def payload : Nat := 7
def spare : Nat := 18
end Source
elab "expose" : command => do
  let name := Lean.mkIdent `payload
  Lean.Elab.Command.elabCommand (← `(command| export Source ($name)))
expose
theorem picked : True := trivial
"#
  let consumer := "\nexample : True := picked\nexample : payload = 7 := rfl\n"
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  let cfg : ProcessConfig := { ignoreImports := false }
  let original ← process base cfg (source ++ consumer)
  if original.hasErrors then
    throw <| IO.userError s!"export fixture did not elaborate: {(← original.leanMessages).errors}"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source [("ignore_imports", toJson false)]
    let doc ← IO.ofExcept ((result.getObjVal? "documents").bind (·.getObjVal? "picked"))
    let content ← IO.ofExcept (doc.getObjValAs? String "content")
    let replay ← process base cfg (content ++ consumer)
    unless !replay.hasErrors && replay.state.env.contains `Source.payload &&
        !replay.state.env.contains `Source.spare && (content.splitOn "\n").contains "expose" do
      throw <| IO.userError s!"extracted source lost an exported alias: {content}"

def extractionDirectAliases (base : BaseEnv) : IO Unit := do
  let source := r#"import Lean
open Lean
def Source.number : Nat := 7
def Source.flag : Bool := true
def unused : Nat := 18
elab "previewAlias" : command =>
  withoutModifyingEnv (modifyEnv fun env => Lean.addAlias env `aliasValue `unused)
elab "numberAlias" : command =>
  modifyEnv fun env => Lean.addAlias env `aliasValue `Source.number
elab "flagAlias" : command =>
  modifyEnv fun env => Lean.addAlias env `aliasValue `Source.flag
previewAlias
numberAlias
numberAlias
flagAlias
theorem picked : True := trivial
"#
  let consumer := "\nexample : True := picked\n" ++
    "example : (aliasValue : Nat) = 7 := rfl\nexample : (aliasValue : Bool) = true := rfl\n"
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  let cfg : ProcessConfig := { ignoreImports := false }
  let original ← process base cfg (source ++ consumer)
  if original.hasErrors then
    throw <| IO.userError s!"direct alias fixture did not elaborate: {(← original.leanMessages).errors}"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source [("ignore_imports", toJson false)]
    let doc ← IO.ofExcept ((result.getObjVal? "documents").bind (·.getObjVal? "picked"))
    let content ← IO.ofExcept (doc.getObjValAs? String "content")
    let replay ← process base cfg (content ++ consumer)
    let lines := content.splitOn "\n"
    unless !replay.hasErrors && lines.count "numberAlias" == 1 && lines.count "flagAlias" == 1 &&
        !lines.contains "previewAlias" && !replay.state.env.contains `unused do
      throw <| IO.userError s!"extracted source lost direct aliases: {content}"

def extractionDirectSimpRules (base : BaseEnv) : IO Unit := do
  let setup := r#"import Lean
open Lean Elab Command Meta
def key : Bool := true
theorem key_true : key = true := rfl
def unused : Bool := false
theorem unused_false : unused = false := rfl
elab "previewRule" : command =>
  withoutModifyingEnv <| liftTermElabM do
    addSimpTheorem simpExtension `unused_false true false .global 1000
previewRule
"#
  let proof := "theorem picked : key = true := by simp\n"
  let remove := r#"elab "disableRule" : command =>
  liftCoreM <| Attribute.erase `key_true `simp
disableRule
theorem afterRemoval : True := by
  fail_if_success have : key = true := by simp
  trivial
"#
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  let cfg : ProcessConfig := { ignoreImports := false }
  for (mode, scopeBefore, scopeAfter) in [
      ("global", "enableRule\n", ""),
      ("local", "section\nenableRule\n", "end\n"),
      ("scoped", "namespace Rules\nenableRule\nend Rules\nopen scoped Rules\n", ""),
      ("unfold", "enableRule\n", "")] do
    let action := if mode == "unfold" then "simpExtension.add (.toUnfold `key) .global"
      else "addSimpTheorem simpExtension `key_true true false ." ++ mode ++ " 1000"
    let registration := "elab \"enableRule\" : command =>\n  liftTermElabM do " ++ action ++ "\n"
    let source := setup ++ registration ++ scopeBefore ++ proof ++ scopeAfter ++
      (if mode == "global" then remove else "")
    let original ← process base cfg source
    if original.hasErrors then
      throw <| IO.userError s!"{mode} simp fixture did not elaborate: {(← original.leanMessages).errors}"
    for tool in [extractDecls, extractTheorems] do
      let result ← extractResult base tool source [("ignore_imports", toJson false)]
      let docs ← IO.ofExcept (result.getObjVal? "documents")
      let checks := if mode == "global" then
        [("picked", "example : key = true := picked"), ("afterRemoval", "example : True := afterRemoval")]
        else [("picked", "example : key = true := picked")]
      for (name, consumer) in checks do
        let doc ← IO.ofExcept (docs.getObjVal? name)
        let content ← IO.ofExcept (doc.getObjValAs? String "content")
        let scopeCheck := if mode == "local" then
          "example : True := by\n  fail_if_success have : key = true := by simp\n  trivial\n"
          else ""
        let replay ← process base cfg (content ++ "\n" ++ consumer ++ "\n" ++ scopeCheck)
        let lines := content.splitOn "\n"
        unless !replay.hasErrors && lines.contains "enableRule" &&
            lines.contains "disableRule" == (name == "afterRemoval") &&
            !lines.contains "previewRule" && !replay.state.env.contains `unused_false do
          throw <| IO.userError s!"{mode} extraction lost a simp registration: {content}"

def extractionLocalSimpOverrides (base : BaseEnv) : IO Unit := do
  let base ← loadStrictHeaders base {} #["import Lean\n"]
  let cfg : ProcessConfig := { ignoreImports := false }
  let setup := r#"import Lean
open Lean Elab Command Meta
def key : Nat := 0
def chosen : Nat := 0
def fallback : Nat := 0
inductive P (n : Nat) : Prop where
  | intro : P n
theorem accept (n : Nat) : P n := P.intro
@[simp 1000] theorem key_chosen : key = chosen := rfl
@[simp 2000] theorem key_fallback : key = fallback := rfl
"#
  let proof := r#"section
promoteRule
theorem picked : P key := by
  simp
  guard_target = P chosen
  exact accept _
end
"#
  let consumer := r#"
example : P key := picked
example : P key := by
  simp
  guard_target = P fallback
  exact accept _
"#
  for (phase, prio) in [("false", "1000"), ("true", "3000")] do
    let source := setup ++ "elab \"promoteRule\" : command =>\n" ++
      "  liftTermElabM do addSimpTheorem simpExtension `key_chosen " ++ phase ++
      " false .local " ++ prio ++ "\n" ++ proof
    let original ← process base cfg (source ++ consumer)
    if original.hasErrors then
      throw <| IO.userError s!"local simp override fixture did not elaborate: {(← original.leanMessages).errors}"
    for tool in [extractDecls, extractTheorems] do
      let result ← extractResult base tool source [("ignore_imports", toJson false)]
      let doc ← IO.ofExcept ((result.getObjVal? "documents").bind (·.getObjVal? "picked"))
      let content ← IO.ofExcept (doc.getObjValAs? String "content")
      let replay ← process base cfg (content ++ consumer)
      if replay.hasErrors then
        throw <| IO.userError s!"extracted source lost a local simp override: {(← replay.leanMessages).errors}"

def extractionNamedSimpSet (base : BaseEnv) : IO Unit := do
  let source := r#"import Lean
open Lean Elab Command Meta
def key : Bool := true
def unrelated : Nat := 10
theorem key_true : key = true := rfl
elab "enableRule" : command =>
  liftTermElabM do
    let some rules ← getSimpExtension? `seval | throwError "missing simp set"
    addSimpTheorem rules `key_true true false .global 1000
enableRule
theorem picked : key = true := by
  fail_if_success simp
  simp only [seval]
"#
  let base ← loadStrictHeaders base {} #[source]
  let cfg : ProcessConfig := { ignoreImports := false }
  let original ← process base cfg source
  if original.hasErrors then
    throw <| IO.userError s!"named simp set fixture did not elaborate: {(← original.leanMessages).errors}"
  for tool in [extractDecls, extractTheorems] do
    let result ← extractResult base tool source [("ignore_imports", toJson false)]
    let doc ← IO.ofExcept ((result.getObjVal? "documents").bind (·.getObjVal? "picked"))
    let content ← IO.ofExcept (doc.getObjValAs? String "content")
    let replay ← process base cfg (content ++ "\nexample : key = true := picked\n")
    unless !replay.hasErrors && (content.splitOn "\n").contains "enableRule" &&
        !replay.state.env.contains `unrelated do
      throw <| IO.userError s!"extracted source lost a named simp registration: {content}"

def extractionGeneratedDeclarations (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
open Lean
macro "makeClaim " result:ident : command => do
  let localValue := mkIdent `witness
  let a ← `(command| def $localValue : Nat := 2)
  let b ← `(command| theorem $result : $localValue = 2 := rfl)
  return ⟨mkNullNode #[a, b]⟩
namespace Claims
def unused : Nat := 3
makeClaim proven
theorem trailing : True := trivial
end Claims
"#
  let documents (tool : Tool) (content : String) (options : List (String × Json) := []) := do
    let row ← extractResult base tool content options
    let lean ← IO.ofExcept (row.getObjValAs? Msgs "lean_messages")
    return (← IO.ofExcept (row.getObjVal? "documents"), lean)
  for tool in [extractTheorems, extractDecls] do
    let (docs, lean) ← documents tool source
    let theoremDoc ← IO.ofExcept (docs.getObjVal? "Claims.proven")
    let signature ← IO.ofExcept (theoremDoc.getObjValAs? String "signature")
    let declaration ← IO.ofExcept (theoremDoc.getObjValAs? String "declaration")
    let line ← IO.ofExcept (theoremDoc.getObjValAs? Nat "line_pos")
    unless lean.isEmpty && line == 10 && signature == "theorem proven : witness = 2" &&
        declaration.startsWith signature && declaration.endsWith "rfl" do
      throw <| IO.userError s!"incorrect metadata for the generated theorem: {theoremDoc}, {repr lean}"
    let standalone ← IO.ofExcept (theoremDoc.getObjValAs? String "content")
    let replay ← process base {} (standalone ++ "\nexample : Claims.witness = 2 := Claims.proven")
    unless !replay.hasErrors && replay.state.env.contains `Claims.proven &&
        !replay.state.env.contains `Claims.unused && !replay.state.env.contains `Claims.trailing do
      throw <| IO.userError s!"generated proof source did not replay at its original name: {standalone}"

  let selectors : List (Tool × List (String × Json)) := [
    (extractTheorems, [("indices", toJson (#[-2] : Array Int))]),
    (extractDecls, [("indices", toJson (#[2] : Array Int))]),
    (extractTheorems, [("names", toJson #["proven"])])]
  let badNeighbor := source.replace "theorem trailing : True := trivial" "theorem trailing : True := by exact Nat.zero"
  for (tool, options) in selectors do
    let (docs, lean) ← documents tool badNeighbor options
    let theoremDoc ← IO.ofExcept (docs.getObjVal? "Claims.proven")
    let standalone ← IO.ofExcept (theoremDoc.getObjValAs? String "content")
    unless lean.isEmpty && standalone.isEmpty && (docs.getObjVal? "Claims.trailing").isOk == false do
      throw <| IO.userError s!"selection included the unselected proof or returned full content: {docs}, {repr lean}"

  let broken := source.replace "$localValue = 2 := rfl" "$localValue = 2 := by exact True.intro"
  let (docs, lean) ← documents extractDecls broken
  let theoremDoc ← IO.ofExcept (docs.getObjVal? "Claims.proven")
  let definitionDoc ← IO.ofExcept (docs.getObjVal? "Claims.witness")
  let theoremMessages ← IO.ofExcept (theoremDoc.getObjValAs? Msgs "declaration_messages")
  let definitionMessages ← IO.ofExcept (definitionDoc.getObjValAs? Msgs "declaration_messages")
  unless lean.errors.size == 1 && theoremMessages.errors.isEmpty && definitionMessages.errors.isEmpty &&
      (← IO.ofExcept (theoremDoc.getObjValAs? Bool "is_sorry")) &&
      !(← IO.ofExcept (definitionDoc.getObjValAs? Bool "is_sorry")) do
    throw <| IO.userError s!"shared generated diagnostics were assigned to a sibling: {docs}, {repr lean}"
  let (docs, lean) ← documents extractDecls broken [("names", toJson #["proven"])]
  let theoremDoc ← IO.ofExcept (docs.getObjVal? "Claims.proven")
  let theoremMessages ← IO.ofExcept (theoremDoc.getObjValAs? Msgs "declaration_messages")
  unless lean.errors.size == 1 && theoremMessages.errors == lean.errors do
    throw <| IO.userError s!"the selected generated theorem lost its diagnostic: {theoremDoc}, {repr lean}"

  let (docs, lean) ← documents extractDecls broken [("elaborate_proofs", toJson false)]
  let theoremDoc ← IO.ofExcept (docs.getObjVal? "Claims.proven")
  let valueDeps ← IO.ofExcept (theoremDoc.getObjValAs? (Array String) "local_value_dependencies")
  unless lean.errors.isEmpty && valueDeps.isEmpty do
    throw <| IO.userError s!"generated proof elaborated despite the requested proof policy: {theoremDoc}, {repr lean}"
  let (docs, _) ← documents extractDecls source [("elaborate", toJson false)]
  unless (docs.getObjVal? "Claims.unused").isOk && (docs.getObjVal? "Claims.proven").isOk == false do
    throw <| IO.userError s!"parse-only extraction returned the wrong declarations: {docs}"

  let hygienic := "import Init\nmacro \"emitClaim\" : command => " ++
    "`(command| theorem generated : True := trivial)\nemitClaim\n"
  let (docs, _) ← documents extractTheorems hygienic
  let #[key] := (objEntries (← IO.ofExcept docs.getObj?)).map Prod.fst
    | throw <| IO.userError s!"expected one generated declaration: {docs}"
  for name in ["generated", key] do
    let (selected, lean) ← documents extractTheorems hygienic [("names", toJson #[name])]
    unless lean.isEmpty && (selected.getObjVal? key).isOk do
      throw <| IO.userError s!"the generated declaration could not be selected by '{name}': {selected}, {repr lean}"
  let repeated := hygienic ++ "emitClaim\ntheorem generated : True := trivial\n" ++
    "theorem generated._generated_1 : True := trivial\n"
  let (docs, lean) ← documents extractTheorems repeated
  let keys := (objEntries (← IO.ofExcept docs.getObj?)).map Prod.fst
  unless lean.isEmpty && keys.qsort == #["generated", "generated._generated_1",
      "generated._generated_2", "generated._generated_3"] do
    throw <| IO.userError s!"generated names collided with existing declarations: {keys}, {repr lean}"

  let sharedPrefixes := r#"import Init
macro "claim " goal:term : command => `(theorem generated : $goal := by rfl)
macro "nested " goal:term : command => `(theorem generated._generated_2 : $goal := by rfl)
claim (22 = 22)
nested (23 = 23)
claim (24 = 24)
nested (25 = 25)
theorem generated : True := trivial
theorem generated._generated_1 : True := trivial
theorem generated._generated_3 : True := trivial
"#
  let (docs, lean) ← documents extractTheorems sharedPrefixes
  unless lean.isEmpty do throw <| IO.userError s!"could not elaborate the name-collision fixture: {repr lean}"
  for (name, expected) in [("generated._generated_2", "22 = 22"),
      ("generated._generated_2._generated_1", "23 = 23"), ("generated._generated_4", "24 = 24"),
      ("generated._generated_2._generated_2", "25 = 25")] do
    let d ← IO.ofExcept (docs.getObjVal? name)
    let type ← IO.ofExcept (d.getObjValAs? String "type")
    let (selected, errors) ← documents extractTheorems sharedPrefixes [("names", toJson #[name])]
    unless errors.isEmpty && type == expected && (selected.getObjVal? name).isOk do
      throw <| IO.userError s!"the public name '{name}' did not retain its declaration: {d}"

  let someProofs := SkipProofs.some fun _ decl => decl[1][1][0].getId == `proven
  let selected : Selection := { names? := some #["proven", "trailing"] }
  let raw := "import Init\nnamespace Claims\n" ++
    "theorem proven : False := by exact True.intro\n" ++
    "theorem trailing : True := trivial\nend Claims\n"
  let policies : List (String × ProcessConfig) := [
    (raw, { skipProofs := someProofs }), (broken, { skipExpandedProofs := someProofs })]
  for (input, cfg) in policies do
    let .ok doc ← (processDeclarations base cfg input selected 120).run
      | throw <| IO.userError "could not combine the selected declarations with the requested proof policy"
    unless !doc.processed.hasErrors && doc.declarations.map (·.directlyUsesSorry) == #[true, false] do
      throw <| IO.userError "selection changed which of the requested proofs were skipped"
  let missing : Selection := { names? := some #["missing"] }
  let .error (.user "No declaration named 'missing' found") ←
      (processDeclarations base {} source missing 120).run
    | throw <| IO.userError "an invalid name was accepted by generated declaration selection"

def extractionGeneratedDependencies (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
open Lean
macro "emitClaim " claim:ident : command => do
  let a ← `(command| def witness : Nat := 2)
  let b ← `(command| theorem $claim : witness = 2 := rfl)
  return ⟨mkNullNode #[a, b]⟩
emitClaim first
emitClaim second
def witness : Nat := 7
"#
  let result ← extractResult base extractDecls source []
  let docs ← IO.ofExcept (result.getObjVal? "documents")
  let selected ← extractResult base extractTheorems source [("names", toJson #["second"])]
  let selectedDocs ← IO.ofExcept (selected.getObjVal? "documents")
  for (documents, name, dependency) in [
      (docs, "first", "witness._generated_1"), (docs, "second", "witness._generated_2"),
      (selectedDocs, "second", "witness._generated_2")] do
    let doc ← IO.ofExcept (documents.getObjVal? name)
    for field in ["local_type_dependencies", "local_value_dependencies", "local_syntactic_dependencies"] do
      let deps ← IO.ofExcept (doc.getObjValAs? (Array String) field)
      unless deps == #[dependency] do
        throw <| IO.userError s!"{name}: expected {dependency} in {field}, got {deps}"
  for name in ["witness._generated_1", "witness._generated_2"] do
    let doc ← IO.ofExcept (docs.getObjVal? name)
    let deps ← IO.ofExcept (doc.getObjValAs? (Array String) "local_syntactic_dependencies")
    unless deps.isEmpty do
      throw <| IO.userError s!"the generated definition {name} inherited a sibling's syntax dependencies: {deps}"

/-- Test the public hashes without relying on a compiler-specific hash value. -/
def extractionTypeHashes (base : BaseEnv) : IO Unit := do
  let signature := "axiom sample.{u,v} (α : Type u) (β : Type v) (x : α) : x = x"
  let getHashes (src : String) := do
    let r ← extractResult base extractDecls src
    let docs ← IO.ofExcept (r.getObjVal? "documents")
    let d ← IO.ofExcept (docs.getObjVal? "sample")
    let raw ← IO.ofExcept (d.getObjValAs? Nat "type_hash")
    let unfolded ← IO.ofExcept (d.getObjValAs? Nat "unfolded_type_hash")
    return (raw, unfolded)
  let original ← getHashes signature
  let renamed := "axiom sample.{v,u} (α : Type v) (β : Type u) (a : α) : a = a"
  unless (← getHashes renamed) == original do throw <| IO.userError "renaming a bound universe changed the type hashes"
  for changed in [signature.replace "{u,v}" "{v,u}", signature.replace "Type u)" "Type (u+1))",
      signature.replace "(x : α) : x = x" "(x : β) : x = x"] do
    let (raw, unfolded) ← getHashes changed
    unless raw != original.1 && unfolded != original.2 do
      throw <| IO.userError s!"lost a type distinction in {changed}"

/-- Anonymous examples need kernel metadata without introducing names into the user's file. -/
def extractAnonymousExamples (base : BaseEnv) : IO Unit := do
  let src := "import Init\nnamespace Samples\ndef answer : Nat := 1\n" ++
    "example : Nat := answer\nset_option pp.universes true in\n  example : answer = 1 := rfl\n" ++
    "example : Nat := sorry\nend Samples"
  let processed ← process base { elaborateExamples := true } src
  let examples := (← collectDecls processed).filter (fun d => d.syn.kind == "example")
  let names := #[`_example_4_0, `_example_6_2, `_example_7_0]
  unless !processed.hasErrors && examples.map (·.userName) == names do
    throw <| IO.userError s!"unexpected anonymous declaration positions: {examples.map (·.userName)}"
  for d in examples do
    let some n := d.name? | throw <| IO.userError s!"missing metadata for {d.userName}"
    unless d.env.contains n && !processed.state.env.contains n do
      throw <| IO.userError s!"unexpected scope for {n}"
  let result ← extractResult base extractDecls src
  let docs ← IO.ofExcept (result.getObjVal? "documents")
  for (name, expectedType, valueDeps, hasSorry) in [
      ("_example_4_0", "Nat", #["Samples.answer"], false),
      ("_example_6_2", "Samples.answer = 1", #["Samples.answer"], false),
      ("_example_7_0", "Nat", #[], true)] do
    let d ← IO.ofExcept (docs.getObjVal? name)
    unless (← IO.ofExcept (d.getObjValAs? String "type")) == expectedType &&
        (← IO.ofExcept (d.getObjValAs? (Array String) "local_value_dependencies")) == valueDeps &&
        (← IO.ofExcept (d.getObjValAs? Bool "is_sorry")) == hasSorry do
      throw <| IO.userError s!"wrong metadata for {name}: {d}"

def extractAnonymousInstance (base : BaseEnv) : IO Unit := do
  let source := "import Init\nnamespace Samples\n" ++
    "instance : Inhabited (Option Nat) := ⟨some 11⟩\nend Samples\n" ++
    "theorem chosen : True := trivial\ntheorem skipped : True := by exact Nat.zero\n"
  let cancelled ← IO.CancelToken.new
  cancelled.set
  let args := Json.mkObj [("content", toJson source), ("names", toJson #["chosen"]),
    ("timeout_seconds", toJson (0.125 : Float))]
  for tool in [extractDecls, extractTheorems] do
    let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
        (tool base args (some cancelled)).run
      | throw <| IO.userError "cancelled extraction selection did not return the requested deadline"
  let instanceName := "Samples.instInhabitedOptionNat"
  let sel : Selection := { names? := some #[instanceName], indices? := some #[1], theoremsOnly := false }
  let .ok doc ← (processDeclarations base {} source sel 120).run
    | throw <| IO.userError "the reported instance name could not be resolved"
  unless doc.declarations.map (toString ·.userName) == #[instanceName, "chosen"] &&
      !doc.processed.hasErrors && doc.declarations.all (!·.cmd.skipped) do
    throw <| IO.userError "resolving an instance alias changed which theorem was checked"

  let collision := "import Init\nnamespace Other\n" ++
    "theorem instInhabitedOptionNat : True := by exact Nat.zero\nend Other\n" ++
    "instance : Inhabited (Option Nat) := ⟨some 11⟩\n"
  for (name, kind, hasErrors) in [
      ("instInhabitedOptionNat", "instance", false), ("Other.instInhabitedOptionNat", "theorem", true)] do
    let result ← extractResult base extractDecls collision [("names", toJson #[name])]
    let docs ← IO.ofExcept (result.getObjVal? "documents")
    let doc ← IO.ofExcept (docs.getObjVal? name)
    let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless (← IO.ofExcept (doc.getObjValAs? String "kind")) == kind && !messages.errors.isEmpty == hasErrors do
      throw <| IO.userError s!"incorrect declaration or proof diagnostics for {name}: {result}"

/-- Skipping theorem bodies must preserve definition bodies and the theorem's statement edges. -/
def extractionWithoutProofs (env : Environment) : IO Unit := do
  let base : BaseEnv := { name := "core", headerText := "import Init", imports := #[{module := `Init}], env }
  let source := "def seed : Nat := 3\ndef value : Nat := seed\ndef hole : Nat := sorry\n" ++
    "theorem fact : value = seed := rfl\ntheorem witness : value = seed := fact"
  for proofs in [true, false] do
    for depsOnly in [true, false] do
      let result ← extractResult base extractDecls source [
        ("elaborate_proofs", toJson proofs), ("dependencies_only", toJson depsOnly)]
      let docs ← IO.ofExcept (result.getObjVal? "documents")
      let witness ← IO.ofExcept (docs.getObjVal? "witness")
      let hole ← IO.ofExcept (docs.getObjVal? "hole")
      let value ← IO.ofExcept (docs.getObjVal? "value")
      let names (d : Json) (key : String) := IO.ofExcept (d.getObjValAs? (Array String) key)
      let types ← names witness "local_type_dependencies"
      let values ← names witness "local_value_dependencies"
      unless types.size == 2 && types.contains "value" && types.contains "seed" &&
          values == (if proofs then #["fact"] else #[]) && (← names witness "external_value_dependencies").isEmpty do
        throw <| IO.userError s!"wrong statement or proof dependencies (proofs={proofs}, depsOnly={depsOnly}): {witness}"
      unless (← IO.ofExcept (hole.getObjValAs? Bool "is_sorry")) &&
          (← names hole "external_value_dependencies").contains "sorryAx" &&
          (← names value "local_value_dependencies") == #["seed"] do
        throw <| IO.userError s!"definition bodies changed under extraction options: {hole}, {value}"

def extractMutualWithoutProofs (env : Environment) : IO Unit := do
  let base : BaseEnv :=
    { name := "core", headerText := "import Init", imports := #[{ module := `Init }], env }
  let source := "import Init\ndef seed : Nat := 0\nmutual\n" ++
    "  theorem pending : True := by exact Nat.zero\n" ++
    "  theorem finished : seed = 0 := rfl\nend\n"
  let result ← extractResult base extractDecls source [("elaborate_proofs", toJson false)]
  let lean ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let docs ← IO.ofExcept (result.getObjVal? "documents")
  let pending ← IO.ofExcept (docs.getObjVal? "pending")
  let finished ← IO.ofExcept (docs.getObjVal? "finished")
  let statement ← IO.ofExcept (pending.getObjValAs? String "type")
  let deps ← IO.ofExcept (finished.getObjValAs? (Array String) "local_type_dependencies")
  unless lean.errors.isEmpty && statement == "True" && deps == #["seed"] do
    throw <| IO.userError s!"mutual extraction changed the statements or elaborated a body: {result}"

def extractionInferredTacticDependencies (base : BaseEnv) : IO Unit := do
  let source := "import Init\ninductive Flavor where | vanilla\n" ++
    "def usualFlavor := Flavor.vanilla\ninstance localFlavor : Inhabited Flavor := ⟨usualFlavor⟩\n" ++
    "def unrelated := 42\ntheorem keep : True := by\n" ++
    "  guard_expr (default : Flavor) = Flavor.vanilla\n  trivial\n"
  let result ← extractResult base extractTheorems source
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let document ← IO.ofExcept ((← IO.ofExcept (result.getObjVal? "documents")).getObjVal? "keep")
  let typeDeps ← IO.ofExcept (document.getObjValAs? (Array String) "local_type_dependencies")
  let valueDeps ← IO.ofExcept (document.getObjValAs? (Array String) "local_value_dependencies")
  let content ← IO.ofExcept (document.getObjValAs? String "content")
  let compiled ← process base {} content
  unless messages.errors.isEmpty && typeDeps.isEmpty && valueDeps.isEmpty &&
      compiled.state.env.contains `localFlavor && compiled.state.env.contains `usualFlavor &&
      compiled.state.env.contains `keep && !compiled.state.env.contains `unrelated &&
      !compiled.cmds.any (fun cmd => cmd.messages.any (·.severity == .error)) do
    throw <| IO.userError s!"extraction lost an inferred tactic dependency: {document}"

def proofStatesAtLineEnds (base : BaseEnv) : IO Unit := do
  let goal := "n : Nat\n⊢ n = n"
  let pair := "n : Nat\n⊢ n = n ∧ True"
  let branches := "case left\nn : Nat\n⊢ n = n\ncase right\nn : Nat\n⊢ True"
  let cases := [
    ("", []),
    ("theorem one (n : Nat) : n = n := by\n  rfl   ",
      [(2, goal), (3, "no goals")]),
    ("theorem one (n : Nat) : n = n := by\n  rfl /- α\n  end comment -/\n" ++
      "def value := 3\ntheorem two : True := by\n  trivial -- done",
      [(2, goal), (3, "no goals"), (4, "no goals"), (6, "⊢ True"), (7, "no goals")]),
    ("theorem one (n : Nat) : n = n ∧ True := by\n  constructor\n  all_goals\n    skip\n" ++
      "    first | rfl | trivial -- done\ndef value := 3",
      [(2, pair), (3, branches), (4, branches), (5, branches), (6, "no goals")])]
  for (body, expected) in cases do
    for ending in ["\n", "\r\n"] do
      let source := ("import Init\n" ++ body).replace "\n" ending
      let result ← extractResult base extractProofStates source
      let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
      let states ← IO.ofExcept (result.getObjValAs? (Array Json) "proof_states")
      let actual ← states.toList.mapM fun state => do
        let line ← IO.ofExcept (state.getObjValAs? Nat "line")
        let text ← IO.ofExcept (state.getObjValAs? String "proof_state")
        pure (line, text)
      let truncated ← IO.ofExcept (result.getObjValAs? Bool "truncated")
      unless messages.errors.isEmpty && !truncated && actual == expected do
        throw <| IO.userError s!"wrong proof states at line ends: {result}"

def proofStatesAtEndOfFile (base : BaseEnv) : IO Unit := do
  let body := "import Init\ntheorem pending (n : Nat) : n = n := by\n" ++
    "  have h : True := by\n    trivial"
  let cases := [
    (body, 4, "no goals"),
    (body ++ "\n", 5, "n : Nat\nh : True\n⊢ n = n"),
    (body ++ "\n  rfl", 5, "no goals"),
    (body ++ "\n  rfl\n", 6, "no goals")]
  for (source, last, goal) in cases do
    for ending in ["\n", "\r\n"] do
      let result ← extractResult base extractProofStates (source.replace "\n" ending)
      let content ← IO.ofExcept (result.getObjValAs? String "content")
      let rows ← IO.ofExcept (result.getObjValAs? (Array Json) "proof_states")
      let expected := Json.mkObj [("line", toJson last), ("proof_state", toJson goal)]
      unless content == source && rows.back? == some expected do
        throw <| IO.userError s!"returned source or goal differs at line {last}: {result}"

def proofStateLookupMatchesEditor (base : BaseEnv) : IO Unit := do
  let source := r#"import Init
macro "hold" : tactic => `(tactic| skip)
theorem mixed (n : Nat) : n = n ∧ True := by
  have localProof : True := by
    exact (by trivial)
    -- α follows the completed nested proof
  /- Additional notes before the enclosing tactic
     can still carry the enclosing goal. -/
  constructor
  all_goals
    hold
    first | rfl | exact localProof
  -- α follows the completed proof

theorem nested : True ∧ True := by
  constructor
  · skip
    trivial
  · (try skip; trivial)
/- final comment for this command
   with a second line -/
def value := 3
theorem hangingBy : True := by
  have unfinished : True := by
"# ++ "    \n" ++ r#"  exact unfinished

theorem hangingInBranch : True ∧ True := by
  constructor
  · have unfinished : True := by
"# ++ "      \n" ++ r#"    exact unfinished
  · trivial

theorem incomplete : True := by
"#
  for ending in ["\n", "\r\n"] do
    let source := source.replace "\n" ending
    let result ← extractResult base extractProofStates source
    let processed ← process base { captureTacticSnapshots := true } source
    let fm := processed.inputCtx.fileMap
    let ends := lineEnds processed.content
    let mut expected := #[]
    for i in [:ends.size] do
      let hover := RawPos.ofIdx ends[i]!
      let some cmd := processed.cmds.toList.reverse.find? (·.startPos.idx ≤ hover.idx) | continue
      let stop := cmd.stx.getTrailingTailPos?.getD cmd.endPos
      if hover > stop then continue
      let found := cmd.trees.toList.flatMap fun tree => tree.goalsAt? fm hover
      if found.isEmpty then continue
      let states ← found.filterMapM fun row => do
        let goals := if row.useAfter then row.tacticInfo.goalsAfter else row.tacticInfo.goalsBefore
        if goals.isEmpty then return none
        let mctx := if row.useAfter then row.tacticInfo.mctxAfter else row.tacticInfo.mctxBefore
        some <$> ppGoals { row.ctxInfo with mctx } goals
      let text := if states.isEmpty then "no goals" else "\n".intercalate states
      expected := expected.push (Json.mkObj [("line", toJson (i + 1)), ("proof_state", toJson text)])
    let actual ← IO.ofExcept (result.getObjValAs? (Array Json) "proof_states")
    unless !actual.isEmpty && actual == expected do
      throw <| IO.userError s!"proof states differ from the editor lookup: {actual}"

def proofStateRequestErrors (base : BaseEnv) : IO Unit := do
  let content := ("content", toJson "import Init\nexample : True := by trivial")
  for (fields, expected) in [
      ([], "invalid args: content: String expected"),
      ([content, ("ignore_imports", toJson "false")], "invalid args: ignore_imports: Bool expected")] do
    let .error (.user message) ← (extractProofStates base (Json.mkObj fields) none).run
      | throw <| IO.userError s!"expected a user error for {Json.mkObj fields}"
    unless message == expected do
      throw <| IO.userError s!"unexpected proof state error: {message}"
  let cancelled ← IO.CancelToken.new
  cancelled.set
  let args := Json.mkObj [content, ("timeout_seconds", toJson (0.125 : Float))]
  let .error (.runtime "lean worker timeout after 0.125s" (some "LeanTimeout")) ←
      (extractProofStates base args (some cancelled)).run
    | throw <| IO.userError "cancelled proof state request did not report its deadline"

def proofStateSnapshotDiagnostics (base : BaseEnv) : IO Unit := do
  for async in [false, true] do
    let source := s!"import Init\nset_option Elab.async {async}\n" ++
      "theorem unfinished : False := by\n  have h : True := by\n    trivial\n  skip\n" ++
      "theorem admitted : True := by sorry\n#check admitted\n"
    let expected ← (← process base {} source).leanMessages
    let result ← extractResult base extractProofStates source
    let actual ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
    unless expected.errors.size == 1 && expected.warnings.size == 1 && expected.infos.size == 1 &&
        actual.errors == expected.errors && actual.warnings == expected.warnings && actual.infos == expected.infos do
      throw <| IO.userError s!"proof state snapshots changed Lean diagnostics (Elab.async={async}): {result}"

def proofStatesReuseRendering (base : BaseEnv) : IO Unit := IO.FS.withTempDir fun dir => do
  let rendered := dir / "rendered"
  let path := (toJson rendered.toString).compress
  let notes := String.join (List.replicate 12 "    -- The current goal is still pending.\n")
  let blanks := String.join (List.replicate 12 "\n")
  let source := "import Lean\nopen Lean PrettyPrinter.Delaborator\n" ++
    "def RenderTarget (_ : Nat) : Prop := True\n" ++
    "@[delab app.RenderTarget] def countRenders : Delab := do\n" ++
    "  let some n := ← Meta.getNatValue? (← SubExpr.getExpr).appArg! | failure\n" ++
    s!"  IO.FS.withFile {path} .append fun handle => handle.putStrLn (toString n)\n" ++
    "  let name := mkIdent `RenderTarget\n  let index := Syntax.mkNumLit (toString n)\n" ++
    "  `($name:ident $index:num)\n" ++
    "theorem review : RenderTarget 0 := by\n  all_goals\n" ++ notes ++
    "    change RenderTarget 1\n" ++ blanks ++ "  exact True.intro\n" ++
    "theorem second : RenderTarget 2 := by\n  skip\n" ++ notes ++ "  exact True.intro\n"
  let base ← loadStrictHeaders base {} #[source]
  let result ← extractResult base extractProofStates source [("ignore_imports", toJson false)]
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let rows ← IO.ofExcept (result.getObjValAs? (Array Json) "proof_states")
  let expected := List.replicate 14 "⊢ RenderTarget 0" ++ List.replicate 13 "⊢ RenderTarget 1" ++
    ["no goals"] ++ List.replicate 14 "⊢ RenderTarget 2" ++ ["no goals", "no goals"]
  let expected := expected.zipIdx.toArray.map fun (text, index) =>
    Json.mkObj [("line", toJson (index + 10)), ("proof_state", toJson text)]
  let calls := (← IO.FS.readFile rendered).splitOn "\n" |>.filter (!·.isEmpty)
  unless messages.errors.isEmpty && rows == expected && calls == ["0", "0", "1", "1", "2", "2"] do
    throw <| IO.userError s!"rendered the wrong snapshots or repeated a render: {calls}\n{result}"

def proofStateOutputLimit (base : BaseEnv) : IO Unit := do
  let literal := String.join (List.replicate 2000 "xxxxxxxxxx")
  let notes := String.join (List.replicate 280 "  -- The goal is still pending.\n")
  let source := s!"import Init\ntheorem bounded : \"{literal}\" = \"{literal}\" := by\n  skip\n{notes}  rfl\n"
  let result ← extractResult base extractProofStates source
  let messages ← IO.ofExcept (result.getObjValAs? Msgs "lean_messages")
  let tool ← IO.ofExcept (result.getObjValAs? Msgs "tool_messages")
  let truncated ← IO.ofExcept (result.getObjValAs? Bool "truncated")
  let rows ← IO.ofExcept (result.getObjValAs? (Array Json) "proof_states")
  let states ← rows.mapM fun row => IO.ofExcept (row.getObjValAs? String "proof_state")
  let some first := states[0]? | throw <| IO.userError "proof states were lost before the cap"
  let total := states.foldl (fun size state => size + state.length) 0
  let firstOmitted := rows.size + 2
  let warning := s!"proof_states truncated at line {firstOmitted}: the 10,000,000-character cap was reached"
  unless messages.errors.isEmpty && truncated && total ≤ 10000000 &&
      total + first.length > 10000000 && tool.warnings == #[warning] &&
      states.all (· == first) do
    throw <| IO.userError s!"incorrect proof state truncation after {rows.size} states and {total} characters"

end Tests
