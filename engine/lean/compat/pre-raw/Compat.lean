/-
Eureka Engine: compatibility layer.

Everything here depends on APIs that changed across the supported Lean
toolchains (4.21 … 4.35). The build picks the right variant of this file for
the toolchain (see docker/build-env.sh); this is the variant for Lean 4.21 … 4.22,
where raw string positions are `String.Pos`.
-/
import Lean

open Lean

namespace EurekaEngine

/-- Older Lean runtimes lack `IO.Process.forceExit`. C99 _Exit skips stdio cleanup. -/
@[extern c inline "({ extern void _Exit(int); _Exit(#1); lean_box(0); })"]
opaque exitStrictWorker (status : UInt8) : IO Unit


/-- A raw byte position into a source string. -/
abbrev RawPos := String.Pos

/-- Byte index of a raw position. -/
@[inline] def _root_.String.Pos.idx (p : String.Pos) : Nat := p.byteIdx

/-- Raw position from a byte index. -/
@[inline] def RawPos.ofIdx (n : Nat) : RawPos := ⟨n⟩

/-- Print a name that can be parsed in the current environment, escaping reserved tokens. -/
def nameInSource (n : Name) (tokens : Parser.TokenTable) : String :=
  n.toString (isToken := fun s => (tokens.find? s).isSome)

/-- Text edits exposed by Lean's “Try this” code action, in preference order. -/
def tryThisEdits (info : Meta.Tactic.TryThis.TryThisInfo) : Array Lsp.TextEdit :=
  info.suggestionTexts.map fun (text, _) => { range := info.range, newText := text }

open PrettyPrinter.Delaborator SubExpr Parser.Term in
/-- Lean 4.21 only exposes its signature printer for existing constants. Stop at the
    first let or hidden name so the proof can introduce the remaining local context. -/
partial def delabLiftedBinders {α : Type} [Inhabited α]
    (finish : TSyntaxArray ``bracketedBinder → Term → DelabM α) : DelabM α :=
  go {} #[]
where
  go (seen : NameSet) (binders : TSyntaxArray ``bracketedBinder) : DelabM α := do
    let render := withOptions (pp.piBinderTypes.set · true) delab
    let .forallE name domain _ kind ← getExpr | return ← finish binders (← render)
    if name.hasMacroScopes || seen.contains name || domain.isOptParam || domain.isAutoParam then
      return ← finish binders (← render)
    let ty ← withBindingDomain render
    let id := mkIdent name
    let binder ← match kind with
      | .default => `(bracketedBinderF| ($id : $ty))
      | .implicit => `(bracketedBinderF| {$id : $ty})
      | .strictImplicit => `(bracketedBinderF| ⦃$id : $ty⦄)
      | .instImplicit => `(bracketedBinderF| [$id : $ty])
    withBindingBody name <| go (seen.insert name) (binders.push binder)

/-- Set an option value of any supported type. -/
def setOption (opts : Options) (name : Name) (v : DataValue) : Options :=
  opts.insert name v

/-- The entries of an option set. -/
def optionEntries (opts : Options) : List (Name × DataValue) := Id.run do
  let mut out := []
  for (k, v) in opts do
    out := (k, v) :: out
  return out.reverse

/-- Merge `extra` over `base`. -/
def mergeOptions (base extra : Options) : Options :=
  (optionEntries extra).foldl (fun o (k, v) => o.insert k v) base

/-- The substring of `s` between byte offsets `b` (inclusive) and `e` (exclusive). -/
def byteSlice (s : String) (b e : Nat) : String :=
  let bytes := s.toUTF8
  let e := min e bytes.size
  let b := min b e
  String.fromUTF8! (bytes.extract b e)

private def isWs (b : UInt8) : Bool := b == 32 || b == 10 || b == 9 || b == 13

/-- Trim ASCII whitespace on the right, returning a `String` on every toolchain. -/
def rtrim (s : String) : String := Id.run do
  let bytes := s.toUTF8
  let mut e := bytes.size
  while e > 0 && isWs bytes[e - 1]! do
    e := e - 1
  if e == bytes.size then s else String.fromUTF8! (bytes.extract 0 e)

/-- Trim ASCII whitespace on the left. -/
def ltrim (s : String) : String := Id.run do
  let bytes := s.toUTF8
  let mut b := 0
  while b < bytes.size && isWs bytes[b]! do
    b := b + 1
  if b == 0 then s else String.fromUTF8! (bytes.extract b bytes.size)

/-- Trim ASCII whitespace on both sides. -/
def trim (s : String) : String := rtrim (ltrim s)

/-- Drop the last `n` bytes. -/
def dropLastBytes (s : String) (n : Nat) : String :=
  let bytes := s.toUTF8
  String.fromUTF8! (bytes.extract 0 (bytes.size - n))

/-- Byte at offset `i` of `s`, if any. -/
def byteAt? (s : String) (i : Nat) : Option UInt8 :=
  let bytes := s.toUTF8
  if i < bytes.size then some bytes[i]! else none

/-- The value of a definition, theorem or opaque constant. -/
def constValue? (ci : ConstantInfo) : Option Expr := ci.value? (allowOpaque := true)

/-- `MessageLog` → all messages, reported or not. -/
def allMessages (log : MessageLog) : Array Message :=
  log.reportedPlusUnreported.toArray

/-- Import modules, loading environment extensions as the frontend does. -/
def importModulesCompat (imports : Array Import) (opts : Options) : IO Environment :=
  importModules imports opts 0 (loadExts := true)

/-- Constants declared in the current file (not imported). -/
def localConstants (env : Environment) : Array Name :=
  env.constants.map₂.foldl (fun acc n _ => acc.push n) #[]

/-- Is `n` a constant declared in the current file? -/
def isLocalConstant (env : Environment) (n : Name) : Bool :=
  env.constants.map₂.contains n

/-- Was `n` imported (defined in another module)? -/
def isImportedConstant (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).isSome

/-- Kernel definitional equality (no metavariables). -/
def kernelIsDefEq (env : Environment) (lctx : LocalContext) (a b : Expr) : Bool :=
  Kernel.isDefEqGuarded env lctx a b

/-- Resolve an identifier written in a scope to global constants (with trailing field components). -/
def resolveGlobalNameCompat (env : Environment) (ns : Name) (openDecls : List OpenDecl) (id : Name) :
    List (Name × List String) :=
  ResolveName.resolveGlobalName env ns openDecls id

/-- `fileName:line:col[-line:col]: kind: msg`, the message format of the API. -/
def formatPosMessage (fileName : String) (pos : Position) (endPos? : Option Position) (kind : String) (msg : String) : String :=
  mkErrorStringWithPos fileName pos (kind ++ ": " ++ msg) endPos?

/-- The entries of a JSON object (`Json.obj`'s map type changed across toolchains). -/
def objEntries (m : RBNode String (fun _ => Json)) : Array (String × Json) :=
  m.fold (fun acc k v => acc.push (k, v)) #[]

/-- Set `Elab.async` off so each command elaborates synchronously. -/
def disableAsync (opts : Options) : Options :=
  opts.setBool `Elab.async false

end EurekaEngine
