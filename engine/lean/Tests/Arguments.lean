import EurekaEngine.Util

open Lean EurekaEngine

register_option unitTest.signed : Int := {
  defValue := 0
  descr := "signed option for the argument reader test"
}

private def field (input : String) : IO Json := do
  let json ← IO.ofExcept (Json.parse input)
  return Json.mkObj [("value", json)]

private def expectValue [BEq α] [Repr α] (label : String) (read : EngineM α) (expected : α) : IO Unit := do
  match ← read.run with
  | .ok actual =>
    unless actual == expected do
      throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"
  | .error err => throw <| IO.userError s!"{label}: unexpected {err.toJson.compress}"

private def expectInvalid (label : String) (read : EngineM α) (expected : String) : IO Unit := do
  match ← read.run with
  | .error (.user msg) => unless msg == expected do throw <| IO.userError s!"{label}: {msg}"
  | _ => throw <| IO.userError s!"{label}: expected a user error"

def Tests.arguments : IO Unit := do
  let natural := fun j => Args.nat j "value" 7
  expectValue "missing" (natural (Json.mkObj [])) 7
  expectValue "null" (natural (← field "null")) 7
  for (text, n) in [("0", 0), ("-0.00", 0), ("2.00", 2), ("20e-1", 2),
                    ("1e3", 1000), ("9007199254740993.00", 9007199254740993),
                    ("18446744073709551617.0", 18446744073709551617)] do
    expectValue text (natural (← field text)) n
  for text in ["1.5", "-1", "0.00001", "true", "\"2\""] do
    expectInvalid text (natural (← field text)) "invalid args: value: Nat expected"

  let indices := fun j => Args.intList? j "value"
  expectValue "missing indices" (indices (Json.mkObj [])) none
  expectValue "empty selection" (indices (← field "[]")) (some #[])
  expectValue "signed and repeated indices" (indices (← field "[-1.0,0,20e-1,0]")) (some #[-1, 0, 2, 0])
  for text in ["[0,1.5]", "[true]", "2"] do
    expectInvalid text (indices (← field text)) "invalid args: value: List[Int] expected"

  let readDepth := fun j => do
    let opts ← Args.options j "value"
    pure (maxRecDepth.get opts)
  expectValue "integral Lean option" (readDepth (← field "{\"maxRecDepth\":432.0}")) 432
  for text in ["{\"maxRecDepth\":3.5}", "{\"maxRecDepth\":-1}"] do
    expectInvalid text (readDepth (← field text)) "invalid args: value: option 'maxRecDepth' expects a natural number"

  let readSigned := fun j => do
    let opts ← Args.options j "value"
    pure (unitTest.signed.get opts)
  expectValue "signed Lean option" (readSigned (← field "{\"unitTest.signed\":-42.0}")) (-42)
  expectInvalid "fractional signed option" (readSigned (← field "{\"unitTest.signed\":-0.5}"))
    "invalid args: value: option 'unitTest.signed' expects an integer"

  let missing := Json.mkObj []
  expectValue "missing optional text" (Args.str? missing "value") none
  expectValue "empty required text" (Args.str (← field "\"\"") "value") ""
  expectInvalid "missing required text" (Args.str missing "value") "invalid args: value: String expected"
  expectInvalid "numeric text" (Args.str? (← field "42") "value") "invalid args: value: String expected"
  expectValue "default text" (Args.strD (← field "null") "value" "fallback") "fallback"
  expectValue "choice of false" (Args.bool (← field "false") "value" true) false
  expectValue "missing boolean" (Args.bool missing "value" true) true
  expectInvalid "textual boolean" (Args.bool (← field "\"true\"") "value" true) "invalid args: value: Bool expected"
  expectValue "fractional timeout" (Args.float (← field "0.125") "value" 5) 0.125
  expectValue "default timeout" (Args.float missing "value" 5) 5
  expectInvalid "textual timeout" (Args.float (← field "\"1\"") "value" 5) "invalid args: value: Float expected"

  let strings := fun j => Args.strList? j "value"
  expectValue "missing name list" (strings missing) none
  expectValue "empty name list" (strings (← field "[]")) (some #[])
  expectValue "ordered names" (strings (← field "[\"β\",\"A.x\",\"β\"]")) (some #["β", "A.x", "β"])
  for value in ["3", "[\"a\",null]"] do
    expectInvalid value (strings (← field value)) "invalid args: value: List[String] expected"
  let mapping := fun j => Args.strMap? j "value"
  expectValue "missing renames" (mapping missing) none
  expectValue "empty rename map" (mapping (← field "{}")) (some #[])
  expectValue "qualified rename" (mapping (← field "{\"A.β\":\"B.γ\"}")) (some #[("A.β", "B.γ")])
  for value in ["[]", "{\"A\":2}"] do
    expectInvalid value (mapping (← field value)) "invalid args: value: Dict[String, String] expected"

  let pp := fun j => do
    let opts ← Args.options j "value" true
    pure (opts.getBool `pp.explicit false)
  expectValue "no printer override" (pp missing) false
  expectValue "printer override" (pp (← field "{\"pp.explicit\":true}")) true
  expectInvalid "non-printer option" (pp (← field "{\"maxRecDepth\":432}"))
    "invalid args: value: only pp.* options are accepted, got 'maxRecDepth'"
  expectInvalid "unknown printer option" (pp (← field "{\"pp.noSuchEurekaOption\":true}"))
    "invalid args: value: unknown option 'pp.noSuchEurekaOption'"
  expectInvalid "wrong printer option type" (pp (← field "{\"pp.explicit\":1}"))
    "invalid args: value: option 'pp.explicit' has the wrong type"
  expectInvalid "options in a list" (pp (← field "[]")) "invalid args: value: Dict expected"
