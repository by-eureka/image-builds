import EurekaEngine.Compat
import EurekaEngine.Util
import EurekaEngine.Frontend
import EurekaEngine.Decls
import EurekaEngine.Check
import EurekaEngine.Verify
import EurekaEngine.Extract
import EurekaEngine.Transform
import EurekaEngine.Lemmas
import EurekaEngine.Repair
import EurekaEngine.Disprove
import EurekaEngine.Merge

open Lean

namespace EurekaEngine

namespace Tools

def table : List (String × Tool) := [
  ("check", check),
  ("verify_proof", verifyProof),
  ("extract_decls", extractDecls),
  ("extract_theorems", extractTheorems),
  ("extract_proof_states", extractProofStates),
  ("theorem2lemma", theorem2lemma),
  ("theorem2sorry", theorem2sorry),
  ("have2sorry", have2sorry),
  ("rename", rename),
  ("normalize", normalize),
  ("have2lemma", have2lemma),
  ("sorry2lemma", sorry2lemma),
  ("repair_proofs", repairProofs),
  ("simplify_theorems", simplifyTheorems),
  ("disprove", disprove),
  ("merge", merge)
]

def find? (name : String) : Option Tool :=
  (table.find? (·.1 == name)).map fun (_, tool) base args token => do
    let result ← tool base args token
    let .ok (.str original) := args.getObjVal? "content" | return result
    let .ok (.str output) := result.getObjVal? "content" | return result
    return result.setObjVal! "content" (.str (sourceLineEndings original output))

end Tools
end EurekaEngine
