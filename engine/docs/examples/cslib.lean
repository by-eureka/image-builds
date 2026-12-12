import Mathlib
import Cslib

theorem eureka_first_step (machine : Cslib.Automata.DA Bool Bool)
    (input : Cslib.ωSequence Bool) :
    machine.run input 1 = machine.tr machine.start (input 0) := by
  change machine.run input (0 + 1) = _
  rw [Cslib.Automata.DA.run_succ, Cslib.Automata.DA.run_zero]
