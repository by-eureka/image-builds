import Mathlib
import Physlib
import QuantumInfo

theorem eureka_frequency_sq_pos (osc : ClassicalMechanics.HarmonicOscillator) :
    0 < osc.ω ^ 2 := by
  exact pow_pos osc.ω_pos 2
