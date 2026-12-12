import Mathlib
import TauCeti

theorem eureka_two_half_turns : (2 : ℤ) • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
  apply AddCircle.zsmul_coe_eq_zero (c := 1)
  norm_num
