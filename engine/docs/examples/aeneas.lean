import Mathlib
import Aeneas

theorem eureka_byte_wrap : Byte.val (Byte.ofNat 256) = 0 := by
  decide
