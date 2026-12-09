import Mathlib
import PrimeGaps

theorem eureka_prime_pair_after_100 (hBV : BombieriVinogradov) :
    ∃ p q : ℕ, 100 ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246 := by
  exact bombieriVinogradov_implies_prime_gap_le_246 hBV 100
