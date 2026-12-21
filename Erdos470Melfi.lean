/-
G. Melfi, On the conditional infiniteness of primitive weird numbers,
J. Number Theory 147 (2015), 508–514, §4, Conjecture 1 (p. 512).
https://doi.org/10.1016/j.jnt.2014.07.024
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0
-/
import Erdos470Solution

namespace Erdos470
open Filter

/-- Melfi's Conjecture 1, with a positive exponent and distinct odd primes.
The infinite set consists of the numbers themselves, counting each value once. -/
theorem melfi_conjecture_1 :
    Set.Infinite {m : ℕ | PrimitiveWeird m ∧
      ∃ k p q : ℕ, 0 < k ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k * p * q} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, p, q, hp, hq, hp2, hpq, hw⟩ :=
    ((eventually_gt_atTop B).and primitiveWeird_all_exponents).exists
  refine ⟨2^k * p * q, ⟨hw, k, p, q, Nat.zero_lt_of_lt hk,
    hp, hq, hp2, hpq, rfl⟩, ?_⟩
  calc
    B < k := hk
    _ < 2^k := Nat.lt_two_pow_self
    _ ≤ 2^k * p := Nat.le_mul_of_pos_right _ hp.pos
    _ ≤ 2^k * p * q := Nat.le_mul_of_pos_right _ hq.pos

end Erdos470

#check Erdos470.melfi_conjecture_1
#print axioms Erdos470.melfi_conjecture_1
