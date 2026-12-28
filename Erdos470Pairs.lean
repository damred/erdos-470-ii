/-
Erdős 470(ii). A quantitative lower bound for every large exponent.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Quantitative
public import Erdos470Solution

@[expose] public section

namespace Erdos470
open Filter

/-- The variance coefficient 2⁻³⁰ works for all exponents in each sufficiently
large block. The quantifiers here are simultaneous, before summing scales. -/
theorem uniform_variance :
    ∀ᶠ n in atTop, ∀ j : ℕ, 3*2^64*n ≤ j → j ≤ 6*2^64*n → Local470.AtScale j n :=
  Counting.uniform_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re)

/-- For every sufficiently large k there are at least 2^k / (2^108 k)
distinct ordered pairs of primes 2 < p < q giving primitive weird numbers. -/
theorem primitiveWeird_pair_count :
    ∃ K : ℕ, ∀ k ≥ K, ∃ T : Finset (ℕ × ℕ),
      2^k ≤ 2^108 * k * T.card ∧
      ∀ x ∈ T, x.1.Prime ∧ x.2.Prime ∧ 2 < x.1 ∧ x.1 < x.2 ∧
        PrimitiveWeird (2^k*x.1*x.2) :=
  eventually_atTop.1 (Counting.many_of_uniform_variance uniform_variance)

/-- Count all pairs, in natural numbers with the denominator cleared. -/
theorem W_lower_bound_nat : ∃ K : ℕ, ∀ k ≥ K, 2^k ≤ 2^108 * k * W k := by
  obtain ⟨K,h⟩ := primitiveWeird_pair_count
  exact ⟨K,fun k hk => Counting.ManyPairs.le_count (k:=k) (h k hk)⟩

/-- The quantitative bound with the absolute constant c = 2⁻¹⁰⁸. -/
theorem W_lower_bound :
    ∃ K : ℕ, ∀ k ≥ K, (1/2^108:ℝ) * 2^k / k ≤ (W k:ℝ) := by
  obtain ⟨K,h⟩ := primitiveWeird_pair_count
  refine ⟨max K 1,?_⟩
  intro k hk
  have many : Counting.ManyPairs k := h k ((le_max_left K 1).trans hk)
  exact many.le_count_real ((le_max_right K 1).trans hk)

end Erdos470

#print axioms Erdos470.uniform_variance
#print axioms Erdos470.primitiveWeird_pair_count
#print axioms Erdos470.W_lower_bound
