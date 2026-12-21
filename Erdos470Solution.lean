/-
Erdős 470(ii). Infinitely many primitive weird numbers.
SPDX-License-Identifier: Apache-2.0

Main comes from leanprover-community/riemann-hypothesis, the community
edition of the Dirichlet GRH proof by Levent Alpöge with Claude.
The precise revision is recorded in lake-manifest.json.
-/
module

public import Erdos470GRH
public import Main

@[expose] public section

namespace Erdos470
open Filter

theorem erdos_470.parts.ii : Set.Infinite {n : ℕ | PrimitiveWeird n} :=
  Local470.Analytic.erdos_470_ii LFunction_ne_zero_of_half_lt_re

/-- For every sufficiently large exponent there are two distinct odd primes
giving a primitive weird number with exactly this power of two. -/
theorem primitiveWeird_all_exponents :
    ∀ᶠ k : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      PrimitiveWeird (2^k*p*q) :=
  Local470.Analytic.family LFunction_ne_zero_of_half_lt_re

/-- Recover the earlier subsequence as a corollary. -/
theorem primitiveWeird_family :
    ∀ᶠ n : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      PrimitiveWeird (2^(3*n^10)*p*q) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 primitiveWeird_all_exponents
  filter_upwards [eventually_ge_atTop K] with n hn
  exact hK _ (by have := Nat.le_self_pow (by decide : 10 ≠ 0) n; omega)

end Erdos470
