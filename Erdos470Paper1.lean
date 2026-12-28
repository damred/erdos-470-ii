/-
Erdős 470(ii), Paper I. Unconditional statements.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470MeanSquare
public import Erdos470Melfi
public import Erdos470Profile
public import Erdos470RelativeGaps

@[expose] public section

namespace Erdos470
open Filter Topology

/-! ## Infinitude and consecutive gaps -/

theorem Paper1.erdos_470_ii : Set.Infinite {n : ℕ | PrimitiveWeird n} :=
  erdos_470.parts.ii

theorem Paper1.all_exponents :
    ∃ K : ℕ, ∀ k ≥ K, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      PrimitiveWeird (2^k*p*q) :=
  eventually_atTop.1 primitiveWeird_all_exponents

theorem Paper1.melfi_1 :
    Set.Infinite {m : ℕ | PrimitiveWeird m ∧
      ∃ k p q : ℕ, 0 < k ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k*p*q} :=
  melfi_conjecture_1

/-- Melfi's Conjecture 2. The enumeration runs through all primitive weird numbers. -/
theorem melfi_conjecture_2 :
    liminf (fun i => ((primitiveWeirdNth (i+1):ℝ) - primitiveWeirdNth i) /
      primitiveWeirdNth i) atTop = 0 :=
  Counting.melfi_2_of_clusters erdos_470.parts.ii short_interval_count_nat

/-! ## Prime counts near powers of two -/

open PrimeWindows

/-- A single threshold for the linear blocks used to count pairs and the
larger range used for concentration. The sum includes boundary windows. -/
theorem uniform_variance_sum :
    ∀ᶠ n in atTop, ∀ k : ℕ, 3*2^64*n ≤ k → k ≤ max (6*2^64*n) (6*n^10) →
      let X := 2^(k+2)
      let h := 2^(k/3+n)
      let D := X / h
      ∑ w ∈ Finset.range (X+D), Local470.error X D h w ^ 2 ≤ (1/2^30:ℝ)*D*(h:ℝ)^2 :=
  PrimeWindows.uniform_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re)

/-- The sharper bound holds simultaneously throughout each polynomial block. -/
theorem polynomial_variance :
    ∀ᶠ n in atTop, ∀ k : ℕ, 3*n^10 ≤ k → k ≤ 6*n^10 →
      Local470.DecayingAtScale k n :=
  decay_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re)

/-- The manuscript's local mean square, with the full windows, ordinary prime
counts, real tenth root and integer floor in the length exponent. -/
theorem local_mean_square :
    Tendsto (fun k : ℕ =>
      let X : ℕ := 2^(k+2)
      let n := ⌊((k:ℝ)/3)^((1:ℝ)/10)⌋₊
      let h : ℕ := 2^(k/3+n)
      let D := X / h
      let W := Finset.Icc (X-D) (X+D-h)
      (∑ w ∈ W, ((Wide470.P w h:ℝ) / ((h:ℝ)/Real.log X) - 1)^2) / (W.card:ℝ))
      atTop (𝓝 0) :=
  local_mean_square_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re)

/-! ## Pair counts by exponent and distinct integers by size -/

namespace Paper1

theorem pair_lower_bound :
    ∃ K : ℕ, ∀ k ≥ K, (1/2^108:ℝ)*2^k/k ≤ (W k:ℝ) :=
  W_lower_bound

theorem short_intervals :
    ∀ᶠ k : ℕ in atTop,
      (Real.log 2 / 2^111) * (clusterEnd k)^((1:ℝ)/3) / Real.log (clusterEnd k) ≤
        (P (clusterEnd k):ℝ) - P (clusterStart k) :=
  short_interval_count

theorem counting_order :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2^111)*x^((1:ℝ)/3)/Real.log x ≤ (P x:ℝ) ∧
      (P x:ℝ) ≤ C*x^((1:ℝ)/3)/Real.log x :=
  P_two_sided

theorem nonconvergence (L : ℝ) :
    ¬ Tendsto (fun x : ℝ => (P x:ℝ)*Real.log x/x^((1:ℝ)/3)) atTop (𝓝 L) :=
  P_no_limit L

/-! ## Sharp threshold and concentration profile -/

theorem critical_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      (P x:ℝ) - P (x - x^((7:ℝ)/9)) ≤ C*x^((1:ℝ)/3)/(Real.log x)^2 :=
  P_critical_upper

theorem concentration_iff (θ : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      c*x^((1:ℝ)/3)/Real.log x ≤ (P x:ℝ) - P (x - x^θ)) ↔ (7:ℝ)/9 < θ :=
  P_concentration_iff θ

/-- The same threshold in X works for all θ ≥ 5/9. -/
theorem profile_bounds (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : ℝ, (5:ℝ)/9 ≤ θ →
      X^(min (θ-4/9) (1/3)-ε) ≤ (profile θ X:ℝ) ∧
        (profile θ X:ℝ) ≤ X^(min (θ-4/9) (1/3)+ε) :=
  concentration_profile ε ep

theorem profile_limit (θ : ℝ) (t : (5:ℝ)/9 ≤ θ) :
    Tendsto (fun X : ℝ => Real.log (profile θ X) / Real.log X)
      atTop (𝓝 (min (θ-4/9) (1/3))) :=
  concentration_profile_limit θ t

end Paper1
end Erdos470

#print axioms Erdos470.Paper1.erdos_470_ii
#print axioms Erdos470.Paper1.all_exponents
#print axioms Erdos470.Paper1.melfi_1
#print axioms Erdos470.melfi_conjecture_2
#print axioms Erdos470.uniform_variance_sum
#print axioms Erdos470.polynomial_variance
#print axioms Erdos470.local_mean_square
#print axioms Erdos470.Paper1.pair_lower_bound
#print axioms Erdos470.Paper1.short_intervals
#print axioms Erdos470.Paper1.counting_order
#print axioms Erdos470.Paper1.nonconvergence
#print axioms Erdos470.Paper1.critical_upper
#print axioms Erdos470.Paper1.concentration_iff
#print axioms Erdos470.Paper1.profile_bounds
#print axioms Erdos470.Paper1.profile_limit
