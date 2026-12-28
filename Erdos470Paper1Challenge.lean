/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.FactorisationProperties

/-!
# Infinitude and sharp concentration of primitive weird numbers

The statements of the four theorems and the corollary of the paper of the same name by
Damian Reda. A natural number is weird if its proper divisors sum to more than the number
but no subset of them sums to it. It is primitive weird if in addition none of its proper
divisors is weird.

The paper studies the primitive weird numbers `2^k * p * q` with `k ≥ 1` and primes
`2 < p < q`. `W k` counts them at one exponent and `P x` counts them up to `x`. All
logarithms are natural. No statement assumes a hypothesis on primes or on zeros of
`L`-functions. None gives a numerical value for how large is sufficiently large.

Only Mathlib is imported. The proofs are in `Erdos470Paper1Answer`.
-/

@[expose] public section
namespace Erdos470.PaperI
open Filter Topology

/-- A primitive weird number is weird and has no weird proper divisor. Here `Nat.Weird`
is Mathlib's definition. The proper divisors sum to more than the number, and no set of
proper divisors sums to the number itself. -/
def PrimitiveWeird (n : ℕ) : Prop :=
  n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

/-- The primitive weird numbers `2^k * p * q` with exponent exactly `k` and primes
`2 < p < q`. For `k ≥ 1` this is the set `𝒜_k` of the paper. -/
def family (k : ℕ) : Set ℕ :=
  {m | PrimitiveWeird m ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k * p * q}

/-- `W k` counts the integers in `family k`. By unique factorization this is also the
number of pairs `(p, q)`. The set is finite for every `k`. For an infinite set
`Set.ncard` would return `0`, so the lower bound below could not hold by accident. -/
noncomputable def W (k : ℕ) : ℕ := (family k).ncard

/-- `P x` counts the distinct integers up to the real number `x` that lie in `family k`
for some `k ≥ 1`. The set is finite because its elements are at most `x`. -/
noncomputable def P (x : ℝ) : ℕ :=
  {m : ℕ | (m:ℝ) ≤ x ∧ ∃ k : ℕ, 0 < k ∧ m ∈ family k}.ncard

/-! ## Theorem 1. Infinitude and counting -/

/-- For every sufficiently large exponent `k` there are at least `2^k / (2^108 * k)`
integers in the family. In particular every sufficiently large exponent occurs. -/
theorem pair_count :
    ∃ K : ℕ, ∀ k ≥ K, (2:ℝ)^k / (2^108 * k) ≤ W k :=
  by sorry

/-- `P x` has exact order `x^(1/3) / log x`. Both constants are absolute. -/
theorem counting_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      c * x^((1:ℝ)/3) / Real.log x ≤ P x ∧
      (P x : ℝ) ≤ C * x^((1:ℝ)/3) / Real.log x :=
  by sorry

/-- Erdős 470(ii). There are infinitely many primitive weird numbers. -/
theorem erdos_470_ii : {n : ℕ | PrimitiveWeird n}.Infinite :=
  by sorry

/-- Melfi's first conjecture, with a positive exponent and distinct odd primes.
The set consists of integers, so repeated representations could not make it infinite. -/
theorem melfi_1 : {m : ℕ | ∃ k : ℕ, 0 < k ∧ m ∈ family k}.Infinite :=
  by sorry

/-! ## Theorem 2. Local mean square for primes near powers of two -/

/-- For each `k` put `X = 2^(k+2)`, `n = ⌊(k/3)^(1/10)⌋` with real division inside the
root, `h = 2^(⌊k/3⌋+n)` and `D = X / h`. The division defining `D` is exact, since both
numbers are powers of two and `h` divides `X`. Let `S` be the set of all starts `w` with
`[w, w+h) ⊆ [X-D, X+D)`. The conditions are written without subtraction. The average
over `S` of the squared relative error in the number of primes in `[w, w+h)`, compared
with `h / log X`, tends to zero as `k` tends to infinity. -/
theorem local_mean_square :
    Tendsto (fun k : ℕ =>
      let X : ℕ := 2^(k+2)
      let n : ℕ := ⌊((k:ℝ)/3)^((1:ℝ)/10)⌋₊
      let h : ℕ := 2^(k/3+n)
      let D : ℕ := X / h
      let S : Finset ℕ := (Finset.range (X+D)).filter fun w => X ≤ w+D ∧ w+h ≤ X+D
      (∑ w ∈ S, ((((Finset.Ico w (w+h)).filter Nat.Prime).card : ℝ) /
        ((h:ℝ) / Real.log X) - 1)^2) / (S.card : ℝ))
      atTop (𝓝 0) :=
  by sorry

/-! ## Theorem 3. The sharp concentration threshold

When `H ≥ 0`, the number `P x - P (x - H)` counts the members of the family in
`(x-H, x]`. -/

/-- Above `7/9` there is a cluster just below every sufficiently large `X = 16 * 8^k`.
The constant depends on `ε`. -/
theorem cluster_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      let X : ℝ := 16 * 8^k
      c * X^((1:ℝ)/3) / Real.log X ≤ (P X : ℝ) - P (X - X^((7:ℝ)/9 + ε)) :=
  by sorry

/-- At the endpoint `7/9` every sufficiently late interval misses the order of `P x`
by a full logarithm. -/
theorem critical_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      (P x : ℝ) - P (x - x^((7:ℝ)/9)) ≤ C * x^((1:ℝ)/3) / (Real.log x)^2 :=
  by sorry

/-- For a fixed real `θ`, intervals `(x - x^θ, x]` contain a fixed positive fraction of
all members up to `x` for arbitrarily large `x` exactly when `θ > 7/9`. -/
theorem concentration_iff (θ : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ x : ℝ in atTop, c * P x ≤ (P x : ℝ) - P (x - x^θ)) ↔
      (7:ℝ)/9 < θ :=
  by sorry

/-! ## Theorem 4. The concentration profile -/

/-- One constant and one threshold for `x` work for every length `0 ≤ H ≤ x^(7/9)`. -/
theorem interval_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ x^((7:ℝ)/9) →
      (P x : ℝ) - P (x - H) ≤ C * (x^((1:ℝ)/9) + H / x^((4:ℝ)/9)) :=
  by sorry

/-- Let `F` be the maximum of `P x - P (x - x^θ)` over `X/16 ≤ x ≤ X`. The two parts
say that `X^(a-ε) ≤ F ≤ X^(a+ε)` with `a = min (θ - 4/9) (1/3)`. The threshold for `X`
depends on `ε` alone and is uniform over all `θ ≥ 5/9`. -/
theorem concentration_profile (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : ℝ, (5:ℝ)/9 ≤ θ →
      (∃ x ∈ Set.Icc (X/16) X,
        X^(min (θ - 4/9) (1/3) - ε) ≤ (P x : ℝ) - P (x - x^θ)) ∧
      ∀ x ∈ Set.Icc (X/16) X,
        (P x : ℝ) - P (x - x^θ) ≤ X^(min (θ - 4/9) (1/3) + ε) :=
  by sorry

/-! ## Corollary. Oscillation and consecutive gaps -/

/-- The normalized count has no finite limit. By `counting_order` it stays bounded, so
it has no infinite limit either. -/
theorem no_limit (L : ℝ) :
    ¬Tendsto (fun x : ℝ => P x * Real.log x / x^((1:ℝ)/3)) atTop (𝓝 L) :=
  by sorry

/-- Melfi's second conjecture. `Nat.nth PrimitiveWeird` lists all primitive weird
numbers in increasing order, starting from index zero. The list is infinite by
`erdos_470_ii`. Relative gaps between consecutive terms fall below every `ε > 0`
arbitrarily far out. Since the gaps are nonnegative, this says that their lower limit
is zero. -/
theorem melfi_2 (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ i ≥ N, ((Nat.nth PrimitiveWeird (i+1) : ℝ) - Nat.nth PrimitiveWeird i) /
      Nat.nth PrimitiveWeird i < ε :=
  by sorry

end Erdos470.PaperI
