/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Erdos470Paper1

/-!
# Proofs of the statements in Erdos470Paper1Challenge

The definitions below repeat those of the Challenge. The first section shows that they
agree with the definitions used in the development. The theorems then follow from the
results collected in `Erdos470Paper1` and the modules it imports.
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

/-! ## The definitions agree with those of the development -/

lemma mem_family {k m : ℕ} : m ∈ family k ↔ Erdos470.PrimitiveWeird m ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k * p * q := Iff.rfl

lemma family_eq (k : ℕ) :
    family k = (fun x : ℕ × ℕ => 2^k * x.1 * x.2) '' primePairs k := by
  ext m
  constructor
  · rintro ⟨w,p,q,hp,hq,gt,lt,rfl⟩
    exact ⟨(p,q),⟨hp,hq,gt,lt,w⟩,rfl⟩
  · rintro ⟨⟨p,q⟩,⟨hp,hq,gt,lt,w⟩,rfl⟩
    exact ⟨w,p,q,hp,hq,gt,lt,rfl⟩

lemma W_eq (k : ℕ) : W k = Erdos470.W k := by
  rw [W,family_eq,Erdos470.W]
  exact Set.InjOn.ncard_image fun x hx y hy e => Counting.unique_pair hx hy e

lemma P_eq (x : ℝ) : P x = Erdos470.P x := by
  rw [P,Erdos470.P]
  congr 1
  ext m
  constructor
  · rintro ⟨le,k,hk,w,p,q,h⟩
    exact ⟨le,w,k,p,q,hk,h⟩
  · rintro ⟨le,w,k,p,q,hk,h⟩
    exact ⟨le,k,hk,w,p,q,h⟩

lemma end_eq (k : ℕ) : (16:ℝ) * 8^k = clusterEnd k := by
  rw [clusterEnd,pow_add,pow_mul]
  norm_num
  ring

/-- Eventually `x^(1/3) / log x` is positive. -/
lemma scale_pos : ∀ᶠ x : ℝ in atTop, 0 < x^((1:ℝ)/3) / Real.log x := by
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) (Real.log_pos hx)

/-! ## Theorem 1. Infinitude and counting -/

/-- For every sufficiently large exponent `k` there are at least `2^k / (2^108 * k)`
integers in the family. In particular every sufficiently large exponent occurs. -/
theorem pair_count :
    ∃ K : ℕ, ∀ k ≥ K, (2:ℝ)^k / (2^108 * k) ≤ W k :=
  by
  obtain ⟨K,h⟩ := W_lower_bound
  refine ⟨K,fun k hk => ?_⟩
  rw [W_eq]
  refine le_trans (le_of_eq ?_) (h k hk)
  rw [div_mul_eq_mul_div,one_mul,div_div]

/-- `P x` has exact order `x^(1/3) / log x`. Both constants are absolute. -/
theorem counting_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      c * x^((1:ℝ)/3) / Real.log x ≤ P x ∧
      (P x : ℝ) ≤ C * x^((1:ℝ)/3) / Real.log x :=
  by
  obtain ⟨C,hC,h⟩ := P_two_sided
  refine ⟨Real.log 2 / 2^111,C,by positivity,hC,?_⟩
  filter_upwards [h] with x hx
  rwa [P_eq]

/-- Erdős 470(ii). There are infinitely many primitive weird numbers. -/
theorem erdos_470_ii : {n : ℕ | PrimitiveWeird n}.Infinite :=
  erdos_470.parts.ii

/-- Melfi's first conjecture, with a positive exponent and distinct odd primes.
The set consists of integers, so repeated representations could not make it infinite. -/
theorem melfi_1 : {m : ℕ | ∃ k : ℕ, 0 < k ∧ m ∈ family k}.Infinite :=
  by
  refine melfi_conjecture_1.mono ?_
  rintro m ⟨w,k,p,q,hk,h⟩
  exact ⟨k,hk,w,p,q,h⟩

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
  by
  refine (PrimeWindows.local_mean_square_of_estimates
    (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re)).congr' ?_
  filter_upwards [PrimeWindows.parameter_tendsto.eventually (eventually_ge_atTop 1000)]
    with k age
  obtain ⟨lo,_⟩ := PrimeWindows.block (j:=k) (by omega)
  obtain ⟨hp,hd,away,_⟩ :=
    PrimeWindows.geometry (j:=k) (by omega) (PrimeWindows.linear_lower age lo)
  have set : PrimeWindows.starts (PrimeWindows.center k)
      (PrimeWindows.radiusAt k (PrimeWindows.parameter k))
      (PrimeWindows.lengthAt k (PrimeWindows.parameter k)) =
      (Finset.range (PrimeWindows.center k +
        PrimeWindows.radiusAt k (PrimeWindows.parameter k))).filter fun w =>
        PrimeWindows.center k ≤ w + PrimeWindows.radiusAt k (PrimeWindows.parameter k) ∧
        w + PrimeWindows.lengthAt k (PrimeWindows.parameter k) ≤ PrimeWindows.center k +
          PrimeWindows.radiusAt k (PrimeWindows.parameter k) := by
    ext w
    simp only [PrimeWindows.starts,Finset.mem_Icc,Finset.mem_filter,Finset.mem_range]
    omega
  rw [PrimeWindows.localMeanSquare,PrimeWindows.meanSquare,set]
  rfl

/-! ## Theorem 3. The sharp concentration threshold

When `H ≥ 0`, the number `P x - P (x - H)` counts the members of the family in
`(x-H, x]`. -/

/-- Above `7/9` there is a cluster just below every sufficiently large `X = 16 * 8^k`.
The constant depends on `ε`. -/
theorem cluster_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      let X : ℝ := 16 * 8^k
      c * X^((1:ℝ)/3) / Real.log X ≤ (P X : ℝ) - P (X - X^((7:ℝ)/9 + ε)) :=
  by
  obtain ⟨c,hc,h⟩ := P_supercritical_lower ε hε
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with k hk
  simpa only [P_eq,end_eq] using hk

/-- At the endpoint `7/9` every sufficiently late interval misses the order of `P x`
by a full logarithm. -/
theorem critical_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      (P x : ℝ) - P (x - x^((7:ℝ)/9)) ≤ C * x^((1:ℝ)/3) / (Real.log x)^2 :=
  by
  simpa only [P_eq] using P_critical_upper

/-- For a fixed real `θ`, intervals `(x - x^θ, x]` contain a fixed positive fraction of
all members up to `x` for arbitrarily large `x` exactly when `θ > 7/9`. -/
theorem concentration_iff (θ : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ x : ℝ in atTop, c * P x ≤ (P x : ℝ) - P (x - x^θ)) ↔
      (7:ℝ)/9 < θ :=
  by
  simp only [P_eq]
  rw [← P_concentration_iff θ]
  obtain ⟨C,hC,two⟩ := P_two_sided
  have cp : (0:ℝ) < Real.log 2 / 2^111 := by positivity
  constructor
  · rintro ⟨c,hc,many⟩
    refine ⟨c * (Real.log 2 / 2^111),mul_pos hc cp,fun X => ?_⟩
    obtain ⟨x,h,⟨lo,_⟩,le⟩ := (many.and_eventually (two.and (eventually_ge_atTop X))).exists
    refine ⟨x,le,le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left lo hc.le).trans h)⟩
    ring
  · rintro ⟨c,hc,many⟩
    refine ⟨c / C,div_pos hc hC,?_⟩
    have often : ∃ᶠ x : ℝ in atTop, c*x^((1:ℝ)/3)/Real.log x ≤
        (Erdos470.P x:ℝ) - Erdos470.P (x - x^θ) :=
      frequently_atTop.2 fun X => by
        obtain ⟨x,le,h⟩ := many X
        exact ⟨x,le,h⟩
    refine (often.and_eventually two).mono ?_
    rintro x ⟨h,_,hi⟩
    refine le_trans ?_ h
    calc
      c / C * (Erdos470.P x:ℝ) ≤ c / C * (C*x^((1:ℝ)/3)/Real.log x) :=
        mul_le_mul_of_nonneg_left hi (div_pos hc hC).le
      _ = _ := by field_simp

/-! ## Theorem 4. The concentration profile -/

/-- One constant and one threshold for `x` work for every length `0 ≤ H ≤ x^(7/9)`. -/
theorem interval_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ x^((7:ℝ)/9) →
      (P x : ℝ) - P (x - H) ≤ C * (x^((1:ℝ)/9) + H / x^((4:ℝ)/9)) :=
  by
  refine ⟨10^14,by positivity,?_⟩
  simpa only [P_eq] using P_profile_upper

/-- Let `F` be the maximum of `P x - P (x - x^θ)` over `X/16 ≤ x ≤ X`. The two parts
say that `X^(a-ε) ≤ F ≤ X^(a+ε)` with `a = min (θ - 4/9) (1/3)`. The threshold for `X`
depends on `ε` alone and is uniform over all `θ ≥ 5/9`. -/
theorem concentration_profile (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : ℝ, (5:ℝ)/9 ≤ θ →
      (∃ x ∈ Set.Icc (X/16) X,
        X^(min (θ - 4/9) (1/3) - ε) ≤ (P x : ℝ) - P (x - x^θ)) ∧
      ∀ x ∈ Set.Icc (X/16) X,
        (P x : ℝ) - P (x - x^θ) ≤ X^(min (θ - 4/9) (1/3) + ε) :=
  by
  filter_upwards [Erdos470.concentration_profile ε hε,eventually_gt_atTop 0] with X h hX
  intro θ hθ
  obtain ⟨lo,hi⟩ := h θ hθ
  have cast {x : ℝ} (hx : x ∈ Set.Icc (X/16) X) :
      (intervalCount x (x^θ):ℝ) = (P x:ℝ) - P (x - x^θ) := by
    rw [P_eq,P_eq]
    exact Profile.cast_count (Real.rpow_nonneg ((by positivity : 0 ≤ X/16).trans hx.1) θ)
  constructor
  · obtain ⟨x,hx,eq⟩ := Profile.attained θ hX.le
    exact ⟨x,hx,by rw [← cast hx,eq]; exact lo⟩
  · intro x hx
    rw [← cast hx]
    exact (Nat.cast_le.mpr (Profile.le_profile hx.1 hx.2)).trans hi

/-! ## Corollary. Oscillation and consecutive gaps -/

/-- The normalized count has no finite limit. By `counting_order` it stays bounded, so
it has no infinite limit either. -/
theorem no_limit (L : ℝ) :
    ¬Tendsto (fun x : ℝ => P x * Real.log x / x^((1:ℝ)/3)) atTop (𝓝 L) :=
  by
  simpa only [P_eq] using P_no_limit L

/-- Melfi's second conjecture. `Nat.nth PrimitiveWeird` lists all primitive weird
numbers in increasing order, starting from index zero. The list is infinite by
`erdos_470_ii`. Relative gaps between consecutive terms fall below every `ε > 0`
arbitrarily far out. Since the gaps are nonnegative, this says that their lower limit
is zero. -/
theorem melfi_2 (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ i ≥ N, ((Nat.nth PrimitiveWeird (i+1) : ℝ) - Nat.nth PrimitiveWeird i) /
      Nat.nth PrimitiveWeird i < ε :=
  by
  have clusters : Counting.FrequentClusters := short_interval_count_nat
  have often := Counting.small_gaps erdos_470.parts.ii clusters (half_pos hε)
  obtain ⟨i,hi,h⟩ := frequently_atTop.1 often N
  exact ⟨i,hi,lt_of_le_of_lt h (half_lt_self hε)⟩

end Erdos470.PaperI
