/-
Erdős 470(ii). The local mean square of ordinary prime counts.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Quantitative
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Erdos470.PrimeWindows
open Filter Finset Local470 Topology

/-- All starts of windows [w,w+h) contained in [x-d,x+d). -/
def starts (x d h : ℕ) := Icc (x-d) (x+d-h)

/-- The relative error of the unweighted count, with natural logarithms. -/
noncomputable def discrepancy (x h w : ℕ) : ℝ :=
  (Wide470.P w h:ℝ) / ((h:ℝ) / Real.log x) - 1

noncomputable def meanSquare (x d h : ℕ) : ℝ :=
  (∑ w ∈ starts x d h, discrepancy x h w ^ 2) / ((starts x d h).card:ℝ)

/-- No integer start is lost by working over the naturals. -/
lemma starts_iff {x d h : ℕ} (dx : d ≤ x) (hd : h ≤ d) (hp : 0 < h) (w : ℤ) :
    Set.Ico w (w+h) ⊆ Set.Ico ((x:ℤ)-d) ((x:ℤ)+d) ↔
      ∃ a ∈ starts x d h, (a:ℤ) = w := by
  rw [Set.Ico_subset_Ico_iff (by omega)]
  simp only [starts,mem_Icc]
  constructor
  · intro h
    exact ⟨w.toNat,by omega,by omega⟩
  rintro ⟨a,ha,rfl⟩
  omega

/-- Replacing each log p by log x costs at most 2 in a full window.
The estimate uses only the trivial upper bound of h primes. -/
lemma compare_window {x d h w : ℕ} (hpos : 0 < h) (dp : 0 < d)
    (away : 2*d < x) (exactWidth : d*h = x) (hw : w ∈ starts x d h) :
    |error x d h w - (h:ℝ)*discrepancy x h w| ≤ 2 := by
  have hp : (0:ℝ) < h := by exact_mod_cast hpos
  have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have inside (i : ℕ) (hi : i ∈ Wide470.box w h) : i ∈ Local470.region x d := by
    simp only [Wide470.box,Local470.region,starts,mem_Ico,mem_Icc] at hw hi ⊢
    have := Nat.le_mul_of_pos_left h dp
    omega
  let primes := (Wide470.box w h).filter Nat.Prime
  have eq : error x d h w = (∑ i ∈ primes, Real.log i) - (h:ℝ) := by
    unfold primes error
    rw [sum_filter,sum_congr rfl (fun i hi => show centered x d i =
      (if i.Prime then Real.log i else 0)-1 by rw [centered,ite_eq_left (inside i hi)]),
      sum_sub_distrib,sum_const,Wide470.box,Nat.card_Ico,Nat.add_sub_cancel_left,
      nsmul_eq_mul,mul_one]
  have changeWeight : (h:ℝ)*discrepancy x h w =
      (∑ _i ∈ primes, Real.log x) - (h:ℝ) := by
    rw [discrepancy,div_div_eq_mul_div,sum_const,nsmul_eq_mul]
    change (h:ℝ) * ((primes.card:ℝ) * Real.log x / h - 1) = _
    field_simp
  rw [eq,changeWeight,sub_sub_sub_cancel_right,← sum_sub_distrib]
  apply (Rotation.abs_sum_bound _ _ (C:=2*(d:ℝ)/x) ?_).trans
  · have card : primes.card ≤ h := by
      apply (card_filter_le _ _).trans
      simp [Wide470.box]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity :
      0 ≤ 2*(d:ℝ)/x)).trans
    rw [← mul_div_assoc,div_le_iff₀ xp]
    linarith only [show (d:ℝ)*h = x by exact_mod_cast exactWidth]
  intro i hi
  obtain ⟨l,r⟩ := mem_Ico.mp (inside i (mem_filter.mp hi).1)
  exact Sift.log_gap (by exact_mod_cast dp) (by exact_mod_cast away)
    (by exact_mod_cast (show x ≤ i+d by omega)) (by exact_mod_cast r.le)

/-- Pass from the variance over all starts to the average over the full windows. -/
lemma meanSquare_le {x d h : ℕ} {c : ℝ} (hc : 0 ≤ c) (hp : 0 < h) (hd : h ≤ d)
    (away : 2*d < x) (exactWidth : d*h = x)
    (variance : corr x d h ≤ c*d*(h:ℝ)^2) :
    meanSquare x d h ≤ 2*c + 8/(h:ℝ)^2 := by
  have dp := hp.trans_le hd
  have card : d ≤ (starts x d h).card := by rw [starts,Nat.card_Icc]; omega
  have cp : (0:ℝ) < (starts x d h).card := by exact_mod_cast dp.trans_le card
  have hr : (0:ℝ) < h := by exact_mod_cast hp
  have sub : starts x d h ⊆ range (x+d) := by
    simp only [Finset.subset_iff,starts,mem_Icc,mem_range]
    omega
  have total : ∑ w ∈ starts x d h, error x d h w ^ 2 ≤
      c * ((starts x d h).card:ℝ) * (h:ℝ)^2 := by
    rw [adjoint] at variance
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      (variance.trans (by gcongr))
  rw [meanSquare,div_le_iff₀ cp]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [mul_sum]
  calc
    _ ≤ ∑ w ∈ starts x d h, (2 * error x d h w ^ 2 + 8) := by
      apply sum_le_sum
      intro w hw
      have diff := abs_le.mp (compare_window hp dp away exactWidth hw)
      have step := sq_le_sq' diff.1 diff.2
      nlinarith only [step,sq_nonneg (2*error x d h w - (h:ℝ)*discrepancy x h w)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      apply (add_le_add (mul_le_mul_of_nonneg_left total (by norm_num : (0:ℝ) ≤ 2))
        le_rfl).trans_eq
      field_simp

/-- The manuscript parameter, with real division inside the tenth root. -/
noncomputable def parameter (j : ℕ) : ℕ := ⌊((j:ℝ)/3)^((1:ℝ)/10)⌋₊

def center (j : ℕ) : ℕ := 2^(j+2)
def lengthAt (j n : ℕ) : ℕ := 2^(j/3+n)
def radiusAt (j n : ℕ) : ℕ := center j / lengthAt j n

lemma parameter_bounds (j : ℕ) :
    3*parameter j^10 ≤ j ∧ j < 3*(parameter j+1)^10 := by
  let r := ((j:ℝ)/3)^((1:ℝ)/10)
  have rp : 0 ≤ r := by unfold r; positivity
  have eq : r^10 = (j:ℝ)/3 := by
    simpa [r,one_div] using Real.rpow_inv_natCast_pow
      (show 0 ≤ (j:ℝ)/3 by positivity) (show (10:ℕ) ≠ 0 by decide)
  have lo : (parameter j:ℝ) ≤ r := Nat.floor_le rp
  have hi : r < (parameter j:ℝ)+1 := Nat.lt_floor_add_one r
  constructor
  · have l := pow_le_pow_left₀ (Nat.cast_nonneg _) lo 10
    rw [eq] at l
    exact_mod_cast (show 3*(parameter j:ℝ)^10 ≤ j by linarith)
  have u := pow_lt_pow_left₀ hi rp (by decide : (10:ℕ) ≠ 0)
  rw [eq] at u
  exact_mod_cast (show (j:ℝ) < 3*((parameter j:ℝ)+1)^10 by linarith)

lemma parameter_tendsto : Tendsto parameter atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (3*N^10)] with j hj
  by_contra! h
  have := Nat.pow_le_pow_left (show parameter j + 1 ≤ N from h) 10
  have := (parameter_bounds j).2
  omega

lemma block {j : ℕ} (a : 20 ≤ parameter j) :
    3*parameter j^10 ≤ j ∧ j ≤ 6*parameter j^10 := by
  obtain ⟨l,r⟩ := parameter_bounds j
  have t := Nat.pow_le_pow_left (show 20*(parameter j+1) ≤ 21*parameter j by omega) 10
  rw [mul_pow,mul_pow] at t
  norm_num at t
  exact ⟨l,by omega⟩

lemma linear_lower {n j : ℕ} (a : 1000 ≤ n) (l : 3*n^10 ≤ j) :
    3*2^64*n ≤ j := by
  have b : 2^64 ≤ n^9 := (by decide : 2^64 ≤ (1000:ℕ)^9).trans (Nat.pow_le_pow_left a 9)
  rw [pow_succ n 9] at l
  exact (by rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ b) :
    3*2^64*n ≤ 3*(n^9*n)).trans l

/-- In particular, the integer division defining the radius is exact. -/
lemma geometry {j n : ℕ} (a : 5 ≤ n) (l : 3*2^64*n ≤ j) :
    0 < lengthAt j n ∧ lengthAt j n ≤ radiusAt j n ∧
    2*radiusAt j n < center j ∧ radiusAt j n * lengthAt j n = center j := by
  have hp : 0 < lengthAt j n := by unfold lengthAt; positivity
  have e : center j = 2^(j+2-(j/3+n)) * lengthAt j n := by
    unfold center lengthAt
    rw [← pow_add,Nat.sub_add_cancel (by omega : j/3+n ≤ j+2)]
  have d : radiusAt j n = 2^(j+2-(j/3+n)) := by
    rw [radiusAt,e,Nat.mul_div_cancel _ hp]
  refine ⟨hp,?_,?_,by rw [d,← e]⟩
  · rw [d,lengthAt]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [d,mul_comm,← pow_succ,center]
  exact pow_lt_pow_right₀ (by decide) (by omega)

/-- Uniform decay for every exponent in each sufficiently late polynomial block. -/
theorem decay_of_estimates (est : Mellin.Estimates) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 3*n^10 ≤ j → j ≤ 6*n^10 → DecayingAtScale j n := by
  have input : ∀ᶠ n in atTop, Mode.QuadraticInput n :=
    ((Mellin.estimates_apply est).and Mellin.eventual).mono
      (fun _ z => Mellin.quadratic z.2 z.1)
  filter_upwards [witness (Mode.local_mean_square input),Mode.variance_decay,input,
    eventually_ge_atTop 1000] with n ok bound q a
  intro j lo hi
  by_contra fail
  exact no_decay_miss ok (bound q) ⟨j,linear_lower a lo,lo,hi,fail⟩

/-- The full quantitative block, with the adjoint expanded into squared errors. -/
theorem uniform_of_estimates (est : Mellin.Estimates) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 3*2^64*n ≤ j → j ≤ max (6*2^64*n) (6*n^10) →
      let x := center j
      let h := lengthAt j n
      let d := radiusAt j n
      ∑ w ∈ range (x+d), error x d h w ^ 2 ≤ (1/2^30:ℝ)*d*(h:ℝ)^2 := by
  have input : ∀ᶠ n in atTop, Mode.QuadraticInput n :=
    ((Mellin.estimates_apply est).and Mellin.eventual).mono
      (fun _ z => Mellin.quadratic z.2 z.1)
  filter_upwards [witness (Mode.local_mean_square input),eventually_ge_atTop 5] with n ok a
  intro j lo hi
  have bound : AtScale j n := by
    by_contra fail
    exact no_miss ok ⟨j,lo,hi,.inr fail⟩
  have valid : Fold470.valid j (j/3+n) := by unfold Fold470.valid; omega
  have g := Fold470.automatic valid
  have x : center j = 2*(Fold470.S₀ j+1) := by
    rw [center,Fold470.S₀_eq,pow_succ _ (j+1),mul_comm]
  have d : radiusAt j n = radius (Fold470.U j (j/3+n)) (lengthAt j n) := by
    have hp := (geometry a lo).1
    rw [radiusAt,x,(location g).1]
    exact Nat.mul_div_cancel _ hp
  dsimp only
  rw [← adjoint,x,d]
  exact bound

noncomputable def localMeanSquare (j : ℕ) : ℝ :=
  meanSquare (center j) (radiusAt j (parameter j)) (lengthAt j (parameter j))

theorem local_mean_square_of_estimates (est : Mellin.Estimates) :
    Tendsto localMeanSquare atTop (𝓝 0) := by
  have nt : Tendsto (fun j => (parameter j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp parameter_tendsto
  have ht : Tendsto (fun j => (lengthAt j (parameter j):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ nt
    intro j
    apply Nat.cast_le.mpr
    exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le)
  have t : Tendsto (fun j => 2*(100000044/(parameter j:ℝ)^7) +
      8/(lengthAt j (parameter j):ℝ)^2) atTop (𝓝 0) := by
    have first : Tendsto (fun j => 100000044/(parameter j:ℝ)^7) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 7 ≠ 0)).comp nt)
    have last : Tendsto (fun j => 8/(lengthAt j (parameter j):ℝ)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
    simpa using (first.const_mul 2).add last
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact Eventually.of_forall fun j => by unfold localMeanSquare meanSquare; positivity
  filter_upwards [parameter_tendsto.eventually (decay_of_estimates est),
    parameter_tendsto.eventually (eventually_ge_atTop 1000)] with j decay age
  obtain ⟨lo,hi⟩ := block (j:=j) (by omega)
  obtain ⟨hp,hd,away,eq⟩ := geometry (by omega) (linear_lower age lo)
  exact meanSquare_le (by positivity) hp hd away eq (decay j lo hi)

end Erdos470.PrimeWindows

#print axioms Erdos470.PrimeWindows.uniform_of_estimates
#print axioms Erdos470.PrimeWindows.decay_of_estimates
#print axioms Erdos470.PrimeWindows.local_mean_square_of_estimates
