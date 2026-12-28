/-
Erdős 470(ii). Maxima on fixed multiplicative ranges.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Critical

@[expose] public section

namespace Erdos470

/-- Count distinct integers in the interval open at the left endpoint. -/
noncomputable def intervalCount (x H : ℝ) : ℕ := P x - P (x-H)

/-- The maximum at scale X, with a window of length x^θ at each endpoint x. -/
noncomputable def profile (θ X : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ Set.Icc (X/16) X, intervalCount x (x^θ) = n}

namespace Profile

lemma bounded (θ X : ℝ) :
    BddAbove {n : ℕ | ∃ x ∈ Set.Icc (X/16) X, intervalCount x (x^θ) = n} := by
  refine ⟨P X,?_⟩
  rintro n ⟨x,h,rfl⟩
  exact (Nat.sub_le _ _).trans (P_mono h.2)

lemma le_profile {θ X x : ℝ} (l : X/16 ≤ x) (u : x ≤ X) :
    intervalCount x (x^θ) ≤ profile θ X :=
  le_csSup (bounded θ X) ⟨x,⟨l,u⟩,rfl⟩

lemma attained (θ : ℝ) {X : ℝ} (hx : 0 ≤ X) :
    ∃ x ∈ Set.Icc (X/16) X, intervalCount x (x^θ) = profile θ X := by
  have ne : {n : ℕ | ∃ x ∈ Set.Icc (X/16) X, intervalCount x (x^θ) = n}.Nonempty :=
    ⟨_,X,⟨by linarith,le_rfl⟩,rfl⟩
  exact Nat.sSup_mem ne (bounded θ X)

lemma cast_count {x H : ℝ} (h : 0 ≤ H) :
    (intervalCount x H:ℝ) = (P x:ℝ) - P (x-H) :=
  Nat.cast_sub (P_mono (sub_le_self x h))

end Profile
end Erdos470

/-! ## Cover the known clusters by shorter intervals -/

namespace Erdos470.Profile
open Filter Counting

variable {X θ t z w α : ℝ}

/-- Cover (z,w] by n steps. No endpoint below z has to qualify for the maximum. -/
lemma cover_steps (hz : X/16 ≤ z) (wx : w ≤ X) {H : ℝ} (hp : 0 ≤ H)
    (wide : ∀ y ∈ Set.Icc z X, H ≤ y^θ) (n : ℕ) (h : w ≤ z+n*H) :
    (P w:ℝ) ≤ P z+n*(profile θ X:ℝ) := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at h ⊢
    exact Nat.cast_le.mpr (P_mono h)
  | succ n ih =>
    by_cases small : w ≤ z
    · exact (Nat.cast_le.mpr (P_mono small)).trans (le_add_of_nonneg_right (by positivity))
    have wz := le_of_not_ge small
    have le := wide w ⟨wz,wx⟩
    have b := (Nat.cast_le (α:=ℝ)).mpr (le_profile (θ:=θ) (hz.trans wz) wx)
    rw [cast_count (hp.trans le)] at b
    rw [Nat.cast_succ] at h ⊢
    have step := ih (show w-w^θ ≤ X by linarith only [wx,le,hp])
      (by linarith only [le,h])
    linarith only [step,b]

lemma rescale (hx : 1 ≤ X) (low : X/16 ≤ w) (up : w ≤ X) (ht : t ≤ 1) :
    X^t ≤ 16*w^t := by
  have xp := zero_lt_one.trans_le hx
  have wp : 0 < w := by linarith
  calc
    _ = X^(t-1)*X := by rw [← Real.rpow_add_one xp.ne',sub_add_cancel]
    _ ≤ w^(t-1)*(16*w) := by
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos wp up (by linarith)) (by linarith)
        xp.le (by positivity)
    _ = 16*w^t := by rw [mul_left_comm,← Real.rpow_add_one wp.ne',sub_add_cancel]

lemma partition_cluster (hx : 16 ≤ X) (low : X/16 ≤ z) (up : w ≤ X)
    (len : w-z ≤ X^α) (ta : t ≤ α) (tu : t ≤ 1) (le : t ≤ θ) :
    (P w:ℝ) - P z ≤ 17*X^(α-t)*profile θ X := by
  have one : 1 ≤ X := by linarith
  have xp := zero_lt_one.trans_le one
  let n := ⌈16*X^(α-t)⌉₊
  have big : 1 ≤ X^(α-t) := Real.one_le_rpow one (sub_nonneg.mpr ta)
  have size : (n:ℝ) ≤ 17*X^(α-t) := by
    have h : (n:ℝ) < 16*X^(α-t)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [big,h]
  have pay : w ≤ z+n*(X^t/16) := by
    have h : X^α ≤ n*(X^t/16) := by
      calc
        X^α = 16*X^(α-t)*(X^t/16) := by
          rw [show 16*X^(α-t)*(X^t/16) = X^(α-t)*X^t by ring,← Real.rpow_add xp,sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    linarith only [len,h]
  have wide (y) (hy : y ∈ Set.Icc z X) : X^t/16 ≤ y^θ := by
    have l := low.trans hy.1
    have h := rescale one l hy.2 tu
    exact (show X^t/16 ≤ y^t by linarith only [h]).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx,l]) le)
  have c := cover_steps low up (by positivity) wide n pay
  exact (sub_le_iff_le_add'.mpr c).trans (mul_le_mul_of_nonneg_right size (Nat.cast_nonneg _))

end Erdos470.Profile

/-! ## A lower bound uniform in the window exponent -/

namespace Erdos470
open Filter

/-- The power governing the maximum at lengths x^θ for θ ≥ 5/9. -/
noncomputable def profileExponent (θ : ℝ) := min (θ-4/9) (1/3)

namespace Profile
open Counting

lemma pay_log {c δ : ℝ} (cp : 0 < c) (dp : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, 272*Real.log X ≤ c*X^δ := by
  have t := tendsto_rpow_atTop (half_pos dp)
  filter_upwards [t.eventually (eventually_ge_atTop (272/(c*(δ/2)))),
    eventually_gt_atTop 1] with X big hx
  have xp := zero_lt_one.trans hx
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos xp (δ/2))
  rw [Real.log_rpow xp] at h
  have b : 272 ≤ X^(δ/2)*(c*(δ/2)) := (div_le_iff₀ (by positivity)).mp big
  have eq : X^δ = X^(δ/2)*X^(δ/2) := by rw [← Real.rpow_add xp,add_halves]
  apply le_of_mul_le_mul_left _ (half_pos dp)
  rw [eq]
  linarith only [h,mul_le_mul_of_nonneg_right b (Real.rpow_pos_of_pos xp (δ/2)).le]

/-- Shorten one large cluster by averaging. A single exponent δ for
the original cluster suffices for all target window exponents θ. -/
theorem lower (est : Local470.Mellin.Estimates) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : ℝ, X^(profileExponent θ-ε) ≤ (profile θ X:ℝ) := by
  let δ := min (ε/2) (1/100)
  have dp : 0 < δ := lt_min (half_pos ep) (by norm_num)
  have de : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  let α := 7/9 + δ
  have ap : 0 ≤ α := by unfold α; positivity
  have au : α ≤ 4/5 := by
    have : δ ≤ 1/100 := min_le_right _ _
    unfold α
    linarith
  obtain ⟨c,cp,clusters⟩ := P_concentration_of_estimates est δ dp
  obtain ⟨K,hK⟩ := eventually_atTop.1 clusters
  filter_upwards [eventually_ge_atTop (clusterEnd (max K 1)),
    eventually_ge_atTop 32,pay_log cp (sub_pos.mpr de)] with X hx large pay
  intro θ
  obtain ⟨k,hk,wx,xw⟩ := Counting.cover hx
  rw [end_step] at xw
  let w := clusterEnd k
  let z := w-w^α
  let t := min θ (7/9)
  have ta : t ≤ α := (min_le_right _ _).trans (le_add_of_nonneg_right dp.le)
  have tu : t ≤ 1 := ta.trans (by linarith only [au])
  have e : profileExponent θ = t-4/9 := by
    unfold profileExponent t
    rcases le_total θ (7/9) with h|h
    · rw [min_eq_left h,min_eq_left (by linarith : θ-4/9 ≤ (1:ℝ)/3)]
    rw [min_eq_right h,min_eq_right (by linarith : (1:ℝ)/3 ≤ θ-4/9)]
    norm_num
  have wp : 1 < w := by unfold w; linarith only [xw,large]
  have xp : 1 < X := by linarith
  have low : X/16 ≤ z := by
    have h : w/2 ≤ clusterStart k := half_le_start ((le_max_right _ _).trans hk)
    have cmp : clusterStart k ≤ z :=
      sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le wp.le au) _
    apply le_trans _ (h.trans cmp)
    unfold w
    linarith only [xw]
  have len : w-z ≤ X^α := by
    unfold z
    rw [sub_sub_cancel]
    exact Real.rpow_le_rpow (end_pos k).le wx ap
  have step := partition_cluster (by linarith : 16 ≤ X) low wx len ta tu
    (show t ≤ θ from min_le_left _ _)
  have l := (hK k ((le_max_left _ _).trans hk)).trans step
  have log := Real.log_pos wp
  have h : c*w^((1:ℝ)/3) ≤ (17*X^(α-t)*profile θ X)*Real.log X :=
    ((div_le_iff₀ log).mp l).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (end_pos k) wx) (by positivity))
  have wp' : X/16 ≤ w := by unfold w; linarith only [xw,large]
  have cmp := rescale xp.le wp' wx (by norm_num : (1:ℝ)/3 ≤ 1)
  have pos := zero_lt_one.trans xp
  apply le_of_mul_le_mul_left _ (show 0 < c*X^(ε-δ)*X^(α-t) by positivity)
  calc
    _ = c*X^((1:ℝ)/3) := by
      rw [e,mul_assoc c,mul_assoc c,← Real.rpow_add pos,← Real.rpow_add pos]
      congr 2
      unfold α
      ring
    _ ≤ 16*(c*w^((1:ℝ)/3)) := by linarith only [mul_le_mul_of_nonneg_left cmp cp.le]
    _ ≤ 16*((17*X^(α-t)*profile θ X)*Real.log X) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right pay (show 0 ≤ X^(α-t)*profile θ X by positivity)]

end Profile
end Erdos470
