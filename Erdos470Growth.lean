/-
Erdős 470(ii). Growth and oscillation of the count by size.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Size
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

namespace Erdos470
open Filter Topology

/-- The normalization relevant to a possible constant asymptotic. -/
noncomputable def normalizedCount (x : ℝ) : ℝ :=
  (P x : ℝ) * Real.log x / x ^ ((1:ℝ)/3)

namespace Counting

/-- The only number-theoretic input to the growth and oscillation arguments. -/
def FrequentClusters : Prop :=
  ∀ᶠ k : ℕ in atTop,
    2^k ≤ 2^108 * k * (P (clusterEnd k) - P (clusterStart k))

lemma end_pos (k : ℕ) : 0 < clusterEnd k := by unfold clusterEnd; positivity

lemma start_le (k : ℕ) : clusterStart k ≤ clusterEnd k :=
  sub_le_self _ (Real.rpow_nonneg (end_pos k).le _)

lemma half_le_start {k : ℕ} (hk : 1 ≤ k) : clusterEnd k / 2 ≤ clusterStart k := by
  have b : (clusterEnd k)^((4:ℝ)/5) ≤ (2:ℝ)^(3*k+3) := by
    unfold clusterEnd
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast (2:ℝ) (3*k+3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<5)]
    exact_mod_cast (show (3*k+4)*4 ≤ (3*k+3)*5 by omega)
  have e : clusterEnd k = 2^(3*k+3)*2 := pow_succ (2:ℝ) (3*k+3)
  unfold clusterStart
  linarith only [e,b]

lemma log_end {k : ℕ} : (k:ℝ)*Real.log 2 ≤ Real.log (clusterEnd k) - Real.log 2 := by
  unfold clusterEnd
  rw [Real.log_pow]
  push_cast
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  linarith only [lp,mul_nonneg (Nat.cast_nonneg k) lp.le]

lemma end_step (k : ℕ) : clusterEnd (k+1) = 8*clusterEnd k := by
  unfold clusterEnd
  rw [show 3*(k+1)+4 = 3+(3*k+4) by omega,pow_add]
  norm_num

lemma root_bound {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (le : x ≤ clusterEnd (k+1)) :
    x^((1:ℝ)/3) ≤ 8*2^k := by
  refine (Real.rpow_le_rpow hx le (by norm_num : (0:ℝ) ≤ 1/3)).trans ?_
  have e : (8:ℝ)*2^k = 2^(3+k) := by rw [pow_add]; norm_num
  unfold clusterEnd
  rw [e,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast (2:ℝ) (3+k)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<3),mul_one]
  exact_mod_cast (show 3*(k+1)+4 ≤ (3+k)*3 by omega)

/-- Absolute size of a jump after normalization. -/
noncomputable def jump : ℝ := Real.log 2 / 2^111

lemma jump_pos : 0 < jump :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- Apply the same cardinality bound to a whole multiplicative interval. -/
lemma jump_estimate {k : ℕ} {x : ℝ} (hx : 0 ≤ x) (le : x ≤ clusterEnd (k+1))
    (many : 2^k ≤ 2^108 * k * (P (clusterEnd k) - P (clusterStart k))) :
    jump * x^((1:ℝ)/3) ≤
      ((P (clusterEnd k):ℝ) - P (clusterStart k)) *
        (Real.log (clusterEnd k) - Real.log 2) := by
  have b := P_mono (start_le k)
  have c : (2:ℝ)^k ≤ 2^108 * (k:ℝ) * ((P (clusterEnd k):ℝ) - P (clusterStart k)) := by
    rw [← Nat.cast_sub b]
    exact_mod_cast many
  have d : 0 ≤ (P (clusterEnd k):ℝ) - P (clusterStart k) :=
    sub_nonneg.mpr (by exact_mod_cast b)
  calc
    _ ≤ jump * (8*2^k) := mul_le_mul_of_nonneg_left (root_bound hx le) jump_pos.le
    _ = (Real.log 2 / 2^108) * 2^k := by unfold jump; ring
    _ ≤ (Real.log 2 / 2^108) * (2^108 * (k:ℝ) *
          ((P (clusterEnd k):ℝ) - P (clusterStart k))) :=
      mul_le_mul_of_nonneg_left c (div_nonneg (Real.log_pos (by norm_num)).le (by positivity))
    _ = ((P (clusterEnd k):ℝ) - P (clusterStart k)) * ((k:ℝ)*Real.log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left log_end d

lemma ends_tendsto : Tendsto clusterEnd atTop atTop := by
  have a : Tendsto (fun k : ℕ => 3*k+4) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    omega
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp a

lemma starts_tendsto : Tendsto clusterStart atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [ends_tendsto.eventually (eventually_ge_atTop (2*b)),
    eventually_ge_atTop 1] with k h hk
  exact le_trans (by linarith only [h] : b ≤ clusterEnd k / 2) (half_le_start hk)

lemma cover {x : ℝ} {K : ℕ} (h : clusterEnd K ≤ x) :
    ∃ k : ℕ, K ≤ k ∧ clusterEnd k ≤ x ∧ x < clusterEnd (k+1) := by
  have start : (16:ℝ) ≤ x := by
    have a : clusterEnd 0 ≤ clusterEnd K :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 3*0+4 ≤ 3*K+4 by omega)
    have b := a.trans h
    norm_num [clusterEnd] at b
    exact b
  obtain ⟨k,l,r⟩ := exists_nat_pow_near (by linarith : 1 ≤ x/16) (by norm_num : (1:ℝ)<8)
  have e (i : ℕ) : clusterEnd i = 8^i * 16 := by
    unfold clusterEnd
    rw [pow_add,pow_mul]
    norm_num
  have left : clusterEnd k ≤ x := by rw [e]; exact (le_div_iff₀ (by norm_num)).1 l
  have right : x < clusterEnd (k+1) := by rw [e]; exact (div_lt_iff₀ (by norm_num)).1 r
  refine ⟨k,?_,left,right⟩
  by_contra! a
  have b : clusterEnd (k+1) ≤ clusterEnd K :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 3*(k+1)+4 ≤ 3*K+4 by omega)
  exact right.not_ge (b.trans h)

lemma log_gap_nonneg (k : ℕ) : 0 ≤ Real.log (clusterEnd k) - Real.log 2 :=
  le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le) log_end

theorem lower_of_clusters (a : FrequentClusters) :
    ∀ᶠ x : ℝ in atTop, jump * x^((1:ℝ)/3) / Real.log x ≤ (P x:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 a
  filter_upwards [eventually_ge_atTop (clusterEnd K),eventually_gt_atTop (1:ℝ)] with x le hx
  obtain ⟨k,hk,l,r⟩ := cover le
  apply (div_le_iff₀ (Real.log_pos hx)).2
  apply (jump_estimate (by linarith : 0 ≤ x) r.le (hK k hk)).trans
  refine mul_le_mul ?_ ?_ (log_gap_nonneg k) (Nat.cast_nonneg _)
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast P_mono l)
  exact (sub_le_self _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le).trans
    (Real.log_le_log (end_pos k) l)

theorem local_of_clusters (a : FrequentClusters) :
    ∀ᶠ k : ℕ in atTop,
      jump * (clusterEnd k)^((1:ℝ)/3) / Real.log (clusterEnd k) ≤
        (P (clusterEnd k):ℝ) - P (clusterStart k) := by
  filter_upwards [a] with k many
  have step : clusterEnd k ≤ clusterEnd (k+1) := by
    rw [end_step]
    linarith only [end_pos k]
  have lp : 0 < Real.log (clusterEnd k) := by
    linarith only [log_gap_nonneg k,Real.log_pos (by norm_num : (1:ℝ)<2)]
  apply (div_le_iff₀ lp).2
  apply (jump_estimate (end_pos k).le step many).trans
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_pos (by norm_num)).le)
    (sub_nonneg.mpr (by exact_mod_cast P_mono (start_le k)))

/-- Since the relative width is X^(-1/5), the two cube roots are asymptotic. -/
lemma root_ratio_tendsto :
    Tendsto (fun k => (clusterStart k / clusterEnd k)^((1:ℝ)/3)) atTop (𝓝 1) := by
  have ratio : Tendsto (fun k => clusterStart k / clusterEnd k) atTop (𝓝 1) := by
    have eq : (fun k => clusterStart k / clusterEnd k) =
        (fun k => 1 - (clusterEnd k)^(-((1:ℝ)/5))) := by
      funext k
      unfold clusterStart
      rw [sub_div,div_self (end_pos k).ne',← Real.rpow_sub_one (end_pos k).ne',
        show (4:ℝ)/5 - 1 = -(1/5) by norm_num]
    rw [eq]
    have small := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp ends_tendsto
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [Function.comp_def,sub_zero] using one.sub small
  simpa only [Real.one_rpow] using
    ratio.rpow_const (p := (1:ℝ)/3) (Or.inl one_ne_zero)

/-- Compare the two counts with a common cube-root denominator. Keeping
the root ratio explicit makes the logarithm the only monotonicity step. -/
lemma normalized_jump {k : ℕ} (hk : 1 ≤ k)
    (many : jump * (clusterEnd k)^((1:ℝ)/3) / Real.log (clusterEnd k) ≤
      (P (clusterEnd k):ℝ) - P (clusterStart k)) :
    jump ≤ normalizedCount (clusterEnd k) -
      normalizedCount (clusterStart k) * (clusterStart k / clusterEnd k)^((1:ℝ)/3) := by
  let X := clusterEnd k
  let Y := clusterStart k
  have xp : 0 < X := end_pos k
  have yp : 0 < Y := lt_of_lt_of_le (half_pos xp) (half_le_start hk)
  have xl : 0 < Real.log X := by
    unfold X
    linarith only [log_gap_nonneg k,Real.log_pos (by norm_num : (1:ℝ)<2)]
  have xr := Real.rpow_pos_of_pos xp ((1:ℝ)/3)
  have yr := Real.rpow_pos_of_pos yp ((1:ℝ)/3)
  have scale : normalizedCount Y * (Y / X)^((1:ℝ)/3) =
      (P Y:ℝ) * Real.log Y / X^((1:ℝ)/3) := by
    rw [normalizedCount,Real.div_rpow yp.le xp.le]
    field_simp
  have le : (P Y:ℝ) * Real.log Y / X^((1:ℝ)/3) ≤
      (P Y:ℝ) * Real.log X / X^((1:ℝ)/3) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log yp (start_le k)) (Nat.cast_nonneg _)) xr.le
  change jump ≤ normalizedCount X - normalizedCount Y * (Y / X)^((1:ℝ)/3)
  rw [scale]
  calc
    jump ≤ ((P X:ℝ) - P Y) * Real.log X / X^((1:ℝ)/3) :=
      (le_div_iff₀ xr).2 ((div_le_iff₀ xl).1 many)
    _ = normalizedCount X - (P Y:ℝ) * Real.log X / X^((1:ℝ)/3) := by
      rw [sub_mul,sub_div,normalizedCount]
    _ ≤ _ := sub_le_sub_left le _

theorem oscillation_of_clusters (a : FrequentClusters) (L : ℝ) :
    ¬ Tendsto normalizedCount atTop (𝓝 L) := by
  intro lim
  have upper := lim.comp ends_tendsto
  have lower := lim.comp starts_tendsto
  have vanish : Tendsto (fun k => normalizedCount (clusterEnd k) -
      normalizedCount (clusterStart k) * (clusterStart k / clusterEnd k)^((1:ℝ)/3))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_one,sub_self] using
      upper.sub (lower.mul root_ratio_tendsto)
  have contra : jump ≤ 0 := by
    apply ge_of_tendsto vanish
    filter_upwards [local_of_clusters a,eventually_ge_atTop 1] with k many hk
    exact normalized_jump hk many
  exact jump_pos.not_ge contra

end Counting
end Erdos470

#print axioms Erdos470.Counting.local_of_clusters
#print axioms Erdos470.Counting.lower_of_clusters
#print axioms Erdos470.Counting.oscillation_of_clusters
