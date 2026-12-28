/-
Erdős 470(ii). Uniform estimates and the limiting power.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Profile.Upper
public import Erdos470Profile.Maximum

@[expose] public section

namespace Erdos470
open Filter

/-- Uniform in θ, including the transition at 7/9. -/
theorem profile_upper :
    ∀ᶠ X : ℝ in atTop, ∀ θ : ℝ, (5:ℝ)/9 ≤ θ →
      (profile θ X:ℝ) ≤ 10^15*X^(profileExponent θ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 P_profile_upper
  filter_upwards [eventually_ge_atTop (16*N),eventually_ge_atTop 16] with X hn hx
  intro θ t
  have one : 1 ≤ X := by linarith
  have xp := zero_lt_one.trans_le one
  obtain ⟨x,⟨l,u⟩,eq⟩ := Profile.attained θ xp.le
  have big : 1 ≤ x := by linarith
  have p := zero_lt_one.trans_le big
  rw [← eq,Profile.cast_count (Real.rpow_nonneg p.le _)]
  rcases le_total θ (7/9) with s|s
  · have c := hN x (by linarith only [hn,l]) (x^θ) (Real.rpow_nonneg p.le _)
      (Real.rpow_le_rpow_of_exponent_le big s)
    have h : (1:ℝ)/9 ≤ θ-4/9 := by linarith
    have r := Real.rpow_le_rpow_of_exponent_le big h
    have g := Real.rpow_le_rpow p.le u (show 0 ≤ θ-4/9 by linarith)
    rw [← Real.rpow_sub p θ ((4:ℝ)/9)] at c
    rw [profileExponent,min_eq_left (by linarith : θ-4/9 ≤ (1:ℝ)/3)]
    linarith only [c,r,g,Real.rpow_pos_of_pos xp (θ-4/9)]
  rw [profileExponent,min_eq_right (by linarith : (1:ℝ)/3 ≤ θ-4/9)]
  have g : (P x:ℝ) ≤ P X := by exact_mod_cast P_mono u
  linarith only [g,P_cuberoot_upper one,Real.rpow_pos_of_pos xp ((1:ℝ)/3),
    Nat.cast_nonneg (α:=ℝ) (P (x-x^θ))]

theorem profile_of_estimates (est : Local470.Mellin.Estimates) (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : ℝ, (5:ℝ)/9 ≤ θ →
      X^(profileExponent θ-ε) ≤ (profile θ X:ℝ) ∧
        (profile θ X:ℝ) ≤ X^(profileExponent θ+ε) := by
  filter_upwards [Profile.lower est ep,profile_upper,eventually_gt_atTop 0,
    (tendsto_rpow_atTop ep).eventually (eventually_ge_atTop (10^15))] with X lo hi hx big
  intro θ t
  refine ⟨lo θ,(hi θ t).trans ?_⟩
  rw [Real.rpow_add hx,mul_comm]
  exact mul_le_mul_of_nonneg_left big (by positivity)

theorem profile_limit_of_estimates (est : Local470.Mellin.Estimates)
    (θ : ℝ) (t : (5:ℝ)/9 ≤ θ) :
    Tendsto (fun X : ℝ => Real.log (profile θ X) / Real.log X)
      atTop (nhds (profileExponent θ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [profile_of_estimates est (ε/2) (half_pos ep),
    eventually_gt_atTop 1] with X b hx
  obtain ⟨lo,hi⟩ := b θ t
  have p := zero_lt_one.trans hx
  have r := Real.rpow_pos_of_pos p (profileExponent θ-ε/2)
  have l := Real.log_le_log r lo
  have u := Real.log_le_log (r.trans_le lo) hi
  rw [Real.log_rpow p] at l u
  have lp := Real.log_pos hx
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ lp]
    linarith only [l,mul_pos ep lp]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ lp]
    linarith only [u,mul_pos ep lp]

end Erdos470

#print axioms Erdos470.profile_of_estimates
#print axioms Erdos470.profile_limit_of_estimates
