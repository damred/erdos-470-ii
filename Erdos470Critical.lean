/-
Erdős 470(ii). The sharp power threshold for intervals containing
a positive multiple of x^(1/3)/log x.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Critical.Upper
public import Erdos470Critical.Clusters

@[expose] public section

namespace Erdos470
open Filter

/-- At or below the critical exponent, every fixed positive fraction
of the global order is eventually out of reach, uniformly in the exponent. -/
theorem P_subcritical (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ θ : ℝ, θ ≤ (7:ℝ)/9 →
      (P x:ℝ) - P (x - x^θ) < c*x^((1:ℝ)/3)/Real.log x := by
  obtain ⟨C,_,bound⟩ := P_critical_upper
  filter_upwards [bound,eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (C/c))] with x h hx l
  intro θ hθ
  have lp := Real.log_pos hx
  have p := zero_lt_one.trans hx
  have r := Real.rpow_pos_of_pos p ((1:ℝ)/3)
  have short := P_mono (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le hx.le hθ) x)
  apply lt_of_le_of_lt ((sub_le_sub_left (Nat.cast_le.mpr short) (P x:ℝ)).trans h)
  rw [div_lt_div_iff₀ (pow_pos lp 2) lp]
  have t := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp l) (mul_pos r lp)
  linarith only [t]

theorem P_threshold_of_estimates (est : Local470.Mellin.Estimates) (θ : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      c*x^((1:ℝ)/3)/Real.log x ≤ (P x:ℝ) - P (x - x^θ)) ↔ (7:ℝ)/9 < θ := by
  constructor
  · rintro ⟨c,hc,many⟩
    by_contra! h
    obtain ⟨X,hX⟩ := eventually_atTop.1 (P_subcritical c hc)
    obtain ⟨x,hx,b⟩ := many X
    exact (hX x hx θ h).not_ge b
  intro h
  obtain ⟨c,hc,b⟩ := P_concentration_of_estimates est (θ-7/9) (sub_pos.mpr h)
  rw [show (7:ℝ)/9+(θ-7/9) = θ by ring] at b
  refine ⟨c,hc,fun X => ?_⟩
  obtain ⟨k,le,hk⟩ := ((Counting.ends_tendsto.eventually (eventually_ge_atTop X)).and b).exists
  exact ⟨clusterEnd k,le,hk⟩

end Erdos470

#print axioms Erdos470.P_threshold_of_estimates
