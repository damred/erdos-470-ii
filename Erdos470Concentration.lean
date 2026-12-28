/-
Erdős 470(ii). The sharp concentration exponent of the two-prime family.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Critical
public import Erdos470Order

@[expose] public section

namespace Erdos470
open Filter

/-- All sufficiently large dyadic endpoints X_k = 2^(3k+4) work
for each fixed positive ε. The constant may depend on ε. -/
theorem P_supercritical_lower (ε : ℝ) (ep : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c*(clusterEnd k)^((1:ℝ)/3)/Real.log (clusterEnd k) ≤
        (P (clusterEnd k):ℝ) - P (clusterEnd k - (clusterEnd k)^((7:ℝ)/9+ε)) :=
  P_concentration_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re) ε ep

/-- An interval of length x^θ ending at x can capture a positive fraction
of the global order for arbitrarily large x exactly when θ > 7/9. -/
theorem P_concentration_iff (θ : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
      c*x^((1:ℝ)/3)/Real.log x ≤ (P x:ℝ) - P (x - x^θ)) ↔ (7:ℝ)/9 < θ :=
  P_threshold_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re) θ

end Erdos470

#print axioms Erdos470.P_critical_upper
#print axioms Erdos470.P_supercritical_lower
#print axioms Erdos470.P_concentration_iff
