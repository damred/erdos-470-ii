/-
Erdős 470(ii). The concentration profile of the two-prime family.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Profile.Bounds
public import Erdos470Concentration

@[expose] public section

namespace Erdos470
open Filter

/-- For every positive error in the exponent, a single threshold in X
works for every θ ≥ 5/9. The exponent is min(θ - 4/9, 1/3). -/
theorem concentration_profile (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ θ : ℝ, (5:ℝ)/9 ≤ θ →
      X^(profileExponent θ-ε) ≤ (profile θ X:ℝ) ∧
        (profile θ X:ℝ) ≤ X^(profileExponent θ+ε) :=
  profile_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re) ε ep

/-- At each fixed power θ ≥ 5/9 the logarithmic growth exponent of
the maximum over [X/16, X] has a limit. -/
theorem concentration_profile_limit (θ : ℝ) (t : (5:ℝ)/9 ≤ θ) :
    Tendsto (fun X : ℝ => Real.log (profile θ X) / Real.log X)
      atTop (nhds (min (θ-4/9) (1/3))) :=
  profile_limit_of_estimates (Local470.Analytic.estimates LFunction_ne_zero_of_half_lt_re) θ t

end Erdos470

#print axioms Erdos470.P_profile_upper
#print axioms Erdos470.concentration_profile
#print axioms Erdos470.concentration_profile_limit
