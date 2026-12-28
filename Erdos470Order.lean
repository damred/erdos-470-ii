/-
Erdős 470(ii). The order of growth of the two-prime family.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper
public import Erdos470ShortIntervals

@[expose] public section

namespace Erdos470
open Filter

/-- The order of P for all sufficiently large real x, with the original
explicit lower constant. See P_no_limit for the oscillation result. -/
theorem P_two_sided :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2^111) * x^((1:ℝ)/3) / Real.log x ≤ (P x:ℝ) ∧
      (P x:ℝ) ≤ C*x^((1:ℝ)/3)/Real.log x := by
  obtain ⟨C,hC,upper⟩ := P_upper_bound
  exact ⟨C,hC,P_lower_bound.and upper⟩

end Erdos470

#print axioms Erdos470.P_two_sided
