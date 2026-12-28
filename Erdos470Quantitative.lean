/-
Erdős 470(ii). Derive the pair count from the two prime-sum estimates.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Card
public import Erdos470Bounds

@[expose] public section

namespace Erdos470.Counting
open Local470 Filter

/-- Obtain a bound simultaneous in the exponent throughout the linear block. -/
theorem uniform_of_estimates (est : Mellin.Estimates) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 3*2^64*n ≤ j → j ≤ 6*2^64*n → AtScale j n := by
  apply uniform_of_variance
  apply Mode.local_mean_square
  exact ((Mellin.estimates_apply est).and Mellin.eventual).mono
    (fun _ z => Mellin.quadratic z.2 z.1)

theorem many_of_estimates (est : Mellin.Estimates) :
    ∀ᶠ j in atTop, ManyPairs j :=
  many_of_uniform_variance (uniform_of_estimates est)

end Erdos470.Counting

#print axioms Erdos470.Counting.many_of_estimates
