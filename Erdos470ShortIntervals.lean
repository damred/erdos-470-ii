/-
Erdős 470(ii). Unconditional short intervals and growth by size.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Growth
public import Erdos470Pairs

@[expose] public section

namespace Erdos470
open Filter Topology

/-- Count distinct integers in the short interval with no analytic premises. -/
theorem short_interval_count_nat :
    ∀ᶠ k : ℕ in atTop,
      2^k ≤ 2^108 * k * (P (clusterEnd k) - P (clusterStart k)) :=
  Counting.clusters_of_uniform uniform_variance

/-- At X = 2^(3k+4) at least c X^(1/3) / log X integers lie in (X-X^(4/5), X]. -/
theorem short_interval_count :
    ∀ᶠ k : ℕ in atTop,
      (Real.log 2 / 2^111) * (clusterEnd k)^((1:ℝ)/3) / Real.log (clusterEnd k) ≤
        (P (clusterEnd k):ℝ) - P (clusterStart k) :=
  Counting.local_of_clusters short_interval_count_nat

/-- The lower bound holds for every sufficiently large real cutoff. -/
theorem P_lower_bound :
    ∀ᶠ x : ℝ in atTop, (Real.log 2 / 2^111) * x^((1:ℝ)/3) / Real.log x ≤ (P x:ℝ) :=
  Counting.lower_of_clusters short_interval_count_nat

/-- No finite constant is the limit of P(x) log(x) / x^(1/3). -/
theorem P_no_limit (L : ℝ) :
    ¬ Tendsto (fun x : ℝ => (P x:ℝ) * Real.log x / x^((1:ℝ)/3)) atTop (𝓝 L) :=
  Counting.oscillation_of_clusters short_interval_count_nat L

end Erdos470

#print axioms Erdos470.short_interval_count_nat
#print axioms Erdos470.short_interval_count
#print axioms Erdos470.P_lower_bound
#print axioms Erdos470.P_no_limit
