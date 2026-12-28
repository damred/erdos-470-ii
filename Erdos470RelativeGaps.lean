/-
Melfi's second conjecture from the short-interval count.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Growth
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace Erdos470
open Filter Topology

/-- Zero-based increasing enumeration of *all* primitive weird numbers. -/
noncomputable def primitiveWeirdNth := Nat.nth PrimitiveWeird

/-- The gap to the next primitive weird number, relative to the smaller one. -/
noncomputable def relativeGap (i : ℕ) : ℝ :=
  ((primitiveWeirdNth (i+1) : ℝ) - primitiveWeirdNth i) / primitiveWeirdNth i

namespace Counting

/-- Two distinct members of the family lie in each sufficiently late cluster. -/
lemma two_in_cluster (clusters : FrequentClusters) :
    ∀ᶠ k : ℕ in atTop, ∃ a b : ℕ, PrimitiveWeird a ∧ PrimitiveWeird b ∧
      clusterStart k < a ∧ a < b ∧ (b:ℝ) ≤ clusterEnd k := by
  filter_upwards [clusters,eventually_ge_atTop 218] with k many hk
  have large : 2^108*k < (2:ℕ)^k := by
    calc
      _ < 2^108*(2*2^(k-109)) :=
        Nat.mul_lt_mul_of_pos_left (by have := Nat.lt_two_pow_self (n:=k-109); omega)
          (by positivity)
      _ = _ := by rw [← mul_assoc,← pow_succ,← pow_add,show 108+1+(k-109)=k by omega]
  have two : 1 < (familyUpTo (clusterEnd k) \ familyUpTo (clusterStart k)).ncard := by
    rw [Set.ncard_sdiff' (familyUpTo_mono (start_le k)) (familyUpTo_finite _)]
    by_contra! h
    exact large.not_ge (many.trans (by simpa only [P,mul_one] using Nat.mul_le_mul_left (2^108*k) h))
  obtain ⟨a,ha,b,hb,ab⟩ := (Set.one_lt_ncard_iff_nontrivial_and_finite.mp two).1.exists_lt
  exact ⟨a,b,ha.1.2.1,hb.1.2.1,lt_of_not_ge (fun h => ha.2 ⟨h,ha.1.2⟩),ab,hb.1.1⟩

/-- The next term of the full sequence is at most the second point in the cluster. -/
lemma small_gaps (inf : Set.Infinite {n | PrimitiveWeird n}) (clusters : FrequentClusters)
    {ε : ℝ} (pos : 0 < ε) : ∃ᶠ i in atTop, relativeGap i ≤ ε := by
  have mono : StrictMono primitiveWeirdNth := Nat.nth_strictMono inf
  have narrow := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp ends_tendsto
  rw [frequently_atTop]
  intro N
  obtain ⟨k,⟨a,b,pa,pb,lo,ab,hi⟩,far,hk,thin⟩ := ((two_in_cluster clusters).and
    ((starts_tendsto.eventually (eventually_ge_atTop (primitiveWeirdNth N:ℝ))).and
      ((eventually_ge_atTop 1).and (narrow.eventually (gt_mem_nhds (half_pos pos)))))).exists
  obtain ⟨i,rfl⟩ : a ∈ Set.range primitiveWeirdNth := Nat.subset_range_nth pa
  obtain ⟨j,rfl⟩ : b ∈ Set.range primitiveWeirdNth := Nat.subset_range_nth pb
  have ij : i < j := mono.lt_iff_lt.mp ab
  have ni : N < i := mono.lt_iff_lt.mp (by exact_mod_cast far.trans_lt lo)
  refine ⟨i,ni.le,?_⟩
  have x := end_pos k
  have half := (half_le_start hk).trans lo.le
  have next : (primitiveWeirdNth (i+1):ℝ) ≤ clusterEnd k :=
    (Nat.cast_le.mpr (mono.monotone ij)).trans hi
  have width : (clusterEnd k)^((4:ℝ)/5) / clusterEnd k < ε/2 := by
    rw [← Real.rpow_sub_one x.ne',show (4:ℝ)/5-1 = -(1/5) by norm_num]
    exact thin
  rw [relativeGap,div_le_iff₀ ((half_pos x).trans_le half)]
  unfold clusterStart at lo
  linarith only [next,lo,(div_lt_iff₀ x).mp width,mul_le_mul_of_nonneg_left half pos.le]

theorem melfi_2_of_clusters (inf : Set.Infinite {n | PrimitiveWeird n})
    (clusters : FrequentClusters) : liminf relativeGap atTop = 0 := by
  have mono : StrictMono primitiveWeirdNth := Nat.nth_strictMono inf
  have nn : ∀ᶠ i in atTop, 0 ≤ relativeGap i := by
    exact Eventually.of_forall fun i => div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (mono.monotone (Nat.le_succ i)))) (Nat.cast_nonneg _)
  apply le_antisymm
  · by_contra! h
    exact (half_lt_self h).not_ge (liminf_le_of_frequently_le
      (small_gaps inf clusters (half_pos h)) ⟨0,nn⟩)
  exact le_liminf_of_le (IsCoboundedUnder.of_frequently_le
    (small_gaps inf clusters zero_lt_one)) nn

end Counting
end Erdos470

#print axioms Erdos470.Counting.melfi_2_of_clusters
