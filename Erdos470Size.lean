/-
Erdős 470(ii). Count distinct integers, across all exponents, in a short interval.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Clusters

@[expose] public section

namespace Erdos470
open Filter

/-- All primitive weird integers up to x of the form 2^k p q with k positive
and p < q distinct odd primes. The elements are integers, not representations. -/
def familyUpTo (x : ℝ) : Set ℕ :=
  {m | (m:ℝ) ≤ x ∧ PrimitiveWeird m ∧
    ∃ k p q : ℕ, 0 < k ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k*p*q}

/-- Size counting function for this family. -/
noncomputable def P (x : ℝ) : ℕ := (familyUpTo x).ncard

theorem familyUpTo_finite (x : ℝ) : (familyUpTo x).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt x
  apply (Finset.finite_toSet (Finset.range N)).subset
  intro m hm
  have b : (m:ℝ) < N := lt_of_le_of_lt hm.1 hN
  exact Finset.mem_range.mpr (by exact_mod_cast b)

theorem familyUpTo_mono : Monotone familyUpTo := by
  intro x y le m h
  exact ⟨h.1.trans le,h.2⟩

theorem P_mono : Monotone P := by
  intro x y le
  exact Set.ncard_le_ncard (familyUpTo_mono le) (familyUpTo_finite y)

namespace Counting

/-- An ordered pair of primes is recoverable from the product at fixed k. -/
lemma unique_pair {k p q r s : ℕ}
    (a : ValidPair k (p,q)) (b : ValidPair k (r,s)) (e : 2^k*p*q = 2^k*r*s) :
    (p,q) = (r,s) := by
  change p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ PrimitiveWeird (2^k*p*q) at a
  change r.Prime ∧ s.Prime ∧ 2 < r ∧ r < s ∧ PrimitiveWeird (2^k*r*s) at b
  obtain ⟨pp,pq,_,lt,_⟩ := a
  obtain ⟨pr,ps,_,lt',_⟩ := b
  rw [mul_assoc,mul_assoc (2^k) r s] at e
  have eq := Nat.mul_left_cancel (by positivity : 0 < (2:ℕ)^k) e
  have dp : p ∣ r*s := by rw [← eq]; exact Nat.dvd_mul_right p q
  have dr : r ∣ p*q := by rw [eq]; exact Nat.dvd_mul_right r s
  rw [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp pr,Nat.prime_dvd_prime_iff_eq pp ps] at dp
  rw [pr.dvd_mul,Nat.prime_dvd_prime_iff_eq pr pp,Nat.prime_dvd_prime_iff_eq pr pq] at dr
  have id : p = r := by omega
  subst r
  exact Prod.ext rfl (Nat.mul_left_cancel pp.pos eq)

/-- Use the set difference to take a count over the complete family, including
the other exponents, without assuming that witness sets exhaust the family. -/
theorem le_cluster_count {k : ℕ} (hk : 0 < k) {T : Finset (ℕ × ℕ)}
    (ok : ∀ x ∈ T, ValidPair k x ∧ Located k x) :
    T.card ≤ P (clusterEnd k) - P (clusterStart k) := by
  have le : clusterStart k ≤ clusterEnd k := by
    unfold clusterStart clusterEnd
    exact sub_le_self _ (by positivity)
  have fin := familyUpTo_finite (clusterEnd k)
  unfold P
  rw [← Set.ncard_sdiff' (familyUpTo_mono le) fin,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x : ℕ × ℕ => 2^k*x.1*x.2) ?_ ?_ fin.sdiff
  · rintro ⟨p,q⟩ h
    obtain ⟨v,b⟩ := ok _ h
    change p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ PrimitiveWeird (2^k*p*q) at v
    obtain ⟨pp,pq,gt,lt,w⟩ := v
    obtain ⟨l,r⟩ := located_product lt b
    exact ⟨⟨r.le,w,k,p,q,hk,pp,pq,gt,lt,rfl⟩,fun hn => l.not_ge hn.1⟩
  rintro ⟨p,q⟩ h ⟨r,s⟩ h' e
  exact unique_pair (ok _ h).1 (ok _ h').1 e

/-- Lower bound with the denominator cleared and both interval endpoints explicit. -/
theorem clusters_of_uniform
    (uniform : ∀ᶠ n in atTop, ∀ k : ℕ, 3*2^64*n ≤ k → k ≤ 6*2^64*n → Local470.AtScale k n) :
    ∀ᶠ k : ℕ in atTop,
      2^k ≤ 2^108 * k * (P (clusterEnd k) - P (clusterStart k)) := by
  filter_upwards [many_located uniform,eventually_ge_atTop 1] with k a hk
  obtain ⟨T,sz,ok⟩ := a
  exact sz.trans (Nat.mul_le_mul_left _ (le_cluster_count hk ok))

end Counting
end Erdos470

#print axioms Erdos470.Counting.clusters_of_uniform
