/-
Erdős 470(ii). Finiteness of the set of all prime pairs for a fixed exponent.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Scales
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Erdos470
open Finset OMA.PrimitiveWeirdDivisors

/-- All pairs at exponent k, with the smaller prime first. -/
def primePairs (k : ℕ) : Set (ℕ × ℕ) := {x | Counting.ValidPair k x}

/-- Count every admissible pair once. See `primePairs_finite` below. -/
noncomputable def W (k : ℕ) : ℕ := (primePairs k).ncard

namespace Counting

/-- Scaling a subset of proper divisors by q rules out pseudoperfection
of the cofactor. Primitivity then rules out abundance as well. -/
lemma cofactor_deficient {d q : ℕ} (hd : 0 < d) (hq : 1 < q)
    (w : PrimitiveWeird (d*q)) : (∑ i ∈ d.divisors, i) < 2*d := by
  have np : ¬ d.Pseudoperfect := by
    rintro ⟨_,s,hs,eq⟩
    have pos : 0 < q := by omega
    apply w.1.2
    refine ⟨Nat.mul_pos hd pos,s.image (fun i => i*q),?_,?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (hs hi)
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right div q,Nat.mul_lt_mul_of_pos_right lt pos⟩
    · have inj : Function.Injective (fun i : ℕ => i*q) := by
        intro i j e
        exact Nat.mul_right_cancel pos e
      rw [sum_image inj.injOn,← sum_mul,eq]
  have nw : ¬ d.Weird := w.2 d (Nat.mem_properDivisors.mpr
    ⟨Nat.dvd_mul_right d q,lt_mul_of_one_lt_right hd hq⟩)
  have lt : (∑ i ∈ d.properDivisors, i) < d := by
    rcases lt_trichotomy (∑ i ∈ d.properDivisors, i) d with h|h|h
    · exact h
    · exact (np ⟨hd,d.properDivisors,Finset.Subset.refl _,h⟩).elim
    · exact (nw ⟨h,np⟩).elim
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- Abundance bounds p first. The positive integer deficit of 2^k p then
bounds q, since (2d - σ(d)) q < σ(d) for d = 2^k p. -/
lemma pair_bounds {k p q : ℕ} (h : ValidPair k (p,q)) :
    p ≤ 2*2^(k+1) ∧ q < 2*(2^k*(2*2^(k+1))) := by
  change p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ PrimitiveWeird (2^k*p*q) at h
  obtain ⟨hp,hq,gt,lt,w⟩ := h
  have cp := cop_two_pow hp gt k
  have cq : (2^k*p).Coprime q :=
    Nat.Coprime.mul_left (cop_two_pow hq (gt.trans lt) k)
      ((Nat.coprime_primes hp hq).2 lt.ne)
  have ab := Nat.abundant_iff_sum_divisors.mp w.1.1
  rw [sig_mul cq,sig_prime hq] at ab
  have bp : p ≤ 2*2^(k+1) := by
    by_contra! big
    rw [sig_mul cp,sig_prime hp] at ab
    have b := aux _ (2^(k+1)) (2^(k+1)) p q (sig_two_pow k) le_rfl big (big.trans lt)
    rw [pow_succ 2 k] at b
    linarith only [ab,b]
  have hd : 0 < 2^k*p := Nat.mul_pos (by positivity) hp.pos
  have gap := cofactor_deficient hd hq.one_lt w
  have mul := Nat.mul_le_mul_right q (show (∑ i ∈ (2^k*p).divisors, i) + 1 ≤ 2*(2^k*p) from gap)
  rw [add_mul,one_mul] at mul
  rw [← mul_assoc 2 (2^k*p) q,mul_add _ q 1,mul_one] at ab
  have bq : q < 2*(2^k*p) := by omega
  exact ⟨bp,bq.trans_le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ bp))⟩

end Counting

theorem primePairs_finite (k : ℕ) : (primePairs k).Finite := by
  let B := range (2*2^(k+1)+1) ×ˢ range (2*(2^k*(2*2^(k+1))))
  apply (Finset.finite_toSet B).subset
  rintro ⟨p,q⟩ h
  obtain ⟨a,b⟩ := Counting.pair_bounds (k:=k) (p:=p) (q:=q) h
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),mem_range.mpr b⟩

/-- The witness-set formulation implies the bound for the full count. -/
lemma Counting.ManyPairs.le_count {k : ℕ} (h : Counting.ManyPairs k) :
    2^k ≤ 2^108 * k * W k := by
  obtain ⟨T,sz,ok⟩ := h
  have sub : (T : Set (ℕ × ℕ)) ⊆ primePairs k := fun x hx => ok x hx
  have le := Set.ncard_le_ncard sub (primePairs_finite k)
  rw [Set.ncard_coe_finset] at le
  exact sz.trans (Nat.mul_le_mul_left _ le)

/-- The same count in the normalization c · 2^k / k, with c = 2⁻¹⁰⁸. -/
lemma Counting.ManyPairs.le_count_real {k : ℕ} (h : Counting.ManyPairs k) (hk : 0 < k) :
    (1/2^108:ℝ) * 2^k / k ≤ (W k:ℝ) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have bd : (2:ℝ)^k ≤ 2^108 * (k:ℝ) * W k := by exact_mod_cast h.le_count
  rw [div_le_iff₀ kp,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  exact bd.trans_eq (by ring)

end Erdos470

#print axioms Erdos470.primePairs_finite
