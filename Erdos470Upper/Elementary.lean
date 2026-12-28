/-
Erdős 470(ii). Elementary upper bounds for the complete counts W and P.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.Residues
public import Erdos470Rough

@[expose] public section

namespace Erdos470.Upper
open Finset

/-- Count by a relation. Labels can overlap, and empty fibres cost nothing. -/
lemma by_labels {α β : Type} {S : Finset α} (T : Finset β)
    (R : α → β → Prop) (f : β → ℝ)
    (cover : ∀ a ∈ S, ∃ t ∈ T, R a t)
    (bound : ∀ t ∈ T, ∀ A : Finset α, (∀ a ∈ A, R a t) → (A.card:ℝ) ≤ f t) :
    (S.card:ℝ) ≤ ∑ t ∈ T, f t := by
  classical
  let A (t : β) := S.filter (fun x => R x t)
  have sub : S ⊆ T.biUnion A := by
    intro x hx
    obtain ⟨t,ht,ok⟩ := cover x hx
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hx,ok⟩⟩
  have b : S.card ≤ ∑ t ∈ T, (A t).card := (card_le_card sub).trans card_biUnion_le
  refine (Nat.cast_le.mpr b).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun t ht => bound t ht (A t) fun _ hx => (mem_filter.mp hx).2

lemma unique_label {α β : Type} {S : Finset α} (T : Finset β)
    (R : α → β → Prop)
    (cover : ∀ a ∈ S, ∃ t ∈ T, R a t)
    (unique : ∀ t ∈ T, ∀ a a', R a t → R a' t → a = a') :
    S.card ≤ T.card := by
  have h := by_labels T R (fun _ => 1) cover (by
    intro t ht A hA
    have le : A.card ≤ 1 := card_le_one.mpr (fun x hx y hy => unique t ht x y (hA x hx) (hA y hy))
    exact_mod_cast le)
  simpa using h

lemma harmonic (k : ℕ) :
    ∑ i ∈ Icc 1 ((2:ℕ)^k), 1/(i:ℝ) ≤ k+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let N := 2^k
    have pos : 0 < N := by unfold N; positivity
    have e : Icc 1 (2^(k+1)) = Icc 1 N ∪ Ioc N (2*N) := by
      rw [pow_succ',show 2^k = N from rfl]
      ext
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    have dis : Disjoint (Icc 1 N) (Ioc N (2*N)) := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      exact (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
    have h : ∑ i ∈ Ioc N (2*N), 1/(i:ℝ) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ Ioc N (2*N), 1/(N:ℝ) :=
          sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity)
            (Nat.cast_le.mpr (mem_Ioc.mp hi).1.le)
        _ = 1 := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N = N by omega]
          field_simp
    rw [e,sum_union dis,Nat.cast_succ]
    exact add_le_add ih h

lemma squares (N : ℕ) (h : 2 ≤ N) : ∑ i ∈ Icc 1 N, 1/(i:ℝ)^2 ≤ 2 := by
  have eq : Icc 1 N = insert 1 (Icc 2 N) := by
    ext
    simp only [mem_insert,mem_Icc]
    omega
  rw [eq,sum_insert (by simp)]
  have t := Local470.Rough.tail N h
  rw [Nat.cast_one,one_pow,div_one]
  linarith only [t,show (0:ℝ) ≤ 1/(N:ℝ) by positivity]

/-- A one-row pair has very few possible first quotients at a given gap. -/
def Short (M : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ r L b, Entry M x.1 x.2 r L b ∧ L*x.1 < x.2

def Many (M : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ r L b l J U, Long M x.1 x.2 r L b l J U

variable {M k : ℕ}

lemma short_count {S : Finset (ℕ × ℕ)} (bound : M ≤ 2^k)
    (ok : ∀ x ∈ S, Short M x) : (S.card:ℝ) ≤ 2*M*((k:ℝ)+1) := by
  let R (x : ℕ × ℕ) (r : ℕ) := ∃ L b, Entry M x.1 x.2 r L b ∧ L*x.1 < x.2
  calc
    _ ≤ ∑ r ∈ Icc 1 ((2:ℕ)^k), 2*(M:ℝ)*(1/(r:ℝ)) := by
      apply by_labels _ R
      · intro x hx
        obtain ⟨r,L,b,a,h⟩ := ok x hx
        exact ⟨r,mem_Icc.mpr ⟨a.pos,a.small.le.trans bound⟩,L,b,a,h⟩
      intro r hr A hA
      have c : A.card ≤ (range (2*M/r)).card := by
        apply unique_label _ (fun x L => ∃ b, Entry M x.1 x.2 r L b)
        · intro x hx
          obtain ⟨L,b,a,h⟩ := hA x hx
          exact ⟨L,mem_range.mpr (a.single h),b,a⟩
        rintro _ _ ⟨p,q⟩ ⟨p',q'⟩ ⟨b,a⟩ ⟨b',a'⟩
        have e : p = p' := a.gap.trans a'.gap.symm
        subst p'
        exact Prod.ext rfl (a.unique a')
      rw [card_range] at c
      rw [mul_one_div,show 2*(M:ℝ) = ((2*M:ℕ):ℝ) by push_cast; rfl]
      exact (Nat.cast_le.mpr c).trans Nat.cast_div_le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic k) (by positivity)

/-- Explicit two-sided band for the last coordinate. -/
def band (M D : ℕ) : Finset ℕ :=
  (Icc 1 D).image (fun t => M+t) ∪ (Icc 1 D).image (fun t => M-t)

lemma card_band (M D : ℕ) : (band M D).card ≤ 2*D := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  omega

lemma Long.mem_band {p q r L b l J U : ℕ} (a : Long M p q r L b l J U) :
    U ∈ band M (8*M/(J*l^2)) := by
  have ne := a.ne
  have pos := Nat.mul_pos a.jp (pow_pos a.lp 2)
  have size := a.size
  rw [mul_comm] at size
  have h := (Nat.le_div_iff_mul_le pos).mpr size
  rcases lt_or_gt_of_ne ne with t|t
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨M-U,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩))
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨U-M,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩))

lemma cell_count {S : Finset (ℕ × ℕ)} {l J : ℕ}
    (ok : ∀ x ∈ S, ∃ r L b U, Long M x.1 x.2 r L b l J U) :
    (S.card:ℝ) ≤ 16*M*(1/(J:ℝ))*(1/(l:ℝ)^2) := by
  have count : S.card ≤ (band M (8*M/(J*l^2))).card := by
    apply unique_label _ (fun x U => ∃ r L b, Long M x.1 x.2 r L b l J U)
    · intro x hx
      obtain ⟨r,L,b,U,a⟩ := ok x hx
      exact ⟨U,a.mem_band,r,L,b,a⟩
    rintro _ _ ⟨p,q⟩ ⟨p',q'⟩ ⟨r,L,b,a⟩ ⟨r',L',b',a'⟩
    exact a.unique a'
  calc
    _ ≤ ((2*(8*M/(J*l^2)) : ℕ):ℝ) := Nat.cast_le.mpr (count.trans (card_band _ _))
    _ ≤ 2*(((8*M : ℕ):ℝ)/((J*l^2:ℕ):ℝ)) := by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ = _ := by push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring

lemma many_count {S : Finset (ℕ × ℕ)} (pos : 0 < M) (bound : M ≤ 2^k)
    (ok : ∀ x ∈ S, Many M x) : (S.card:ℝ) ≤ 32*M*((k:ℝ)+1) := by
  let R (x : ℕ × ℕ) (J l : ℕ) := ∃ r L b U, Long M x.1 x.2 r L b l J U
  calc
    _ ≤ ∑ J ∈ Icc 1 ((2:ℕ)^k), 16*(M:ℝ)*(1/(J:ℝ))*2 := by
      apply by_labels _ (fun x J => ∃ l, R x J l)
      · intro x hx
        obtain ⟨r,L,b,l,J,U,a⟩ := ok x hx
        exact ⟨J,mem_Icc.mpr ⟨a.jp,(a.jr.trans a.small).le.trans bound⟩,l,r,L,b,U,a⟩
      intro J hJ A hA
      calc
        _ ≤ ∑ l ∈ Icc 1 (2*M), 16*(M:ℝ)*(1/(J:ℝ))*(1/(l:ℝ)^2) := by
          apply by_labels _ (fun x l => R x J l)
          · intro x hx
            obtain ⟨l,r,L,b,U,a⟩ := hA x hx
            exact ⟨l,mem_Icc.mpr ⟨a.lp,(Nat.le_mul_of_pos_right _ a.pos).trans a.bound⟩,
              r,L,b,U,a⟩
          · exact fun _ _ _ h => cell_count h
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (squares _ (by omega)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      calc
        _ ≤ 16*(M:ℝ)*((k:ℝ)+1)*2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (harmonic k) (by positivity)) (by norm_num)
        _ = _ := by ring

/-- All valid pairs, including those outside the bands of the lower bound. -/
lemma dichotomy {x : ℕ × ℕ} (defM : M+1 = 2^(k+1)) (h : Counting.ValidPair k x) :
    Short M x ∨ Many M x := by
  obtain ⟨r,E,a⟩ := necessary defM (p:=x.1) (q:=x.2) h
  obtain ⟨L,b,h|⟨l,J,U,h⟩⟩ := a.classify
  · exact .inl ⟨r,L,b,h⟩
  · exact .inr ⟨r,L,b,l,J,U,h⟩

end Erdos470.Upper

namespace Erdos470
open Finset Upper

/-- Elementary upper bound at one exponent, before imposing primality
in the counting step. -/
theorem W_elementary_upper (k : ℕ) : (W k:ℝ) ≤ 68*(2:ℝ)^k*(k+2) := by
  classical
  let S := (primePairs_finite k).toFinset
  let M := 2^(k+1)-1
  have h : 0 < 2^k := by positivity
  have e : M+1 = 2^(k+1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have pos : 0 < M := by rw [pow_succ] at e; omega
  have le : M ≤ 2^(k+1) := by omega
  have w : W k = S.card := Set.ncard_eq_toFinset_card _ (primePairs_finite k)
  have a := short_count le (S:=S.filter (Short M)) (fun _ hx => (mem_filter.mp hx).2)
  have b := many_count pos le (S:=S.filter (fun x => ¬ Short M x)) (by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_filter.mp hx
    have v : x ∈ primePairs k := by simpa [S] using hs
    exact (dichotomy e v).resolve_left hn)
  have c := add_le_add a b
  rw [← Nat.cast_add,card_filter_add_card_filter_not,← w,Nat.cast_succ] at c
  have lm : (M:ℝ) ≤ 2^(k+1) := by exact_mod_cast le
  refine c.trans ?_
  calc
    _ = 34*(M:ℝ)*(k+2) := by ring
    _ ≤ 34*2^(k+1)*((k:ℝ)+2) := by gcongr
    _ = _ := by rw [pow_succ]; ring

end Erdos470

#print axioms Erdos470.W_elementary_upper

/-! ## Pass from prime pairs to distinct integers, retaining a size cutoff -/

namespace Erdos470
open Finset Filter

namespace Upper

noncomputable def pairs (x : ℝ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (primePairs_finite k).toFinset.filter (fun t => ((2^k*t.1*t.2 : ℕ):ℝ) ≤ x)

lemma mem_pairs {x : ℝ} {k : ℕ} {t : ℕ × ℕ} :
    t ∈ pairs x k ↔ Counting.ValidPair k t ∧ ((2^k*t.1*t.2 : ℕ):ℝ) ≤ x := by
  simp [pairs,primePairs]

lemma pairs_le (x : ℝ) (k : ℕ) : (pairs x k).card ≤ W k := by
  rw [W,Set.ncard_eq_toFinset_card _ (primePairs_finite k)]
  exact card_filter_le _ _

lemma exponent {x : ℝ} {k K p q : ℕ} (size : x < 8^(K+1))
    (h : (p,q) ∈ pairs x k) : k ≤ K := by
  obtain ⟨v,hx⟩ := mem_pairs.mp h
  have pow : 1 ≤ 2^k := Nat.one_le_two_pow
  obtain ⟨r,E,a⟩ := necessary (M:=2^(k+1)-1) (Nat.sub_add_cancel Nat.one_le_two_pow) v
  have base : 2^k ≤ p := by
    have := a.gap
    rw [pow_succ] at this
    omega
  have le : (8:ℕ)^k ≤ 2^k*p*q := by
    rw [show (8:ℕ) = 2*2*2 by rfl,mul_pow,mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ base) (base.trans a.lt.le)
  have bd : (8:ℝ)^k < 8^(K+1) :=
    lt_of_le_of_lt (by exact_mod_cast le : (8:ℝ)^k ≤ ((2^k*p*q : ℕ):ℝ)) (hx.trans_lt size)
  by_contra! h'
  exact bd.not_ge (pow_le_pow_right₀ (by norm_num) h')

/-- No disjointness assumptions on the images of the pair sets are needed. -/
theorem sum_pairs {x : ℝ} {K : ℕ} (size : x < 8^(K+1)) :
    (P x:ℝ) ≤ ∑ k ∈ range (K+1), ((pairs x k).card:ℝ) := by
  rw [P,Set.ncard_eq_toFinset_card _ (familyUpTo_finite x)]
  apply by_labels _ (fun n k => ∃ t ∈ pairs x k, n = 2^k*t.1*t.2)
  · intro n hn
    have h : n ∈ familyUpTo x := by simpa using hn
    obtain ⟨hx,w,k,p,q,_,hp,hq,gt,lt,rfl⟩ := h
    have ok : (p,q) ∈ pairs x k := mem_pairs.mpr ⟨⟨hp,hq,gt,lt,w⟩,hx⟩
    exact ⟨k,mem_range.mpr (Nat.lt_succ_of_le (exponent size ok)),(p,q),ok,rfl⟩
  intro k _ A hA
  exact Nat.cast_le.mpr (unique_label (pairs x k) (fun n t => n = 2^k*t.1*t.2)
    hA fun _ _ _ _ a b => a.trans b.symm)

lemma geometric (K : ℕ) : ∑ k ∈ range K, (2:ℝ)^k ≤ 2^K := by
  induction K with
  | zero => simp
  | succ k ih => rw [sum_range_succ,pow_succ]; linarith

lemma root_lower {K : ℕ} {x : ℝ} (h : (8:ℝ)^K ≤ x) :
    (2:ℝ)^K ≤ x^((1:ℝ)/3) := by
  have e : ((8:ℝ)^K)^((1:ℝ)/3) = (2:ℝ)^K := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,mul_comm,pow_mul,
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  exact e.symm.le.trans (Real.rpow_le_rpow (by positivity) h (by norm_num))

lemma log_lower {K : ℕ} {x : ℝ} (h : (8:ℝ)^K ≤ x) : (K:ℝ) ≤ Real.log x := by
  have b := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at b
  have l : 1 ≤ Real.log 8 := by
    have ll := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at ll
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num at ll ⊢
    linarith
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) l).trans b

end Upper
open Upper

theorem P_elementary_upper {x : ℝ} (hx : 1 ≤ x) :
    (P x:ℝ) ≤ 136*x^((1:ℝ)/3)*(Real.log x + 2) := by
  obtain ⟨K,lo,hi⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 8)
  apply (sum_pairs hi).trans
  calc
    _ ≤ ∑ k ∈ range (K+1), (2:ℝ)^k * (68*(K+2:ℝ)) := by
      apply sum_le_sum
      intro k hk
      have le : k ≤ K := Nat.le_of_lt_succ (mem_range.mp hk)
      apply ((Nat.cast_le.mpr (pairs_le x k)).trans (W_elementary_upper k)).trans
      rw [mul_comm (68:ℝ),mul_assoc]
      gcongr
    _ ≤ 2^(K+1) * (68*(K+2:ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (geometric _) (by positivity)
    _ = 136*(2:ℝ)^K*(K+2) := by rw [pow_succ]; ring
    _ ≤ _ := by
      have root := root_lower lo
      have logs := log_lower lo
      gcongr

end Erdos470

#print axioms Erdos470.P_elementary_upper
