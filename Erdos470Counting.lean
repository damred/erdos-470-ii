/-
Erdős 470(ii). A quantitative count of prime pairs at one scale.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Local

@[expose] public section

namespace Erdos470.Counting
open Finset Wide470 Fold470 Local470

/-- At least half the expected number of primes, using a uniform upper
bound on the natural logarithm of every prime under consideration. -/
def Rich (k h a : ℕ) : Prop := h ≤ P a h * (2*(k+3))

/-- The selected windows are wholly inside the range of the centered sum. -/
lemma inside {S u h a : ℕ} (g : Setting S u h)
    (ha : a ∈ Fold470.region S (V h) (group u)) :
    2*(S+1)-radius u h ≤ a ∧ a+h ≤ 2*(S+1)+radius u h := by
  obtain ⟨_,l₁,r₁,l₂,r₂⟩ := location g
  have b := in_band g ha
  simp only [band,mem_union,box,mem_Ico] at b
  omega

lemma log_le {i k : ℕ} (p : i.Prime) (hi : i ≤ 2^(k+3)) :
    Real.log i ≤ (k:ℝ)+3 := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast p.pos
  have l : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have z : (i:ℝ) ≤ (2:ℝ)^(k+3) := by exact_mod_cast hi
  apply (Real.log_le_log ip z).trans
  rw [Real.log_pow]
  apply (mul_le_of_le_one_right (Nat.cast_nonneg _) l).trans
  push_cast
  exact le_rfl

/-- A start with too few primes costs at least a quarter of h² in the variance. -/
lemma poor_cost {k X D h a : ℕ} (cap : X+D ≤ 2^(k+3))
    (lo : X-D ≤ a) (hi : a+h ≤ X+D) (poor : ¬ Rich k h a) :
    (h:ℝ)^2 / 4 ≤ error X D h a ^ 2 := by
  have eq : error X D h a =
      (∑ i ∈ (box a h).filter Nat.Prime, Real.log i) - (h:ℝ) := by
    rw [sum_filter]
    unfold error
    have mem (i : ℕ) (b : i ∈ box a h) : i ∈ Local470.region X D := by
      simp only [box,Local470.region,mem_Ico] at b ⊢
      omega
    rw [sum_congr rfl (fun i bi => show centered X D i =
      (if i.Prime then Real.log i else 0)-1 by rw [centered,ite_eq_left (mem i bi)]),
      sum_sub_distrib,sum_const,box,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,mul_one]
  have bd : (∑ i ∈ (box a h).filter Nat.Prime, Real.log i) ≤
      (P a h:ℝ) * ((k:ℝ)+3) := by
    unfold P
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i b
    obtain ⟨c,p⟩ := mem_filter.mp b
    exact log_le p (((mem_Ico.mp c).2.le.trans hi).trans cap)
  have sm : (P a h:ℝ) * (2*((k:ℝ)+3)) < h := by
    exact_mod_cast lt_of_not_ge poor
  have neg : error X D h a ≤ -(h:ℝ)/2 := by linarith only [eq,bd,sm]
  have b : (h:ℝ)/2 ≤ -error X D h a := by linarith only [neg]
  linarith only [pow_le_pow_left₀ (by positivity) b 2]

/-- The only analytic assumption used by the finite counting argument. -/
def SmallVariance (S u h : ℕ) : Prop :=
  corr (2*(S+1)) (radius u h) h ≤
    (1/2^30:ℝ) * (radius u h:ℝ) * (h:ℝ)^2

open scoped Classical in
noncomputable def poorStarts (k S u h : ℕ) :=
  (Fold470.region S (V h) (group u)).filter (fun a => ¬ Rich k h a)

lemma few_poor {k S u h : ℕ} (g : Setting S u h) (e : S+1 = 2^(k+1))
    (small : SmallVariance S u h) :
    (poorStarts k S u h).card ≤ 1024*(u*h) := by
  classical
  let X := 2*(S+1)
  let D := radius u h
  have hp := g.hp
  have cap : X+D ≤ 2^(k+3) := by
    have dx : D ≤ X := (Nat.le_mul_of_pos_right D (by omega : 0<h)).trans_eq (location g).1.symm
    have eq : 2^(k+3) = 2*X := by unfold X; rw [e,pow_succ _ (k+2),pow_succ _ (k+1)]; ring
    omega
  have sub : poorStarts k S u h ⊆ range (X+D) := by
    intro a ha
    have bd : a+h ≤ X+D := (inside g (mem_filter.mp ha).1).2
    exact mem_range.mpr (by omega)
  have c : ((poorStarts k S u h).card:ℝ)*((h:ℝ)^2/4) ≤ corr X D h := by
    rw [adjoint,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
      (f := fun a => error X D h a ^ 2) (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro a ha
    obtain ⟨b,p⟩ := mem_filter.mp ha
    exact poor_cost cap (inside g b).1 (inside g b).2 p
  have z := c.trans small
  unfold radius at z
  push_cast at z
  have pos : 0 < (h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have bd : ((poorStarts k S u h).card:ℝ) ≤ 1024*((u:ℝ)*h) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (h:ℝ)^2)
    linarith only [z]
  exact_mod_cast bd

/-- Use only the first 2048h translates. They stay on the first branch of
the matching, which also makes the location of the larger prime explicit. -/
def GoodAt (k S h j i : ℕ) : Prop :=
  i < V h ∧ Rich k h (left S j (V h) h i) ∧ Rich k h (right S j (V h) h i)

lemma first {h i : ℕ} (hi : i < V h) :
    i < width (V h) h ∧ i < 2*V h - 8*h := by
  unfold width V at *
  omega

open scoped Classical in
noncomputable def debit (k S h : ℕ) (a : ℕ × ℕ) :=
  if Rich k h (left S a.1 (V h) h a.2) then right S a.1 (V h) h a.2
  else left S a.1 (V h) h a.2

lemma debit_mem {k S j h i : ℕ} (f : Fit S j (V h) h) (hi : i < V h) :
    debit k S h (j,i) ∈ wings S j (V h) := by
  obtain ⟨hl,hr⟩ := located f (first hi).1
  simp only [debit,wings,mem_union]
  split <;> simp [hl,hr]

lemma debit_inj {k S h j t i a : ℕ} (f : Fit S j (V h) h) (g : Fit S t (V h) h)
    (hi : i < V h) (ha : a < V h) (e : debit k S h (j,i) = debit k S h (t,a)) :
    (j,i) = (t,a) := by
  rcases Nat.lt_trichotomy j t with lt|eq|gt
  · exact (separate f g lt (debit_mem f hi) (debit_mem g ha) e).elim
  · subst t
    obtain ⟨hl,hr⟩ := located f (first hi).1
    obtain ⟨hl',hr'⟩ := located f (first ha).1
    obtain ⟨_,_,_,_⟩ := room f
    simp only [wingL,wingR,mem_Ico] at hl hr hl' hr'
    simp only [debit] at e
    suffices i=a by rw [this]
    apply distinct f (first hi).1 (first ha).1
    split_ifs at e <;> omega
  exact (separate g f gt (debit_mem g ha) (debit_mem f hi) e.symm).elim

/-- Each unsuccessful index accounts for V distinct poor starts.
Pick just one successful translate per remaining index. -/
theorem many_good {k S u h : ℕ} (g : Setting S u h) (e : S+1 = 2^(k+1))
    (small : SmallVariance S u h) :
    ∃ J : Finset ℕ, ∃ i : ℕ → ℕ, u ≤ J.card ∧
      ∀ j ∈ J, j ∈ group u ∧ GoodAt k S h j (i j) := by
  classical
  let ok := fun j => ∃ a, GoodAt k S h j a
  let bad := (group u).filter fun j => ¬ok j
  let J := (group u).filter ok
  have loss : (bad ×ˢ range (V h)).card ≤ (poorStarts k S u h).card := by
    apply card_le_card_of_injOn (debit k S h)
    · rintro ⟨j,i⟩ b
      obtain ⟨bj,bi⟩ := mem_product.mp b
      obtain ⟨gj,nj⟩ := mem_filter.mp bj
      have l := mem_range.mp bi
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,gj,debit_mem (group_fit g j gj) l⟩,?_⟩
      simp only [debit]
      split
      · next good => exact fun p => nj ⟨i,l,good,p⟩
      · assumption
    rintro ⟨j,i⟩ b ⟨t,a⟩ c d
    obtain ⟨bj,bi⟩ := mem_product.mp b
    obtain ⟨bt,ba⟩ := mem_product.mp c
    exact debit_inj (group_fit g _ (mem_filter.mp bj).1) (group_fit g _ (mem_filter.mp bt).1)
      (mem_range.mp bi) (mem_range.mp ba) d
  rw [card_product,card_range] at loss
  have v : 0 < V h := by have := g.hp; unfold V; omega
  have le : bad.card ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ v
    apply (loss.trans (few_poor g e small)).trans
    unfold V
    nlinarith only [Nat.zero_le (u*h)]
  have sum : J.card + bad.card = 2*u :=
    (card_filter_add_card_filter_not (s:=group u) ok).trans (group_card u)
  have pick : ∀ j, ∃ a, j ∈ J → GoodAt k S h j a := by
    intro j
    by_cases b : j ∈ J
    · obtain ⟨a,p⟩ := (mem_filter.mp b).2
      exact ⟨a,fun _ => p⟩
    exact ⟨0,fun c => (b c).elim⟩
  exact ⟨J,fun j => Classical.choose (pick j),by omega,fun j b =>
    ⟨(mem_filter.mp b).1,Classical.choose_spec (pick j) b⟩⟩

/-- Every pair in this product is valid. Keeping one translate per index
lets us sum the product cardinalities without a multiplicity loss. -/
def rectangle (S h j i : ℕ) : Finset (ℕ × ℕ) :=
  ((box (left S j (V h) h i) h).filter Nat.Prime) ×ˢ
  ((box (right S j (V h) h i) h).filter Nat.Prime)

lemma rectangle_count {k S h j i : ℕ} (a : GoodAt k S h j i) :
    h^2 ≤ (rectangle S h j i).card * (2*(k+3))^2 := by
  rw [rectangle,card_product]
  have b := Nat.mul_le_mul a.2.1 a.2.2
  unfold P at b
  exact (sq h).le.trans (b.trans_eq (by ring))

lemma right_in_wing {S h j i q : ℕ} (a : i < V h)
    (b : q ∈ box (right S j (V h) h i) h) :
    q ∈ wings S j (V h) := by
  rw [right,ite_eq_left (first a).2,box,mem_Ico] at b
  apply mem_union_right
  rw [wingR,mem_Ico]
  unfold V at *
  omega

lemma scale_band {S h j i q u : ℕ} (g : Setting S u h) (gj : j ∈ group u) (a : i < V h)
    (b : q ∈ box (right S j (V h) h i) h) :
    8000*(V h*u) ≤ q-2*S ∧ q-2*S ≤ 9000*(V h*u) := by
  rw [right,ite_eq_left (first a).2,box,mem_Ico,r] at b
  obtain ⟨le,ge⟩ := scale_bounds g gj
  rw [mul_assoc] at le ge
  have hp := g.hp
  have up := g.up
  have uj := (mem_Ico.mp gj).2
  have v1 : V h ≤ V h*u := Nat.le_mul_of_pos_right _ (by omega)
  have v2 : 2048*u ≤ V h*u := Nat.mul_le_mul_right u (by unfold V; omega)
  have v3 : 3*h ≤ V h := by unfold V; omega
  omega

/-- A witness counted by its ordered pair of distinct odd primes. -/
def ValidPair (k : ℕ) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ x.2.Prime ∧ 2 < x.1 ∧ x.1 < x.2 ∧ PrimitiveWeird (2^k*x.1*x.2)

/-- Retain the actual two prime windows, including their common translate. -/
def InWindows (S u h : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ j ∈ group u, ∃ i < V h, x ∈ rectangle S h j i

/-- Count a single scale while retaining the geometry of each witness. -/
theorem one_scale_located {k S u h : ℕ} (g : Setting S u h) (e : S+1 = 2^(k+1))
    (small : SmallVariance S u h) :
    ∃ T : Finset (ℕ × ℕ), 2^k ≤ T.card * (2^38*(k+3)^2) ∧
      ∀ x ∈ T, ValidPair k x ∧
        8000*(V h*u) ≤ x.2-2*S ∧ x.2-2*S ≤ 9000*(V h*u) ∧
        InWindows S u h x := by
  obtain ⟨J,i,size,ok⟩ := many_good g e small
  let R := fun j => rectangle S h j (i j)
  have dis : Set.PairwiseDisjoint (J : Set ℕ) R := by
    intro j bj t bt ne
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ c d
    obtain ⟨gj,aj⟩ := ok j bj
    obtain ⟨gt,at'⟩ := ok t bt
    have lj := right_in_wing aj.1 (mem_filter.mp (mem_product.mp c).2).1
    have lt := right_in_wing at'.1 (mem_filter.mp (mem_product.mp d).2).1
    rcases lt_or_gt_of_ne ne with a|a
    · exact separate (group_fit g _ gj) (group_fit g _ gt) a lj lt rfl
    exact separate (group_fit g _ gt) (group_fit g _ gj) a lt lj rfl
  refine ⟨J.biUnion R,?_,?_⟩
  · have c : u*h^2 ≤ (J.biUnion R).card * (2*(k+3))^2 := by
      rw [card_biUnion dis,sum_mul]
      apply (Nat.mul_le_mul_right _ size).trans
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun j b => rectangle_count (ok j b).2
    have a : 2^k = 2^36*(u*h^2) := by
      have z := g.eq.symm.trans e
      rw [pow_succ 2 k] at z
      unfold V at z
      linarith only [z]
    rw [a]
    exact (Nat.mul_le_mul_left (2^36) c).trans_eq (by ring)
  rintro ⟨p,q⟩ b
  obtain ⟨j,bj,c⟩ := mem_biUnion.mp b
  obtain ⟨gj,aj⟩ := ok j bj
  obtain ⟨lp,pp⟩ := mem_filter.mp (mem_product.mp c).1
  obtain ⟨uq,pq⟩ := mem_filter.mp (mem_product.mp c).2
  obtain ⟨w,gt,lo,hi⟩ := Fold470.pair e (group_fit g j gj) (first aj.1).1 pp pq lp uq
  obtain ⟨le,ge⟩ := scale_band g gj aj.1 uq
  exact ⟨⟨pp,pq,gt,lo.trans hi,w⟩,le,ge,j,gj,i j,aj.1,c⟩

/-- The band for q is recorded to permit disjoint unions over dyadic h. -/
theorem one_scale {k S u h : ℕ} (g : Setting S u h) (e : S+1 = 2^(k+1))
    (small : SmallVariance S u h) :
    ∃ T : Finset (ℕ × ℕ), 2^k ≤ T.card * (2^38*(k+3)^2) ∧
      ∀ x ∈ T, ValidPair k x ∧
        8000*(V h*u) ≤ x.2-2*S ∧ x.2-2*S ≤ 9000*(V h*u) := by
  obtain ⟨T,sz,ok⟩ := one_scale_located g e small
  refine ⟨T,sz,fun x hx => ?_⟩
  obtain ⟨v,l,r,_⟩ := ok x hx
  exact ⟨v,l,r⟩

end Erdos470.Counting

#print axioms Erdos470.Counting.one_scale
