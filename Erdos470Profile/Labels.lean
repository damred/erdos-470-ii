/-
Erdős 470(ii). Integer labels, multiplicities and scales.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Critical.Geometry

@[expose] public section

namespace Erdos470.Profile
open Finset Upper

variable {α : Type} {S : Finset α} {U V : ℝ}

lemma diameter (f : α → ℕ) (up : 0 ≤ U)
    (span : ∀ a ∈ S, ∀ b ∈ S, (f a:ℝ) ≤ f b + U) :
    ((S.image f).card:ℝ) ≤ 1 + U := by
  by_cases h : S.Nonempty
  · obtain ⟨x,hx,lo⟩ := S.exists_min_image f h
    obtain ⟨y,hy,hi⟩ := S.exists_max_image f h
    have le : S.image f ⊆ Icc (f x) (f y) := by
      intro i h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨lo a ha,hi a ha⟩
    apply (Nat.cast_le.mpr (card_le_card le)).trans
    rw [Nat.card_Icc,Nat.cast_sub (show f x ≤ f y+1 by have := lo y hy; omega),Nat.cast_succ]
    linarith only [span y hy x hx]
  · rw [not_nonempty_iff_eq_empty.mp h,image_empty,card_empty,Nat.cast_zero]
    positivity

lemma distinct (f : α → ℕ) (up : 0 ≤ U)
    (span : ∀ a ∈ S, ∀ b ∈ S, (f a:ℝ) ≤ f b + U)
    (inj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    (S.card:ℝ) ≤ 1+U := by
  have h := diameter f up span
  rwa [card_image_of_injOn (show Set.InjOn f (S : Set α) from fun a ha b hb => inj a ha b hb)] at h

lemma fibres (f : α → ℕ) (up : 0 ≤ U) (vp : 0 ≤ V)
    (span : ∀ a ∈ S, ∀ b ∈ S, (f a:ℝ) ≤ f b + U)
    (piece : ∀ A : Finset α, A ⊆ S → (∀ a ∈ A, ∀ b ∈ A, f a = f b) → (A.card:ℝ) ≤ V) :
    (S.card:ℝ) ≤ (1+U)*V := by
  calc
    _ ≤ ∑ _i ∈ S.image f, V := by
      apply by_labels _ (fun a i => a ∈ S ∧ f a = i)
      · exact fun a ha => ⟨f a,mem_image_of_mem f ha,ha,rfl⟩
      intro i _ A h
      exact piece A (fun a ha => (h a ha).1)
        (fun a ha b hb => (h a ha).2.trans (h b hb).2.symm)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (diameter _ up span) vp

lemma relation (R : α → ℕ → Prop) (up : 0 ≤ U) (vp : 0 ≤ V)
    (cover : ∀ a ∈ S, ∃ l, R a l)
    (span : ∀ a ∈ S, ∀ b ∈ S, ∀ i j, R a i → R b j → (i:ℝ) ≤ j+U)
    (piece : ∀ l, ∀ A : Finset α, A ⊆ S → (∀ a ∈ A, R a l) → (A.card:ℝ) ≤ V) :
    (S.card:ℝ) ≤ (1+U)*V := by
  classical
  let f (a : α) := if h : ∃ l, R a l then Classical.choose h else 0
  have spec (a : α) (ha : a ∈ S) : R a (f a) := by
    unfold f
    rw [dite_eq_left (cover a ha)]
    exact Classical.choose_spec (cover a ha)
  apply fibres f up vp (fun a ha b hb => span a ha b hb _ _ (spec a ha) (spec b hb))
  intro A h e
  by_cases t : A.Nonempty
  · obtain ⟨b,hb⟩ := t
    apply piece (f b) A h
    intro a ha
    rw [← e a ha b hb]
    exact spec a (h ha)
  simpa [not_nonempty_iff_eq_empty.mp t] using vp

lemma separate (P Q : α → Prop) (cover : ∀ a ∈ S, P a ∨ Q a)
    (l : ∀ A : Finset α, A ⊆ S → (∀ a ∈ A, P a) → (A.card:ℝ) ≤ U)
    (r : ∀ A : Finset α, A ⊆ S → (∀ a ∈ A, Q a) → (A.card:ℝ) ≤ V) :
    (S.card:ℝ) ≤ U+V := by
  apply split_cost (fun a => a ∈ S ∧ P a) (fun a => a ∈ S ∧ Q a)
  · intro a ha
    exact (cover a ha).imp (fun h => ⟨ha,h⟩) (fun h => ⟨ha,h⟩)
  · exact fun A h => l A (fun a ha => (h a ha).1) (fun a ha => (h a ha).2)
  · exact fun A h => r A (fun a ha => (h a ha).1) (fun a ha => (h a ha).2)

abbrev Pair := ℕ × ℕ
noncomputable def p (a : Pair) : ℝ := a.1
noncomputable def q (a : Pair) : ℝ := a.2
noncomputable def prod (a : Pair) : ℝ := p a*q a
def tag (l : ℕ) (a : Pair) := l*a.1+a.2
noncomputable def dist (l : ℕ) (a : Pair) := |q a-l*p a|

lemma cast_tag (l : ℕ) (a : Pair) : (tag l a:ℝ) = l*p a+q a := by
  unfold tag p q
  push_cast
  rfl

lemma tag_id (l : ℕ) (a : Pair) :
    (tag l a:ℝ)^2 = 4*l*prod a + dist l a^2 := by
  rw [cast_tag,dist,sq_abs,prod]
  ring

lemma tag_inj {l : ℕ} {a b : Pair} (h : tag l a = tag l b) (e : a.1 = b.1) : a = b := by
  unfold tag at h
  rw [e] at h
  exact Prod.ext e (Nat.add_left_cancel h)

/-- D is comparable to x/8^k, Y to 2^(k/3), and V to H·2^k/x. -/
structure Frame (M D : ℕ) (Y V : ℝ) : Prop where
  dp : 1 ≤ (D:ℝ)
  yp : 1 ≤ Y
  vp : 0 ≤ V
  vu : V ≤ 64*Y
  low : Y^3 ≤ M
  high : (M:ℝ) ≤ 16*Y^3

variable {M D : ℕ} {Y : ℝ}
lemma Frame.pos (a : Frame M D Y V) : 0 < (M:ℝ) :=
  lt_of_lt_of_le (pow_pos (zero_lt_one.trans_le a.yp) _) a.low

/-- All products are in a common interval of length at most MDV. -/
def Close (M D : ℕ) (V : ℝ) (S : Finset Pair) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, prod a ≤ prod b + M*D*V

lemma Close.sub {A B : Finset Pair} (c : Close M D V B) (s : A ⊆ B) : Close M D V A :=
  fun a ha b hb => c a (s ha) b (s hb)

noncomputable def cost (Y V : ℝ) := Y+Y^2*V
lemma Frame.pos_cost (a : Frame M D Y V) : 0 < cost Y V := by
  have y := zero_lt_one.trans_le a.yp
  have v := a.vp
  unfold cost
  positivity

end Erdos470.Profile
