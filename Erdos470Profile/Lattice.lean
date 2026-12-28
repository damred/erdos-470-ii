/-
Erdős 470(ii). Lattice counts near an integral slope.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Profile.Labels

@[expose] public section

namespace Erdos470.Profile
open Finset

variable {M D l : ℕ} {Y V R U : ℝ} {a b : Pair} {S : Finset Pair}

lemma tag_eq (e : tag l a = tag l b) :
    (l:ℝ)*p a + q a = l*p b + q b := by rw [← cast_tag,← cast_tag,e]

/-- At fixed tag, passing between two products costs the distance to the line. -/
lemma along (e : tag l a = tag l b) :
    prod a - prod b = (p a-p b)*(q a-l*p b) := by
  unfold prod
  nlinarith only [congrArg (fun z : ℝ => z*p b) (tag_eq e)]

def Side (l : ℕ) (R : ℝ) (S : Finset Pair) : Prop :=
  (∀ a ∈ S, R ≤ q a-l*p a) ∨ (∀ a ∈ S, R ≤ l*p a-q a)

lemma Side.sub {A : Finset Pair} (h : Side l R S) (s : A ⊆ S) : Side l R A := by
  rcases h with e|e
  · exact .inl (fun _ z => e _ (s z))
  · exact .inr (fun _ z => e _ (s z))

lemma transverse (f : Frame M D Y V) (rp : 0 < R) (c : Close M D V S)
    (side : Side l R S) (ha : a ∈ S) (hb : b ∈ S) (e : tag l a = tag l b) :
    p a ≤ p b + M*D*V/R := by
  have v := f.vp
  rw [← sub_le_iff_le_add',le_div_iff₀ rp]
  rcases le_total (p a) (p b) with h|h
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) rp.le) (by positivity)
  have g := tag_eq e
  have id := along e
  rcases side with s|s
  · have u : R ≤ q a-l*p b := by linarith only [s a ha,s b hb,g]
    exact (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)).trans
      (by linarith only [id,c a ha b hb])
  have u : R ≤ -(q a-l*p b) := by linarith only [s a ha,s b hb,g]
  apply (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)).trans
  rw [mul_neg]
  linarith only [id,c b hb a ha]

/-- At one step l, we need only a band, a lower bound for q and
a uniform bound on the distance to the line q = l p. -/
structure Line (M D : ℕ) (Y : ℝ) (l : ℕ) (a : Pair) : Prop where
  lower : (M:ℝ)*D ≤ 16*q a
  left : (D:ℝ) ≤ 64*l
  right : (l:ℝ) ≤ 9*D
  near : dist l a ≤ 64*Y^2

lemma horizontal (f : Frame M D Y V) (h : Line M D Y l a)
    (e : tag l a = tag l b) (u : dist l a ≤ R) (w : dist l b ≤ R) :
    p a ≤ p b + 64*R/D := by
  have dp := zero_lt_one.trans_le f.dp
  have ne : 0 ≤ R := (abs_nonneg _).trans u
  have ha := (abs_le.mp u).1
  have hb := (abs_le.mp w).2
  rw [← sub_le_iff_le_add',le_div_iff₀ dp]
  rcases le_total (p a) (p b) with h'|h'
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') dp.le) (by positivity)
  apply (mul_le_mul_of_nonneg_left h.left (sub_nonneg.mpr h')).trans
  linarith only [ha,hb,tag_eq e]

lemma tag_span (f : Frame M D Y V) (h : Line M D Y l a)
    (width : prod a ≤ prod b + M*D*V) :
    ((tag l a:ℝ)-tag l b)*(M*D:ℝ) ≤ 576*(D*V)*(M*D:ℝ)+16*dist l a^2 := by
  have v := f.vp
  rcases le_total (tag l a:ℝ) (tag l b) with le|le
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (by positivity))
      (by positivity)
  have low : (M:ℝ)*D ≤ 16*((tag l a:ℝ)+tag l b) := by
    have qa : q a ≤ (tag l a:ℝ) := by
      rw [cast_tag]
      apply le_add_of_nonneg_left
      unfold p
      positivity
    linarith only [qa,h.lower,Nat.cast_nonneg (α:=ℝ) (tag l b)]
  apply (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr le)).trans
  have bound := mul_le_mul_of_nonneg_left width (show (0:ℝ) ≤ l by positivity)
  have step := mul_le_mul_of_nonneg_right h.right (show (0:ℝ) ≤ M*D*V by positivity)
  nlinarith only [tag_id l a,tag_id l b,bound,step,sq_nonneg (dist l b)]

/-- Treat the central interval together, including both signs. -/
lemma central (f : Frame M D Y V) (small : (D:ℝ) ≤ Y^2)
    (c : Close M D V S) (ok : ∀ a ∈ S, Line M D Y l a)
    (near : ∀ a ∈ S, dist l a ≤ Y*D) :
    (S.card:ℝ) ≤ 5000000*cost Y V := by
  have y := zero_lt_one.trans_le f.yp
  have d := zero_lt_one.trans_le f.dp
  have v := f.vp
  have m := f.pos
  let B := min (Y*D) (64*Y^2)
  have z : 0 ≤ B := by unfold B; positivity
  have h (a) (ha : a ∈ S) : dist l a ≤ B := le_min (near _ ha) (ok _ ha).near
  have span : ∀ a ∈ S, ∀ b ∈ S, (tag l a:ℝ) ≤ tag l b + (1024+576*(D*V)) := by
    intro a ha b hb
    have t : dist l a ^ 2 ≤ 64*((M:ℝ)*D) := by
      calc
        _ ≤ (Y*D)*(64*Y^2) := by
          rw [sq]
          exact mul_le_mul (near a ha) (ok _ ha).near (abs_nonneg _) (by positivity)
        _ = 64*(Y^3*D) := by ring
        _ ≤ _ := by have := f.low; gcongr
    have u := tag_span f (ok a ha) (c a ha b hb)
    rw [← sub_le_iff_le_add']
    apply le_of_mul_le_mul_right _ (mul_pos m d)
    linarith only [u,t]
  apply (fibres (S:=S) (tag l) (by positivity) (show 0 ≤ 1+64*B/D by positivity) span
    (by
      intro A s e
      apply distinct Prod.fst (by positivity) _ (fun a ha b hb => tag_inj (e a ha b hb))
      intro a ha b hb
      exact horizontal f (ok a (s ha)) (e a ha b hb) (h a (s ha)) (h b (s hb)))).trans
  have h1 : 1+64*B/D ≤ 65*Y := by
    have w : 64*B/D ≤ 64*Y := (div_le_iff₀ d).mpr (by
      linarith only [show B ≤ Y*D from min_le_left _ _])
    linarith only [w,f.yp]
  have h2 : (D:ℝ)*(1+64*B/D) ≤ 4097*Y^2 := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ d.ne']
    linarith only [small,show B ≤ 64*Y^2 from min_le_right _ _]
  unfold cost
  linarith only [h1,mul_le_mul_of_nonneg_right h2 v,y,mul_nonneg (sq_nonneg Y) v]

end Erdos470.Profile

/-! ## Sum the distance ranges without a logarithmic loss -/

namespace Erdos470.Profile
open Finset
variable {M D l : ℕ} {Y V R : ℝ} {S : Finset Pair}

noncomputable def charge (M D : ℕ) (Y V R : ℝ) :=
  R*(1/Y+V) + M*D*V/R

/-- Away from the line, the two bounds for the multiplicity at one tag
are O(R/D) and O(MDV/R). Use the smaller in the mixed terms. -/
lemma shell (f : Frame M D Y V) (lo : Y*D ≤ R) (hi : R ≤ 64*Y^2)
    (c : Close M D V S) (ok : ∀ a ∈ S, Line M D Y l a)
    (near : ∀ a ∈ S, dist l a ≤ 2*R) (side : Side l R S) :
    (S.card:ℝ) ≤ 100000*charge M D Y V R := by
  have y := zero_lt_one.trans_le f.yp
  have d := zero_lt_one.trans_le f.dp
  have v := f.vp
  have m := f.pos
  have rp : 0 < R := lt_of_lt_of_le (by positivity) lo
  let A := 64*R^2/((M:ℝ)*D)
  let B := min (128*R/D) (M*D*V/R)
  have ap : 0 ≤ A := by unfold A; positivity
  have bp : 0 ≤ B := by unfold B; positivity
  have span : ∀ a ∈ S, ∀ b ∈ S, (tag l a:ℝ) ≤ tag l b + (576*(D*V)+A) := by
    intro a ha b hb
    have t := pow_le_pow_left₀ (abs_nonneg _) (near a ha) 2
    have u := tag_span f (ok a ha) (c a ha b hb)
    rw [← sub_le_iff_le_add']
    apply le_of_mul_le_mul_right _ (mul_pos m d)
    rw [add_mul,show A*((M:ℝ)*D) = 64*R^2 from div_mul_cancel₀ _ (by positivity)]
    linarith only [u,t]
  apply (fibres (S:=S) (tag l) (by positivity) (show 0 ≤ 1+B by positivity) span
    (by
      intro T s e
      apply distinct Prod.fst bp _ (fun a ha b hb => tag_inj (e a ha b hb))
      intro a ha b hb
      change p a ≤ p b + B
      rw [← sub_le_iff_le_add']
      apply le_min
      · have u := horizontal f (ok a (s ha)) (e a ha b hb) (near a (s ha)) (near b (s hb))
        rw [show (64:ℝ)*(2*R)=128*R by ring] at u
        exact sub_le_iff_le_add'.mpr u
      exact sub_le_iff_le_add'.mpr (transverse f rp (c.sub s) (side.sub s) ha hb (e a ha b hb)))).trans
  have bound : A ≤ 4096*(R/Y) := by
    unfold A
    calc
      _ ≤ 64*(R*(64*Y^2))/((M:ℝ)*D) := by rw [sq R]; gcongr
      _ ≤ 64*(R*(64*Y^2))/Y^3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact f.low.trans (le_mul_of_one_le_right m.le f.dp)
      _ = _ := by field_simp; ring
  have h1 : (1:ℝ) ≤ R/Y :=
    (one_le_div y).mpr ((le_mul_of_one_le_right y.le f.dp).trans lo)
  have h2 : (D:ℝ)*V ≤ R*V := mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left d.le f.yp).trans lo) v
  have h3 : B ≤ M*D*V/R := min_le_right _ _
  have h4 : (D:ℝ)*V*B ≤ 128*R*V := by
    apply (mul_le_mul_of_nonneg_left (show B ≤ 128*R/D from min_le_left _ _)
      (mul_nonneg d.le v)).trans_eq
    field_simp
  have h5 : A*B ≤ 64*R*V := by
    apply (mul_le_mul_of_nonneg_left h3 ap).trans_eq
    unfold A
    field_simp
  unfold charge
  rw [mul_add R,← mul_div_assoc,mul_one]
  linarith only [h1,h2,h3,h4,h5,bound,mul_nonneg rp.le v,
    show (0:ℝ) ≤ M*D*V/R by positivity]

/-- At each doubling the linear part is charged to the upper endpoint
and the reciprocal part to the lower endpoint. -/
lemma outer (f : Frame M D Y V) (lo : Y*D ≤ R) (hi : R ≤ 64*Y^2)
    (n : ℕ) (endpt : 64*Y^2 < 2^n*R)
    (c : Close M D V S) (ok : ∀ a ∈ S, Line M D Y l a)
    (away : ∀ a ∈ S, R ≤ dist l a) :
    (S.card:ℝ) ≤ 200000*((128*Y^2-R)*(1/Y+V)+2*(M*D*V/R)) := by
  have y := zero_lt_one.trans_le f.yp
  have d := zero_lt_one.trans_le f.dp
  have v := f.vp
  induction n generalizing S R with
  | zero => rw [pow_zero,one_mul] at endpt; exact (endpt.not_ge hi).elim
  | succ n ih =>
    have rp : 0 < R := lt_of_lt_of_le (by positivity) lo
    have h : ∀ T : Finset Pair, T ⊆ S → (∀ a ∈ T, dist l a ≤ 2*R) →
        (T.card:ℝ) ≤ 200000*charge M D Y V R := by
      intro T s near
      rw [show (200000:ℝ) = 100000+100000 by norm_num,add_mul]
      apply separate (fun a => R ≤ q a-l*p a) (fun a => R ≤ l*p a-q a)
      · intro a ha
        rcases le_abs.mp (away a (s ha)) with h|h
        · exact .inl h
        · exact .inr (by linarith)
      · intro A t g
        exact shell f lo hi ((c.sub s).sub t) (fun _ z => ok _ (s (t z)))
          (fun _ z => near _ (t z)) (.inl g)
      · intro A t g
        exact shell f lo hi ((c.sub s).sub t) (fun _ z => ok _ (s (t z)))
          (fun _ z => near _ (t z)) (.inr g)
    by_cases step : 2*R ≤ 64*Y^2
    · have eq : 200000*charge M D Y V R +
          200000*((128*Y^2-2*R)*(1/Y+V)+2*(M*D*V/(2*R))) =
          200000*((128*Y^2-R)*(1/Y+V)+2*(M*D*V/R)) := by
        unfold charge
        ring
      rw [← eq]
      apply separate (fun a => dist l a ≤ 2*R) (fun a => 2*R ≤ dist l a)
        (fun a _ => le_total _ _) h
      intro A t g
      apply ih (by linarith only [lo,rp]) step _ (c.sub t) (fun _ z => ok _ (t z)) g
      rwa [pow_succ (2:ℝ) n,mul_assoc] at endpt
    · apply (h S (by exact fun _ h => h) (fun a ha => (ok a ha).near.trans (not_le.mp step).le)).trans
      unfold charge
      have u : R ≤ 128*Y^2-R := by linarith only [hi]
      have w := mul_le_mul_of_nonneg_right u (show 0 ≤ 1/Y+V by positivity)
      linarith only [w,show (0:ℝ) ≤ M*D*V/R by positivity]

theorem one_line (f : Frame M D Y V) (small : (D:ℝ) ≤ Y^2)
    (c : Close M D V S) (ok : ∀ a ∈ S, Line M D Y l a) :
    (S.card:ℝ) ≤ 50000000*cost Y V := by
  have y := zero_lt_one.trans_le f.yp
  have d := zero_lt_one.trans_le f.dp
  have v := f.vp
  rw [show (50000000:ℝ) = 5000000+45000000 by norm_num,add_mul]
  apply separate (fun a => dist l a ≤ Y*D) (fun a => Y*D ≤ dist l a)
    (fun a _ => le_total _ _)
  · intro A t g
    exact central f small (c.sub t) (fun _ h => ok _ (t h)) g
  intro A t g
  by_cases ne : A.Nonempty
  · obtain ⟨a,ha⟩ := ne
    have hi := (g a ha).trans (ok a (t ha)).near
    have yp : 0 < Y*D := by positivity
    obtain ⟨n,_,h⟩ := exists_nat_pow_near ((one_le_div yp).mpr hi) (by norm_num : (1:ℝ)<2)
    apply (outer f le_rfl hi (n+1) ((div_lt_iff₀ yp).mp h) (c.sub t) (fun _ u => ok _ (t u)) g).trans
    have e : (M:ℝ)*D*V/(Y*D) ≤ 16*Y^2*V := by
      rw [div_le_iff₀ yp]
      linarith only [mul_le_mul_of_nonneg_right f.high (mul_nonneg d.le v)]
    have b : (128*Y^2-Y*D)*(1/Y+V) ≤ 128*cost Y V := by
      apply (mul_le_mul_of_nonneg_right (sub_le_self _ yp.le) (by positivity : 0 ≤ 1/Y+V)).trans_eq
      unfold cost
      field_simp
    unfold cost at b ⊢
    linarith only [e,b,y,mul_nonneg (sq_nonneg Y) v]
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) f.pos_cost.le

end Erdos470.Profile
