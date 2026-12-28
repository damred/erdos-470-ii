/-
Erdős 470(ii). The elementary estimate at one exponent.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Profile.Lattice

@[expose] public section

namespace Erdos470.Profile
open Finset Upper
variable {M D k r s L b L' b' : ℕ} {Y V : ℝ} {a z : Pair} {S : Finset Pair}

def Row (M D : ℕ) (a : Pair) : Prop :=
  Critical.Band M D a.2 ∧ ∃ r L b, Entry M a.1 a.2 r L b

lemma entry_bounds (e : Entry M a.1 a.2 r L b) :
    p a = M+(r:ℝ) ∧ (M:ℝ) ≤ p a ∧ p a ≤ 2*M ∧ (b:ℝ) ≤ p a ∧
    (M:ℝ)*p a = r*q a+L*p a+b := by
  unfold p q
  have g := e.gap
  have := e.small
  have := e.br
  exact ⟨by exact_mod_cast g,by exact_mod_cast (show M ≤ a.1 by omega),
    by exact_mod_cast (show a.1 ≤ 2*M by omega),by exact_mod_cast (show b ≤ a.1 by omega),
    by exact_mod_cast e.eq⟩

lemma gap_real (e : Entry M a.1 a.2 r L b) (h : Critical.Band M D a.2) :
    (r:ℝ)*D ≤ 32*M := by exact_mod_cast Critical.gap_bound e h

/-- For a fixed first prime, the available interval for the first
quotient has length O(1+V) even if the second prime can vary by DV. -/
lemma partner_span (f : Frame M D Y V) (e : Entry M a.1 a.2 r L b)
    (e' : Entry M z.1 z.2 s L' b') (h : Critical.Band M D a.2)
    (same : a.1 = z.1) (c : prod z ≤ prod a + M*D*V) :
    (L:ℝ) ≤ L'+(1+32*V) := by
  have m := f.pos
  have v := f.vp
  obtain ⟨g,low,_,_,eq⟩ := entry_bounds e
  obtain ⟨g',_,_,u,eq'⟩ := entry_bounds e'
  have pp := m.trans_le low
  have id : p z = p a := by unfold p; rw [same]
  have sr : s = r := Nat.add_left_cancel (e'.gap.symm.trans (same.symm.trans e.gap))
  subst s
  unfold prod at c
  rw [id] at c u eq'
  have short : q z ≤ q a + D*V := by
    apply le_of_mul_le_mul_left _ pp
    linarith only [c,mul_le_mul_of_nonneg_right low (show 0 ≤ (D:ℝ)*V by positivity)]
  apply le_of_mul_le_mul_right _ pp
  linarith only [mul_le_mul_of_nonneg_left short (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_right (gap_real e h) v,mul_le_mul_of_nonneg_right low v,
    eq,eq',u,Nat.cast_nonneg (α:=ℝ) b]

lemma row_count (f : Frame M D Y V) (c : Close M D V S)
    (ok : ∀ a ∈ S, Row M D a) (narrow : ∀ a ∈ S, ∀ b ∈ S, p a ≤ p b+200000*Y) :
    (S.card:ℝ) ≤ 10000000*cost Y V := by
  have v := f.vp
  have y := zero_lt_one.trans_le f.yp
  calc
    _ ≤ (1+200000*Y)*((1+(1+32*V))*1) := by
      apply fibres Prod.fst (by positivity) (by positivity) narrow
      intro A sub same
      apply relation (fun a L => ∃ r b, Entry M a.1 a.2 r L b) (by positivity) (by norm_num)
      · intro a ha
        obtain ⟨r,L,b,e⟩ := (ok _ (sub ha)).2
        exact ⟨L,r,b,e⟩
      · rintro a ha z hz i j ⟨r,b,e⟩ ⟨s,b',e'⟩
        exact partner_span f e e' (ok _ (sub ha)).1 (same a ha z hz)
          (c _ (sub hz) _ (sub ha))
      intro L T t good
      have u : T.card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha z hz
        obtain ⟨r,b,e⟩ := good a ha
        obtain ⟨s,b',e'⟩ := good z hz
        have id := same a (t ha) z (t hz)
        have sr : s = r := Nat.add_left_cancel (e'.gap.symm.trans (id.symm.trans e.gap))
        subst s
        rw [← id] at e'
        exact Prod.ext id (e.unique e')
      exact_mod_cast u
    _ ≤ _ := by
      unfold cost
      have s : Y ≤ Y^2 := by nlinarith only [f.yp]
      linarith only [f.yp,v,mul_le_mul_of_nonneg_right f.yp v,mul_le_mul_of_nonneg_right s v]

/-- Away from the stationary point the difference of the reciprocal
products is bounded below by a linear function of the gap difference. -/
lemma linear_gap (f : Frame M D Y V) (e : Entry M a.1 a.2 r L b)
    (e' : Entry M z.1 z.2 s L' b') (h : Critical.Band M D a.2)
    (h' : Critical.Band M D z.2) (small : 2*r ≤ M) (cap : (L:ℝ) ≤ Y+8*D)
    (c : prod a ≤ prod z + M*D*V) :
    p z ≤ p a+200000*Y := by
  have m := f.pos
  have d := zero_lt_one.trans_le f.dp
  have y := zero_lt_one.trans_le f.yp
  have v := f.vp
  obtain ⟨g,_,pm,bp,eq⟩ := entry_bounds e
  obtain ⟨g',_,_,_,eq'⟩ := entry_bounds e'
  rw [g,g',add_assoc,add_le_add_iff_left]
  rcases le_total (s:ℝ) r with rs|rs
  · exact rs.trans (le_add_of_nonneg_right (by positivity))
  have p0 : 0 ≤ p a := by unfold p; positivity
  have p1 : 0 ≤ p z := by unfold p; positivity
  have sq : 2*(r:ℝ)*s ≤ (M:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast small) (by exact_mod_cast e'.small.le)
      (by positivity) m.le
  have lower : (M:ℝ)^3*(s-r:ℝ) ≤
      2*(M*p a^2*s-M*p z^2*r) := by
    rw [g,g']
    nlinarith only [mul_le_mul_of_nonneg_right sq (mul_nonneg m.le (sub_nonneg.mpr rs))]
  have major : (M:ℝ)*p a^2 ≤ r*prod a + (L+1)*p a^2 := by
    unfold prod
    nlinarith only [congrArg (fun t : ℝ => t*p a) eq,mul_le_mul_of_nonneg_right bp p0]
  have minor : (s:ℝ)*prod z ≤ M*p z^2 := by
    have e0 : (s:ℝ)*q z ≤ M*p z := by
      linarith only [eq',mul_nonneg (Nat.cast_nonneg (α:=ℝ) L') p1,Nat.cast_nonneg (α:=ℝ) b']
    unfold prod
    nlinarith only [mul_le_mul_of_nonneg_right e0 p1]
  have charge : (L+1:ℝ)*s ≤ 258*Y*M := by
    have sm : (s:ℝ) ≤ M := by exact_mod_cast e'.small.le
    linarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) s),
      gap_real e' h',sm,mul_le_mul_of_nonneg_left sm y.le,mul_le_mul_of_nonneg_right f.yp m.le]
  have cost : (L+1:ℝ)*s*p a^2 ≤ 258*Y*M*(2*M)^2 :=
    mul_le_mul charge (pow_le_pow_left₀ p0 pm 2) (sq_nonneg _) (by positivity)
  have excess : (r:ℝ)*D*V*(M*s) ≤ (32*(M:ℝ))*(64*Y)*(M*M) :=
    mul_le_mul (mul_le_mul (gap_real e h) f.vu v (by positivity))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast e'.small.le) m.le) (by positivity) (by positivity)
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_left _ (pow_pos m 3)
  linarith only [lower,cost,excess,mul_le_mul_of_nonneg_right major (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_right minor (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_right c (show (0:ℝ) ≤ r*s by positivity),
    show (0:ℝ) ≤ Y*M^3 by positivity]

end Erdos470.Profile

/-! ## Use the last row of the residue obstruction to select the slope -/

namespace Erdos470.Profile
open Finset Upper
variable {M D k r L b J U l : ℕ} {Y V : ℝ} {a z : Pair} {S : Finset Pair}

def Low (M D : ℕ) (Y : ℝ) (a : Pair) : Prop :=
  ∃ r L b, Entry M a.1 a.2 r L b ∧ 2*r ≤ M ∧ (L:ℝ) ≤ Y+8*D

def Far (M D : ℕ) (Y : ℝ) (a : Pair) : Prop :=
  (D:ℝ) ≤ 64 ∧ Y^2 ≤ q a-p a ∧ prod a ≤ M*(tag 1 a:ℝ) ∧
    (M:ℝ)*tag 1 a ≤ prod a+1100*Y*M

lemma low_cases (f : Frame M D Y V) (e : Entry M a.1 a.2 r L b)
    (h : Critical.Band M D a.2) (cap : (L:ℝ) ≤ Y+8*D) :
    Low M D Y a ∨ Far M D Y a ∨ ∃ l, Line M D Y l a := by
  by_cases sm : 2*r ≤ M
  · exact .inl ⟨r,L,b,e,sm,cap⟩
  have yr := f.yp
  have m := f.pos
  have d : (D:ℝ) ≤ 64 := by
    apply le_of_mul_le_mul_left _ m
    have rr : (M:ℝ) ≤ 2*r := by exact_mod_cast (show M ≤ 2*r by omega)
    linarith only [mul_le_mul_of_nonneg_right rr (Nat.cast_nonneg (α:=ℝ) D),gap_real e h]
  right
  rcases le_total (Y^2) (q a-p a) with big|small
  · obtain ⟨g,_,pm,bp,eq⟩ := entry_bounds e
    have id : (M:ℝ)*tag 1 a = prod a+(L*p a+b) := by
      rw [cast_tag,prod,Nat.cast_one,one_mul]
      linarith only [eq,congrArg (fun t : ℝ => t*q a) g]
    have w : (L+1:ℝ) ≤ 514*Y := by linarith only [cap,d,yr]
    have t := mul_le_mul w pm (show 0 ≤ p a by unfold p; positivity) (by linarith)
    refine .inl ⟨d,big,?_,?_⟩
    · rw [id]
      apply le_add_of_nonneg_right
      unfold p
      positivity
    linarith only [id,t,bp,mul_pos (zero_lt_one.trans_le yr) m]
  refine .inr ⟨1,by unfold q; exact_mod_cast h.lo,by norm_num; exact_mod_cast d,?_,?_⟩
  · have := f.dp
    norm_num
    linarith
  · rw [dist,Nat.cast_one,one_mul,abs_of_nonneg]
    · linarith only [small,sq_nonneg Y]
    exact sub_nonneg.mpr (by unfold p q; exact_mod_cast e.lt.le)

/-- A large first quotient forces a small distance from the integral
slope given by the residue run. Only the first and last rows are needed. -/
lemma high_line (f : Frame M D Y V) (e : Long M a.1 a.2 r L b l J U)
    (h : Critical.Band M D a.2) (large : Y ≤ (L:ℝ)) :
    Line M D Y l a := by
  obtain ⟨left,right⟩ := Critical.step_range e h
  refine ⟨by unfold q; exact_mod_cast h.lo,by exact_mod_cast left,by exact_mod_cast right,?_⟩
  obtain ⟨c,cp,cr,eq⟩ := e.last
  have rel : (J:ℝ)*(q a-l*p a) = (b:ℝ)-c := by
    have t : (J:ℝ)*q a+c = J*l*p a+b := by unfold p q; exact_mod_cast eq
    linarith only [t]
  have u : (J:ℝ)*dist l a ≤ r := by
    rw [dist,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) J),← abs_mul,rel]
    have b0 : (b:ℝ) ≤ r := by exact_mod_cast e.br.le
    have c0 : (c:ℝ) ≤ r := by exact_mod_cast cr.le
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) b],by linarith [Nat.cast_nonneg (α:=ℝ) c]⟩
  have hi : L ≤ 2*(J*l) := by
    have t := e.right
    have := Nat.le_mul_of_pos_left l e.jp
    rw [add_mul,one_mul] at t
    omega
  have cy : Y ≤ 2*((J:ℝ)*l) := large.trans (by exact_mod_cast hi)
  have bd : (l:ℝ)*r ≤ 2*M := by exact_mod_cast e.bound
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le f.yp)
  apply (mul_le_mul_of_nonneg_right cy (show 0 ≤ dist l a from abs_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) l),bd,f.high]

theorem cases_of_pair (f : Frame M D Y V) (eq : M+1 = 2^(k+1))
    (ok : Counting.ValidPair k a) (h : Critical.Band M D a.2) :
    Row M D a ∧ (Low M D Y a ∨ Far M D Y a ∨ ∃ l, Line M D Y l a) := by
  obtain ⟨r,E,run⟩ := necessary (p:=a.1) (q:=a.2) eq ok
  obtain ⟨L,b,⟨e,one⟩|⟨l,J,U,e⟩⟩ := run.classify
  · have le : L ≤ 8*D := by
      apply le_of_mul_le_mul_right _ (e.pos.trans e.small)
      calc
        _ ≤ L*a.1 := Nat.mul_le_mul_left _ (by have := e.gap; omega)
        _ ≤ a.2 := one.le
        _ ≤ 8*M*D := h.hi
        _ = _ := by ring
    have u : (L:ℝ) ≤ 8*D := by exact_mod_cast le
    exact ⟨⟨h,r,L,b,e⟩,low_cases f e h (by linarith only [u,f.yp])⟩
  refine ⟨⟨h,r,L,b,e.toEntry⟩,?_⟩
  rcases le_total (L:ℝ) Y with u|u
  · exact low_cases f e.toEntry h (by linarith only [u,f.dp])
  exact .inr (.inr ⟨l,high_line f e h u⟩)

/-- The product already determines l up to a bounded error. -/
lemma step_center (f : Frame M D Y V) (ok : Row M D a) (line : Line M D Y l a) :
    (l:ℝ)*M^2 ≤ prod a+128*M^2 ∧ prod a ≤ l*(M:ℝ)^2+1000*M^2 := by
  obtain ⟨h,r,L,b,e⟩ := ok
  obtain ⟨g,low,pm,_⟩ := entry_bounds e
  have m := f.pos
  have p0 := m.le.trans low
  have y2 : Y^2 ≤ M := (pow_le_pow_right₀ f.yp (by decide : 2 ≤ 3)).trans f.low
  have u : |q a-l*p a| ≤ 64*M := line.near.trans (by gcongr)
  obtain ⟨lower,higher⟩ := abs_le.mp u
  have t := mul_le_mul_of_nonneg_right lower p0
  have t' := mul_le_mul_of_nonneg_right higher p0
  have rm := mul_le_mul_of_nonneg_left pm m.le
  have lp := Nat.cast_nonneg (α:=ℝ) l
  have lr : (l:ℝ)*r ≤ 288*M := by
    linarith only [mul_le_mul_of_nonneg_right line.right (Nat.cast_nonneg (α:=ℝ) r),gap_real e h]
  have diff : (l:ℝ)*p a^2 ≤ l*(M:ℝ)^2+864*M^2 := by
    have w := mul_le_mul lr (show p a+M ≤ 3*M by linarith only [pm])
      (by positivity) (by positivity)
    rw [g] at w ⊢
    linarith only [w]
  unfold prod
  exact ⟨by linarith only [t,rm,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m.le low 2) lp],
    by linarith only [t',rm,diff,sq_nonneg (M:ℝ)]⟩

end Erdos470.Profile

/-! ## Uniform elementary interval count at one exponent -/

namespace Erdos470.Profile
open Finset Upper
variable {M D k : ℕ} {Y V : ℝ} {S : Finset Pair}

lemma far_count (f : Frame M D Y V) (c : Close M D V S)
    (ok : ∀ a ∈ S, Far M D Y a) :
    (S.card:ℝ) ≤ 10000000*cost Y V := by
  have y := zero_lt_one.trans_le f.yp
  have v := f.vp
  have m := f.pos
  have span : ∀ a ∈ S, ∀ b ∈ S, (tag 1 a:ℝ) ≤ tag 1 b+6000*Y := by
    intro a ha b hb
    obtain ⟨le,_,_,t⟩ := ok a ha
    have d := mul_le_mul le f.vu v (by norm_num)
    apply le_of_mul_le_mul_left _ m
    linarith only [c a ha b hb,t,(ok b hb).2.2.1,mul_le_mul_of_nonneg_left d m.le,mul_pos y m]
  calc
    _ ≤ (1+6000*Y)*(1+1024*Y*V) := by
      apply fibres (tag 1) (by positivity) (by positivity) span
      intro A s g
      have side : Side 1 (Y^2) A := .inl fun a ha => by
        simpa using (ok a (s ha)).2.1
      apply distinct Prod.fst (by positivity) _ (fun a ha b hb => tag_inj (g a ha b hb))
      intro a ha b hb
      have u := transverse f (pow_pos y 2) (c.sub s) side ha hb (g a ha b hb)
      apply u.trans
      apply add_le_add le_rfl
      rw [div_le_iff₀ (pow_pos y 2)]
      have h := mul_le_mul f.high (ok a (s ha)).1 (Nat.cast_nonneg _) (by positivity)
      linarith only [mul_le_mul_of_nonneg_right h v]
    _ ≤ _ := by
      unfold cost
      have u : Y ≤ Y^2 := by nlinarith only [f.yp]
      linarith only [f.yp,v,mul_le_mul_of_nonneg_right u v,mul_nonneg (sq_nonneg Y) v]

lemma lines_count (f : Frame M D Y V) (small : (D:ℝ) ≤ Y^2)
    (c : Close M D V S) (ok : ∀ a ∈ S, Row M D a)
    (lines : ∀ a ∈ S, ∃ l, Line M D Y l a) :
    (S.card:ℝ) ≤ (1+2000)*(50000000*cost Y V) := by
  have m := f.pos
  have v := f.vp
  have y := zero_lt_one.trans_le f.yp
  apply relation (fun a l => Line M D Y l a) (by norm_num)
    (mul_nonneg (by norm_num) f.pos_cost.le) lines
  · intro a ha b hb i j u w
    have t : (D:ℝ)*V ≤ 64*M := by
      linarith only [mul_le_mul small f.vu v (sq_nonneg _),f.low]
    apply le_of_mul_le_mul_right _ (pow_pos m 2)
    linarith only [(step_center f (ok a ha) u).1,(step_center f (ok b hb) w).2,
      c a ha b hb,mul_le_mul_of_nonneg_left t m.le,sq_nonneg (M:ℝ)]
  exact fun _ _ h g => one_line f small (c.sub h) g

/-- Per exponent the two terms are of order 2^(k/3) and H·2^(5k/3)/x. -/
theorem single_exponent (f : Frame M D Y V) (eq : M+1 = 2^(k+1))
    (ok : ∀ a ∈ S, Counting.ValidPair k a ∧ Critical.Band M D a.2)
    (c : Close M D V S) :
    (S.card:ℝ) ≤ 10^12*cost Y V := by
  have h := fun a ha => cases_of_pair f eq (ok a ha).1 (ok a ha).2
  have rows : ∀ a ∈ S, Row M D a := fun a ha => (h a ha).1
  have pc := f.pos_cost
  by_cases small : (D:ℝ) ≤ Y^2
  · apply le_trans (b:=10000000*cost Y V+(10000000*cost Y V+(1+2000)*(50000000*cost Y V)))
      _ (by linarith only [pc])
    apply separate (Low M D Y) (fun a => Far M D Y a ∨ ∃ l, Line M D Y l a)
      (fun a ha => (h a ha).2)
    · intro A s u
      apply row_count f (c.sub s) (fun a ha => rows a (s ha))
      intro z hz a ha
      obtain ⟨r,L,b,e,sm,cap⟩ := u a ha
      obtain ⟨r',L',b',e',_⟩ := u z hz
      exact linear_gap f e e' (ok _ (s ha)).2 (ok _ (s hz)).2 sm cap (c _ (s ha) _ (s hz))
    intro A s u
    apply separate (Far M D Y) (fun a => ∃ l, Line M D Y l a) u
    · exact fun _ t => far_count f ((c.sub s).sub t)
    exact fun _ t => lines_count f small ((c.sub s).sub t) (fun _ z => rows _ (s (t z)))
  · apply le_trans (b:=10000000*cost Y V) _ (by linarith only [pc])
    apply row_count f c rows
    intro a ha b hb
    obtain ⟨g,r,L,b',e⟩ := rows a ha
    obtain ⟨_,s,L',b'',e'⟩ := rows b hb
    have w : (r:ℝ) ≤ 512*Y := by
      apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le f.yp) 2)
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge small) (Nat.cast_nonneg (α:=ℝ) r),
        gap_real e g,f.high]
    linarith only [w,f.yp,(entry_bounds e).1,(entry_bounds e').2.1]

end Erdos470.Profile

#print axioms Erdos470.Profile.single_exponent
