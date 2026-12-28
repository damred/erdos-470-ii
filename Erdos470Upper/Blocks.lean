/-
Erdős 470(ii). Two prime savings on dyadic blocks and reduction to the curved region.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.Progressions

@[expose] public section

set_option exponentiation.threshold 1024

namespace Erdos470.Upper
open Finset

variable {M p q l J r L b U H A B : ℕ}

/-- On H ≤ J < 2H we use A = lH and B = floor(8M/(Hl²)). -/
structure Box (M l A B p q r L b : ℕ) : Prop extends Entry M p q r L b where
  lower : M ≤ 3*l*r
  cap : L < 2*A
  left : M ≤ l*r+L+B
  right : l*r+L ≤ M+B

lemma Long.box (a : Long M p q r L b l J U) (low : H ≤ J) (hi : J < 2*H) (hp : 0 < H) :
    Box M l (l*H) (8*M/(H*l^2)) p q r L b := by
  have cap := a.right.trans_le (Nat.mul_le_mul_right l (show J+1 ≤ 2*H from hi))
  rw [mul_assoc,mul_comm H l] at cap
  have lp := a.lp
  have e : M-U+(U-M) ≤ 8*M/(H*l^2) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low)).trans a.size
  have u := a.coord
  exact ⟨a.toEntry,a.lower,cap,by omega,by omega⟩

lemma Box.limits (a : Box M l A B p q r L b) :
    l*r ≤ M+B ∧ M ≤ l*r+2*A+B := by
  have := a.left
  have := a.right
  have := a.cap
  omega

lemma Box.spread {q' L' b' : ℕ} (a : Box M l A B p q r L b)
    (a' : Box M l A B p q' r L' b') :
    L ≤ L'+2*min A B := by
  have := a.cap
  have := a.right
  have := a'.left
  omega

lemma Box.intercept {q' L' b' : ℕ} (a : Box M l A B p q r L b)
    (a' : Box M l A B p q' r L' b') (lp : 0 < l) (budget : l*A*B ≤ 8*M) :
    q+(l+1)*L ≤ q'+(l+1)*L'+145 := by
  have cmp : (2*A+B)*(2*min A B) ≤ 144*r := by
    have d : A*B ≤ 24*r := by
      apply le_of_mul_le_mul_left _ lp
      rw [← mul_assoc]
      exact budget.trans ((Nat.mul_le_mul_left 8 a.lower).trans_eq (by ring))
    calc
      _ = 4*(A*min A B)+2*(B*min A B) := by ring
      _ ≤ 4*(A*B)+2*(B*A) := by gcongr <;> simp
      _ ≤ _ := by rw [mul_comm B A]; omega
  have e : l*r*L + M*L' ≤ l*r*L' + M*L + 144*r := by
    obtain ⟨le,ge⟩ := a.limits
    rcases le_total L' L with h|h
    · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
      have bound : d ≤ 2*min A B := by have := a.spread a'; omega
      have c := (Nat.mul_le_mul (show B ≤ 2*A+B by omega) bound).trans cmp
      have t := Nat.mul_le_mul_right d le
      rw [e,mul_add,mul_add M L' d]
      rw [add_mul] at t
      omega
    · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
      have bound : d ≤ 2*min A B := by have := a'.spread a; omega
      have c := (Nat.mul_le_mul_left (2*A+B) bound).trans cmp
      have t := Nat.mul_le_mul_right d ge
      rw [e,mul_add,mul_add]
      rw [add_mul,add_mul] at t
      rw [add_mul] at c
      omega
  apply le_of_mul_le_mul_left _ a.pos
  have h := a.eq
  have h' := a'.eq
  have gap := a.gap
  have br := a'.br
  rw [gap] at h h'
  nlinarith only [e,h,h',br,a.bp]


end Erdos470.Upper

#print axioms Erdos470.Upper.Box.intercept

/-! ## Two prime savings when the run length is large -/

namespace Erdos470.Upper
open Finset

variable {M l A B m p r I : ℕ}

lemma along_line {S : Finset (ℕ × ℕ)} (large : 8 ≤ m) (z : 8^m ≤ M)
    (room : (8^m)^4 ≤ min A B)
    (ok : ∀ a ∈ S, a.1 = p ∧ ∃ L b, Box M l A B p a.2 r L b ∧ a.2+(l+1)*L = I) :
    (S.card:ℝ) ≤ loss l*(24*(3*((min A B:ℕ):ℝ))/m) := by
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha,minq⟩ := S.exists_min_image Prod.snd ne
    obtain ⟨_,L,b,h,eq⟩ := ok a ha
    let N := 3*min A B
    let T := (range N).filter (fun i => (a.2+(l+1)*i).Prime ∧ 8^m < a.2+(l+1)*i)
    have c : S.card ≤ T.card := by
      apply unique_label _ (fun x i => x.1 = p ∧ a.2+(l+1)*i = x.2)
      · intro x hx
        obtain ⟨e,L',b',h',eq'⟩ := ok x hx
        have lo := minq x hx
        have le : L' ≤ L := by
          apply le_of_mul_le_mul_left _ (show 0 < l+1 by omega)
          omega
        have id : a.2+(l+1)*(L-L') = x.2 := by
          rw [Nat.mul_sub]
          omega
        have d := h.spread h'
        have pos : 0 < min A B := lt_of_lt_of_le (by positivity) room
        refine ⟨L-L',mem_filter.mpr ⟨mem_range.mpr (by unfold N; omega),?_⟩,e,id⟩
        rw [id]
        have := h'.gap
        have := h'.lt
        exact ⟨h'.prime',by omega⟩
      rintro i _ x y ⟨e,hx⟩ ⟨e',hy⟩
      exact Prod.ext (e.trans e'.symm) (hx.symm.trans hy)
    have g := progression (S:=T) (a:=a.2) (b:=l+1) (N:=N) (by omega) large
      (by unfold N; omega) (by
        intro i hi
        obtain ⟨r,h⟩ := mem_filter.mp hi
        exact ⟨mem_range.mp r,h⟩)
    unfold N at g
    rw [Nat.cast_mul,Nat.cast_ofNat] at g
    exact (Nat.cast_le.mpr c).trans g
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    unfold loss
    positivity

lemma second_prime {S : Finset (ℕ × ℕ)} (large : 8 ≤ m) (z : 8^m ≤ M)
    (room : (8^m)^4 ≤ min A B) (lp : 0 < l) (budget : l*A*B ≤ 8*M)
    (ok : ∀ a ∈ S, a.1 = p ∧ ∃ r L b, Box M l A B p a.2 r L b) :
    (S.card:ℝ) ≤ 291*(loss l*(24*(3*((min A B:ℕ):ℝ))/m)) := by
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨_,r,L,b,h⟩ := ok a ha
    let u := a.2+(l+1)*L
    let T := Icc (u-145) (u+145)
    let R (x : ℕ × ℕ) (I : ℕ) := x.1 = p ∧ ∃ L b, Box M l A B p x.2 r L b ∧ x.2+(l+1)*L = I
    calc
      _ ≤ ∑ _i ∈ T, loss l*(24*(3*((min A B:ℕ):ℝ))/m) := by
        apply by_labels _ R
        · intro x hx
          obtain ⟨e,r',L',b',h'⟩ := ok x hx
          have re : r = r' := Nat.add_left_cancel (h.gap.symm.trans h'.gap)
          subst r'
          have lo := h.intercept h' lp budget
          have hi := h'.intercept h lp budget
          exact ⟨x.2+(l+1)*L',mem_Icc.mpr ⟨by unfold u; omega,hi⟩,e,L',b',h',rfl⟩
        exact fun _ _ _ hT => along_line large z room hT
      _ ≤ _ := by
        have c : T.card ≤ 291 := by unfold T; rw [Nat.card_Icc]; omega
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by unfold loss; positivity)
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    unfold loss
    positivity

/-- Sieve the first prime and then count its partners. -/
lemma double_box {S : Finset (ℕ × ℕ)} (large : 8 ≤ m) (z : 8^m ≤ M)
    (room : (8^m)^4 ≤ min A B) (wide : l*(8^m)^4 ≤ A)
    (lp : 0 < l) (budget : l*A*B ≤ 8*M)
    (ok : ∀ a ∈ S, ∃ r L b, Box M l A B a.1 a.2 r L b) :
    (S.card:ℝ) ≤ 24136704*M/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have pl : (0:ℝ) < l := by exact_mod_cast lp
  have nn : 0 ≤ loss l := (by unfold loss; positivity)
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha,low⟩ := S.exists_min_image Prod.fst ne
    obtain ⟨r,L,b,h⟩ := ok a ha
    let N := 3*(A+B)/l
    have la : l ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (8^m)^4)).trans wide
    have rb : (8^m)^4 ≤ N := by
      unfold N
      rw [Nat.le_div_iff_mul_le lp,mul_comm]
      omega
    let T := primeBox a.1 N m
    have cover : ∀ x ∈ S, ∃ p ∈ T, x.1 = p ∧ ∃ r L b, Box M l A B p x.2 r L b := by
      intro x hx
      obtain ⟨r',L',b',h'⟩ := ok x hx
      have g := h.limits.2
      have g' := h'.limits.1
      have lt : x.1-a.1+1 ≤ N := by
        apply (Nat.le_div_iff_mul_le lp).mpr
        rw [mul_comm,mul_add,mul_one,Nat.mul_sub,h.gap,h'.gap,mul_add,mul_add]
        omega
      have gt : 8^m < x.1 := by rw [h'.gap]; exact z.trans_lt (Nat.lt_add_of_pos_right h'.pos)
      exact ⟨x.1,in_box h'.prime gt (low x hx) (by omega),rfl,r',L',b',h'⟩
    let f := 291*(loss l*(24*(3*((min A B:ℕ):ℝ))/m))
    have fp : 0 ≤ f := by unfold f; positivity
    have nt : (N:ℝ) ≤ 3*((A:ℝ)+B)/l := by
      have c : (N:ℝ) ≤ ((3*(A+B):ℕ):ℝ)/l := Nat.cast_div_le
      push_cast at c
      exact c
    have area : (l:ℝ)*((A:ℝ)+B)*((min A B:ℕ):ℝ) ≤ 16*M := by
      have g : l*(A+B)*min A B ≤ 16*M := by
        have u := Nat.mul_le_mul_left (l*A) (min_le_right A B)
        have v := Nat.mul_le_mul_left (l*B) (min_le_left A B)
        rw [mul_right_comm l B A] at v
        rw [mul_add,add_mul]
        omega
      exact_mod_cast g
    calc
      _ ≤ ∑ _p ∈ T, f := by
        apply by_labels _ (fun x p => x.1 = p ∧ ∃ r L b, Box M l A B p x.2 r L b) _ cover
        exact fun _ _ _ hT => second_prime large z room lp budget hT
      _ ≤ 24*N/(m:ℝ)*f := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (box_count _ _ _ large rb) fp
      _ ≤ 24*(3*((A:ℝ)+B)/l)/(m:ℝ)*f := by gcongr
      _ = 1508544*((l:ℝ)*((A:ℝ)+B)*((min A B:ℕ):ℝ))/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by
        unfold f
        field_simp
        ring
      _ ≤ 1508544*(16*(M:ℝ))/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by gcongr
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

end Erdos470.Upper

#print axioms Erdos470.Upper.double_box

/-! ## Separate small and large dyadic run lengths -/

namespace Erdos470.Upper
open Finset

/-- Only the curved region requires an estimate for a floor. The interval
length N is large, and L is fixed as the first prime varies. -/
def Curves (C : ℝ) : Prop :=
  ∀ (m M L N : ℕ) (S : Finset (ℕ × ℕ)),
    8 ≤ m → (8^m)^1000 ≤ M → L ≤ (8^m)^8 → M ≤ (8^m)^12*N →
    (∀ a ∈ S, ∃ r b, Entry M a.1 a.2 r L b ∧ M ≤ 3*8^m*r) →
    (∀ a ∈ S, ∀ b ∈ S, b.1 < a.1+N) →
    (S.card:ℝ) ≤ C*N/(m:ℝ)^2

variable {m M H l A B : ℕ} {C : ℝ}

lemma band_budget (l M H : ℕ) : l*(l*H)*(8*M/(H*l^2)) ≤ 8*M := by
  rw [show l*(l*H) = H*l^2 by ring,mul_comm]
  exact Nat.div_mul_le_self _ _

lemma large_block {S : Finset (ℕ × ℕ)} (large : 8 ≤ m) (z : 8^m ≤ M)
    (lp : 0 < l) (small : l^4 ≤ M) (wide : 2*(8^m)^4 ≤ H)
    (ok : ∀ a ∈ S, ∃ r L b J U, Long M a.1 a.2 r L b l J U ∧ H ≤ J ∧ J < 2*H) :
    (S.card:ℝ) ≤ 24136704*M/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by
  have hp : 0 < H := by
    have : 0 < (8^m)^4 := by positivity
    omega
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨r,L,b,J,U,a,lo,hi⟩ := ok x hx
    have le : (8^m)^4 ≤ 8*M/(H*l^2) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have bound := a.square small
      have t : 2*((8^m)^4*(H*l^2)) ≤ 16*M := by
        calc
          _ = 2*(8^m)^4*H*l^2 := by ring
          _ ≤ J*J*l^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (wide.trans lo) lo)
          _ ≤ _ := by rwa [← sq]
      omega
    apply double_box large z (A:=l*H) (B:=8*M/(H*l^2)) (le_min
      (le_trans (by omega : (8^m)^4 ≤ H) (Nat.le_mul_of_pos_left H lp)) le)
      (Nat.mul_le_mul_left _ (by omega)) lp (band_budget l M H)
    intro x hx
    obtain ⟨r,L,b,J,U,a,lo,hi⟩ := ok x hx
    exact ⟨r,L,b,a.box lo hi hp⟩
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    unfold loss
    positivity

lemma small_box {S : Finset (ℕ × ℕ)} (curves : Curves C) (cp : 0 ≤ C)
    (large : 8 ≤ m) (big : (8^m)^1000 ≤ M)
    (lp : 0 < l) (small : l ≤ 8^m)
    (cap : 2*A ≤ (8^m)^8) (ab : A ≤ B) (wide : l ≤ B)
    (len : M ≤ (8^m)^12*(5*B/l)) (budget : l*A*B ≤ 8*M)
    (ok : ∀ x ∈ S, ∃ r L b, Box M l A B x.1 x.2 r L b) :
    (S.card:ℝ) ≤ (80*C)*M/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by
  let N := 5*B/l
  calc
    _ ≤ ∑ _L ∈ range (2*A), C*N/(m:ℝ)^2 := by
      apply by_labels _ (fun x L => ∃ r b, Box M l A B x.1 x.2 r L b)
      · intro x hx
        obtain ⟨r,L,b,a⟩ := ok x hx
        exact ⟨L,mem_range.mpr a.cap,r,b,a⟩
      intro L hL T hT
      apply curves m M L N T large big ((mem_range.mp hL).le.trans cap) len
      · intro x hx
        obtain ⟨r,b,a⟩ := hT x hx
        exact ⟨r,b,a.toEntry,a.lower.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))⟩
      · intro x hx y hy
        obtain ⟨r,b,a⟩ := hT x hx
        obtain ⟨r',b',a'⟩ := hT y hy
        have lo := a.limits.2
        have hi := a'.limits.1
        have u : r'-r+1 ≤ 5*B/l := by
          rw [Nat.le_div_iff_mul_le lp,mul_comm,mul_add,mul_one,Nat.mul_sub]
          omega
        unfold N
        rw [a.gap,a'.gap]
        omega
    _ ≤ 2*(A:ℝ)*(C*(5*B/l)/(m:ℝ)^2) := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat]
      have h : (N:ℝ) ≤ ((5*B:ℕ):ℝ)/l := Nat.cast_div_le
      push_cast at h
      gcongr
    _ = 10*C*((l:ℝ)*A*B)/(m:ℝ)^2*(1/(l:ℝ)^2) := by
      have ll : (0:ℝ) < l := by exact_mod_cast lp
      have mm : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
      field_simp
      ring
    _ ≤ 10*C*(8*M)/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by
      have le : (l:ℝ)*A*B ≤ 8*M := by exact_mod_cast budget
      have u := le_mul_of_one_le_left (show 0 ≤ 1/(l:ℝ)^2 by positivity) (loss_pos l)
      gcongr
    _ = _ := by ring

lemma narrow_params {Y : ℕ} (y : 2 ≤ Y) (big : Y^1000 ≤ M) (lp : 0 < l)
    (small : l ≤ Y) (hp : 0 < H) (narrow : H < 2*Y^4)
    (e : B = 8*M/(H*l^2)) :
    2*(l*H) ≤ Y^8 ∧ l*H ≤ B ∧ l ≤ B ∧ M ≤ Y^12*(5*B/l) := by
  have yp : 0 < Y := by omega
  have h : H ≤ Y^5 := narrow.le.trans (by rw [pow_succ' Y 4]; exact Nat.mul_le_mul_right _ y)
  have a : l*H ≤ Y^6 := by rw [pow_succ' Y 5]; exact Nat.mul_le_mul small h
  have d : H*l^2 ≤ Y^7 := by
    rw [show 7=5+2 by decide,pow_add]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left small _)
  have low : Y^6 ≤ B := by
    rw [e,Nat.le_div_iff_mul_le (by positivity)]
    calc
      _ ≤ Y^6*Y^7 := Nat.mul_le_mul_left _ d
      _ = Y^13 := (pow_add _ _ _).symm
      _ ≤ Y^1000 := Nat.pow_le_pow_right yp (by decide)
      _ ≤ _ := by omega
  have ub := (Nat.le_mul_of_pos_right _ hp).trans (a.trans low)
  refine ⟨?_,a.trans low,ub,?_⟩
  · rw [show 8=2+6 by decide,pow_add]
    exact Nat.mul_le_mul (y.trans (Nat.le_self_pow (by decide) _)) a
  let N := 5*B/l
  have t : 8*M < (B+1)*(H*l^2) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have u : 5*B < (N+1)*l := (Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
  have nb : B ≤ l*N := by rw [add_mul,one_mul,mul_comm N] at u; omega
  have mb : M ≤ B*(H*l^2) := by
    have := Nat.mul_le_mul_right (H*l^2) (show 1 ≤ B by omega)
    rw [one_mul] at this
    rw [add_mul,one_mul] at t
    omega
  calc
    _ ≤ (l*N)*Y^7 := mb.trans (Nat.mul_le_mul nb d)
    _ = l*Y^7*N := by ring
    _ ≤ Y*Y^7*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)
    _ ≤ Y^12*N := by
      rw [← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right yp (by decide))

lemma dyadic_block {S : Finset (ℕ × ℕ)} (curves : Curves C) (cp : 0 ≤ C)
    (large : 8 ≤ m) (big : (8^m)^1000 ≤ M)
    (lp : 0 < l) (small : l ≤ 8^m) (hp : 0 < H)
    (ok : ∀ a ∈ S, ∃ r L b J U, Long M a.1 a.2 r L b l J U ∧ H ≤ J ∧ J < 2*H) :
    (S.card:ℝ) ≤ (24136704+80*C)*M/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by
  have yp : 0 < 8^m := by positivity
  have sn : 0 ≤ loss l := (by unfold loss; positivity)
  have z : 8^m ≤ M := (Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans big
  by_cases wide : 2*(8^m)^4 ≤ H
  · have s : l^4 ≤ M := (Nat.pow_le_pow_left small _).trans
      ((Nat.pow_le_pow_right yp (by decide : 4 ≤ 1000)).trans big)
    apply (large_block large z lp s wide ok).trans
    have : (24136704:ℝ) ≤ 24136704+80*C := le_add_of_nonneg_right (by positivity)
    gcongr
  · have y : 2 ≤ 8^m := by
      have := Nat.pow_le_pow_right (by decide : 0<8) (show 1 ≤ m by omega)
      omega
    obtain ⟨cap,ab,w,len⟩ := narrow_params y big lp small hp (lt_of_not_ge wide) rfl
    have narrow : ∀ x ∈ S, ∃ r L b, Box M l (l*H) (8*M/(H*l^2)) x.1 x.2 r L b := by
      intro x hx
      obtain ⟨r,L,b,J,U,a,lo,hi⟩ := ok x hx
      exact ⟨r,L,b,a.box lo hi hp⟩
    apply (small_box curves cp large big lp small cap ab w len (band_budget l M H) narrow).trans
    have : 80*C ≤ 24136704+80*C := by linarith
    gcongr

end Erdos470.Upper

#print axioms Erdos470.Upper.large_block
#print axioms Erdos470.Upper.dyadic_block

/-! ## The summation of the two-prime bounds -/

namespace Erdos470.Upper
open Finset

variable {m M k l : ℕ} {C : ℝ}

lemma step_total {S : Finset (ℕ × ℕ)} (curves : Curves C) (cp : 0 ≤ C)
    (large : 8 ≤ m) (big : (8^m)^1000 ≤ M) (ub : M ≤ 2^(k+1))
    (lp : 0 < l) (small : l ≤ 8^m) (ok : ∀ a ∈ S, AtStep M l a) :
    (S.card:ℝ) ≤ ((k:ℝ)+1)*((24136704+80*C)*M/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2))) := by
  let R (x : ℕ × ℕ) (j : ℕ) := ∃ r L b J U, Long M x.1 x.2 r L b l J U ∧
    2^j ≤ J ∧ J < 2*2^j
  calc
    _ ≤ ∑ _j ∈ range (k+1), (24136704+80*C)*M/(m:ℝ)^2*(loss l*(1/(l:ℝ)^2)) := by
      apply by_labels _ R
      · intro x hx
        obtain ⟨r,L,b,J,U,a⟩ := ok x hx
        obtain ⟨j,lo,hi⟩ := exists_nat_pow_near a.jp (by decide : (1:ℕ) < 2)
        have u : j < k+1 := by
          by_contra! h
          exact (lo.trans_lt ((a.jr.trans a.small).trans_le ub)).not_ge
            (Nat.pow_le_pow_right (by decide) h)
        rw [pow_succ'] at hi
        exact ⟨j,mem_range.mpr u,r,L,b,J,U,a,lo,hi⟩
      intro j _ T h
      exact dyadic_block curves cp large big lp small (H:=2^j) (by positivity) h
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]

lemma long_total {S : Finset (ℕ × ℕ)} (curves : Curves C) (cp : 0 ≤ C)
    (large : 8 ≤ m) (big : (8^m)^1000 ≤ M) (ub : M ≤ 2^(k+1))
    (ok : ∀ a ∈ S, Many M a) :
    (S.card:ℝ) ≤ (16*(24136704+80*C)+16)*M*((k:ℝ)+2)/(m:ℝ)^2 := by
  let z := 8^m
  have zp : 0 < z := by unfold z; positivity
  have zm : z ≤ M := (Nat.le_self_pow (by decide : 1000 ≠ 0) _).trans big
  have mp : 0 < m := by omega
  have zz : m^2 ≤ z := by
    have le : m ≤ 2^m := (Nat.lt_two_pow_self (n:=m)).le
    calc
      _ ≤ (2^m)^2 := Nat.pow_le_pow_left le _
      _ = (2^2)^m := by rw [← pow_mul,mul_comm,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (by decide : 2^2 ≤ 8) _
  let f := (24136704+80*C)*(M:ℝ)/(m:ℝ)^2
  have fp : 0 ≤ f := by unfold f; positivity
  let A (x : ℕ × ℕ) := ∃ l ∈ Icc 1 z, AtStep M l x
  let B (x : ℕ × ℕ) := ∃ l ∈ Ioc z (2*M), AtStep M l x
  calc
    _ ≤ ((k:ℝ)+2)*(f*16) + (16*M*((k:ℝ)+2))*(1/(m:ℝ)^2) := by
      apply split_cost A B
      · intro x hx
        obtain ⟨r,L,b,l,J,U,h⟩ := ok x hx
        have u := (Nat.le_mul_of_pos_right _ h.pos).trans h.bound
        rcases le_or_gt l z with t|t
        · exact .inl ⟨l,mem_Icc.mpr ⟨h.lp,t⟩,r,L,b,J,U,h⟩
        · exact .inr ⟨l,mem_Ioc.mpr ⟨t,u⟩,r,L,b,J,U,h⟩
      · intro T h
        calc
          _ ≤ ∑ l ∈ Icc 1 z, ((k:ℝ)+1)*(f*(loss l*(1/(l:ℝ)^2))) := by
            apply by_labels _ (fun x l => AtStep M l x) _ h
            exact fun l hl _ t => step_total curves cp large big ub (mem_Icc.mp hl).1 (mem_Icc.mp hl).2 t
          _ ≤ ((k:ℝ)+1)*(f*16) := by
            rw [← mul_sum,← mul_sum]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (loss_sum zp) fp)
              (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · intro T h
        calc
          _ ≤ ∑ l ∈ Ioc z (2*M), 16*M*((k:ℝ)+2)*(1/(l:ℝ)^2) := by
            apply by_labels _ (fun x l => AtStep M l x) _ h
            intro l _ U t
            have y := at_step ub t
            rwa [Nat.cast_succ,add_assoc,show (1:ℝ)+1 = 2 by norm_num] at y
          _ ≤ _ := by
            rw [← mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply (square_tail z (2*M) zp (by omega)).trans
            apply (sub_le_self _ (by positivity)).trans
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast zz)
    _ = _ := by unfold f; ring

theorem long_of_curves (curves : Curves C) (cp : 0 ≤ C) : LongEstimate := by
  let D := 16*(24136704+80*C)+16
  have dp : 0 ≤ D := by unfold D; positivity
  refine ⟨700000*24000 + D*2*4000^2,by positivity,?_⟩
  intro k S ok
  let m := k/3000
  by_cases large : 8 ≤ m
  · have big : (8^m)^1000 ≤ threshold k := by
      rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (by unfold m; omega)).trans (threshold_low k)
    have ub : threshold k ≤ 2^(k+1) := by have := threshold_eq k; omega
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
    have t : (k:ℝ)+2 ≤ 4000*m := by exact_mod_cast (show k+2 ≤ 4000*m by unfold m at *; omega)
    have t' : (k:ℝ)+1 ≤ 4000*m := by linarith
    have h : (S.card:ℝ) ≤ D*(threshold k)*((k:ℝ)+2)/(m:ℝ)^2 :=
      long_total curves cp large big ub ok
    calc
      _ ≤ D*(2*2^k:ℝ)*(4000*m)/(m:ℝ)^2*(4000*m) := by
        apply mul_le_mul _ t' (by positivity) (by positivity)
        apply h.trans
        have := threshold_high k
        gcongr
      _ = D*2*4000^2*2^k := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have t : (k:ℝ)+1 ≤ 24000 := by exact_mod_cast (show k+1 ≤ 24000 by unfold m at large; omega)
    calc
      _ ≤ 700000*2^k*(24000:ℝ) := mul_le_mul (long_uniform ok) t (by positivity) (by positivity)
      _ = 700000*24000*2^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

end Erdos470.Upper

#print axioms Erdos470.Upper.long_of_curves
