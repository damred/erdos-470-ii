/-
Erdős 470(ii). Localization at the critical exponent, both quotient ranges.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.Progressions

@[expose] public section

namespace Erdos470.Critical
open Finset Upper

/-- At exponent k, Y is comparable with 2^(k/3) and D with x/8^k.
The sieve parameter is m. -/
structure Scale (M D Y m : ℕ) : Prop where
  dp : 0 < D
  near : 128*D^2 ≤ Y
  low : Y^3 ≤ M
  high : M ≤ 8*Y^3
  large : 8 ≤ m
  room : (8^m)^4 ≤ Y

variable {M D Y m p q r L b l J U : ℕ}

lemma Scale.yp (a : Scale M D Y m) : 0 < Y := lt_of_lt_of_le (by positivity) a.room
lemma Scale.mp (a : Scale M D Y m) : 0 < M := lt_of_lt_of_le (pow_pos a.yp _) a.low

lemma Scale.z (a : Scale M D Y m) : 8^m ≤ M :=
  (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    (a.room.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans a.low))

/-- The only size information needed for a single prime pair. -/
structure Band (M D q : ℕ) : Prop where
  lo : M*D ≤ 16*q
  hi : q ≤ 8*M*D

/-- Uniform diameter for the products of any two pairs in one interval. -/
def Close (M D Y : ℕ) (x y : ℕ × ℕ) : Prop :=
  x.1*x.2 ≤ y.1*y.2+64*Y*M*D

lemma gap_bound (e : Entry M p q r L b) (h : Band M D q) : r*D ≤ 32*M := by
  have pm : p ≤ 2*M := by have := e.gap; have := e.small; omega
  have mp : 0 < M := e.pos.trans e.small
  have cost : r*q ≤ M*p := by have := e.eq; omega
  apply le_of_mul_le_mul_left _ mp
  calc
    _ = r*(M*D) := by ring
    _ ≤ r*(16*q) := Nat.mul_le_mul_left _ h.lo
    _ = 16*(r*q) := by ring
    _ ≤ 16*(M*(2*M)) := Nat.mul_le_mul_left _ (cost.trans (Nat.mul_le_mul_left _ pm))
    _ = _ := by ring

/-- Clear the denominators of the reciprocal curve at two input gaps.
The curvature controls all small L at once, even at the stationary point. -/
lemma curvature {s d : ℕ} (e : r+d = s) (sm : s ≤ M) :
    M^3*d^2 + M*(M+s)^2*r*s ≤ M*(M+r)^2*s*s := by
  have h := Nat.mul_le_mul_left (M*r*d) (Nat.pow_le_pow_left sm 2)
  subst s
  nlinarith only [h]

lemma small_gap {s p' q' L' b' : ℕ} (a : Scale M D Y m)
    (e : Entry M p q r L b) (e' : Entry M p' q' s L' b')
    (h : Band M D q) (h' : Band M D q') (cap : L ≤ Y)
    (close : p*q ≤ p'*q'+64*Y*M*D) (rs : r ≤ s) :
    (s-r)*D ≤ 16384*Y^2 := by
  let d := s-r
  have id : r+d = s := Nat.add_sub_of_le rs
  have low : M^3*d^2 + M*p'^2*r*s ≤ M*p^2*s*s := by
    rw [e.gap,e'.gap]
    exact curvature id e'.small.le
  have mp := a.mp
  have yp := a.yp
  have pm : p ≤ 2*M := by have := e.gap; have := e.small; omega
  have bp : b ≤ p := by have := e.br; have := e.gap; omega
  have rem : L*p^2+b*p ≤ 8*Y*M^2 := by
    calc
      _ ≤ Y*(2*M)^2+(2*M)*(2*M) := Nat.add_le_add
        (Nat.mul_le_mul cap (Nat.pow_le_pow_left pm _)) (Nat.mul_le_mul (bp.trans pm) pm)
      _ = (Y+1)*(4*M^2) := by ring
      _ ≤ 2*Y*(4*M^2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have cost : r*(64*Y*M*D) ≤ 2048*Y*M^2 := by
    calc
      _ = (r*D)*(64*Y*M) := by ring
      _ ≤ (32*M)*(64*Y*M) := Nat.mul_le_mul_right _ (gap_bound e h)
      _ = _ := by ring
  have major : M*p^2 ≤ r*(p'*q') + 2056*Y*M^2 := by
    have eq : M*p^2 = r*(p*q) + (L*p^2+b*p) := by
      rw [sq,← mul_assoc,e.eq]
      ring
    have t := Nat.mul_le_mul_left r close
    rw [mul_add] at t
    rw [eq]
    linarith only [rem,cost,t]
  have minor : s*(p'*q') ≤ M*p'^2 := by
    have t : s*q' ≤ M*p' := by have := e'.eq; omega
    nlinarith only [Nat.mul_le_mul_left p' t]
  have sqd : M^3*d^2 ≤ 2056*Y*M^2*s^2 := by
    have upper := Nat.mul_le_mul_right (s^2) major
    have lower := Nat.mul_le_mul_right (r*s) minor
    nlinarith only [low,upper,lower]
  have target : (d*D)^2 ≤ (16384*Y^2)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < M^3 by positivity)
    calc
      _ = M^3*d^2*D^2 := by ring
      _ ≤ 2056*Y*M^2*s^2*D^2 := Nat.mul_le_mul_right _ sqd
      _ = 2056*Y*M^2*(s*D)^2 := by ring
      _ ≤ 2056*Y*M^2*(32*M)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (gap_bound e' h') _)
      _ = 2105344*Y*M^3*M := by ring
      _ ≤ 2105344*Y*M^3*(8*Y^3) := Nat.mul_le_mul_left _ a.high
      _ ≤ _ := by
        have := Nat.zero_le (Y^4*M^3)
        nlinarith only [this]
  exact le_of_not_gt fun gt => (Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)).not_ge target

def Small (M D Y : ℕ) (x : ℕ × ℕ) : Prop :=
  Band M D x.2 ∧ ∃ r L b, Entry M x.1 x.2 r L b ∧ L ≤ Y

lemma small_span {x y : ℕ × ℕ} (a : Scale M D Y m)
    (u : Small M D Y x) (v : Small M D Y y) (c : Close M D Y x y) :
    D*y.1 ≤ D*x.1 + 2097152*Y^2 := by
  obtain ⟨h,r,L,b,e,cap⟩ := u
  obtain ⟨h',s,L',b',e',_⟩ := v
  by_cases le : r ≤ s
  · have t := small_gap a e e' h h' cap c le
    rw [mul_comm,Nat.mul_sub] at t
    rw [e.gap,e'.gap,mul_add,mul_add]
    omega
  · exact (Nat.mul_le_mul_left _ (by rw [e.gap,e'.gap]; omega)).trans (Nat.le_add_right _ _)

end Erdos470.Critical

/-! ## Large first quotients -/

namespace Erdos470.Critical
open Finset Upper

variable {M D Y m p q r L b l J U : ℕ}

lemma step_range (e : Long M p q r L b l J U) (h : Band M D q) :
    D ≤ 64*l ∧ l ≤ 9*D := by
  have pm : p ≤ 2*M := by have := e.gap; have := e.small; omega
  have mp : 0 < M := e.pos.trans e.small
  have lp := e.lp
  have rp := e.small
  have gap := e.gap
  have dp : 0 < D := by
    by_contra! h'
    have := h.hi
    rw [show D = 0 by omega,mul_zero] at this
    have := e.lt
    omega
  constructor
  · have u : q ≤ 2*(l*p) := by have := e.near; have := Nat.le_mul_of_pos_left p lp; omega
    apply le_of_mul_le_mul_left _ mp
    calc
      _ ≤ 16*q := h.lo
      _ ≤ 16*(2*(l*(2*M))) := Nat.mul_le_mul_left _ (u.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pm)))
      _ = _ := by ring
  obtain ⟨c,cp,cr,last⟩ := e.last
  have t : l*p ≤ q+r := by
    apply le_of_mul_le_mul_left _ e.jp
    rw [← mul_assoc,mul_add]
    have := Nat.le_mul_of_pos_left r e.jp
    have := e.br
    omega
  apply le_of_mul_le_mul_left _ mp
  calc
    _ ≤ l*p := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ q+r := t
    _ ≤ 8*M*D+M*D := Nat.add_le_add h.hi (rp.le.trans (Nat.le_mul_of_pos_right _ dp))
    _ = _ := by ring

/-- At fixed step both sides of l²r are close to lM. -/
lemma large_gap (a : Scale M D Y m) (e : Long M p q r L b l J U)
    (h : Band M D q) (large : Y < L) :
    l^2*r ≤ l*M+160*Y^2 ∧ l*M ≤ l^2*r+160*Y^2 := by
  have lp := e.lp
  have jp := e.jp
  have yp := a.yp
  have yl : l^2 ≤ Y := by
    have le := Nat.pow_le_pow_left (step_range e h).2 2
    exact le.trans (by nlinarith only [a.near,Nat.zero_le (D^2)])
  have small : l^4 ≤ M := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (Nat.pow_le_pow_left yl 2).trans
      ((Nat.pow_le_pow_right yp (by decide : 2 ≤ 3)).trans a.low)
  have hi : L ≤ 2*(J*l) := by
    have h' := e.right
    have := Nat.le_mul_of_pos_left l jp
    rw [add_mul,one_mul] at h'
    omega
  have pos : J*l*l ≤ 16*Y^2 := by
    have sqr : (J*l*l)^2 ≤ (16*Y^2)^2 := by
      calc
        _ = J^2*l^2*l^2 := by ring
        _ ≤ 16*M*Y := Nat.mul_le_mul (e.square small) yl
        _ ≤ 16*(8*Y^3)*Y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.high)
        _ ≤ _ := by nlinarith only [Nat.zero_le (Y^4)]
    exact le_of_not_gt fun t => (Nat.pow_lt_pow_left t (by decide : 2 ≠ 0)).not_ge sqr
  let v := M-U+(U-M)
  have bound : l*v ≤ 128*Y^2 := by
    apply le_of_mul_le_mul_left _ yp
    calc
      _ ≤ 2*(J*l)*(l*v) := Nat.mul_le_mul_right _ (large.le.trans hi)
      _ = 2*(J*l^2*v) := by ring
      _ ≤ 2*(8*M) := Nat.mul_le_mul_left _ e.size
      _ ≤ 2*(8*(8*Y^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.high)
      _ = _ := by ring
  have upper := Nat.mul_le_mul_left l (show U ≤ M+v by unfold v; omega)
  have lower := Nat.mul_le_mul_left l (show M ≤ U+v by unfold v; omega)
  rw [e.coord,mul_add,mul_add,← mul_assoc,← sq] at upper
  rw [e.coord,mul_add,mul_add,← mul_assoc,← sq] at lower
  have cap : l*L ≤ 32*Y^2 := by
    nlinarith only [Nat.mul_le_mul_left l hi,pos]
  omega

def Large (M D Y l : ℕ) (x : ℕ × ℕ) : Prop :=
  Band M D x.2 ∧ ∃ r L b J U, Long M x.1 x.2 r L b l J U ∧ Y < L

lemma large_span {x y : ℕ × ℕ} (a : Scale M D Y m)
    (u : Large M D Y l x) (v : Large M D Y l y) :
    D^2*y.1 ≤ D^2*x.1 + 2097152*Y^2 := by
  obtain ⟨h,r,L,b,J,U,e,t⟩ := u
  obtain ⟨h',s,L',b',J',U',e',t'⟩ := v
  obtain ⟨_,lo⟩ := large_gap a e h t
  obtain ⟨hi,_⟩ := large_gap a e' h' t'
  have step := Nat.pow_le_pow_left (step_range e h).1 2
  have le : l^2*(s-r) ≤ 320*Y^2 := by rw [Nat.mul_sub]; omega
  have d : D^2*(s-r) ≤ 2097152*Y^2 := by
    calc
      _ ≤ (64*l)^2*(s-r) := Nat.mul_le_mul_right _ step
      _ = 4096*(l^2*(s-r)) := by ring
      _ ≤ 4096*(320*Y^2) := Nat.mul_le_mul_left _ le
      _ ≤ _ := by omega
  rw [e.gap,e'.gap,mul_add,mul_add]
  rw [Nat.mul_sub] at d
  omega

lemma alternatives (a : Scale M D Y m) {k : ℕ} (eq : M+1 = 2^(k+1))
    (ok : Counting.ValidPair k (p,q)) (h : Band M D q) :
    Small M D Y (p,q) ∨ ∃ l ∈ Icc 1 (9*D), Large M D Y l (p,q) := by
  obtain ⟨r,E,run⟩ := necessary eq ok
  obtain ⟨L,b,⟨e,one⟩|⟨l,J,U,e⟩⟩ := run.classify
  · have le : L ≤ 8*D := by
      apply le_of_mul_le_mul_right _ a.mp
      calc
        _ ≤ L*p := Nat.mul_le_mul_left _ (by have := e.gap; omega)
        _ ≤ q := one.le
        _ ≤ 8*M*D := h.hi
        _ = _ := by ring
    have d := Nat.le_self_pow (by decide : 2 ≠ 0) D
    have := a.near
    exact .inl ⟨h,r,L,b,e,by omega⟩
  rcases le_or_gt L Y with t|t
  · exact .inl ⟨h,r,L,b,e.toEntry,t⟩
  · exact .inr ⟨l,mem_Icc.mpr ⟨e.lp,(step_range e h).2⟩,h,r,L,b,J,U,e,t⟩

end Erdos470.Critical
