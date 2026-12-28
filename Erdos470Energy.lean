/-
Erdős 470(ii). Reduction to one quantitative third Gowers energy bound.
SPDX-License-Identifier: Apache-2.0

Gain.prime_from_energy proves the weighted prime-sum estimate from the
energy estimate. Gain.variance_from_energy then bounds the local variance.
Gain.infinite needs the energy estimate only on a cofinal subsequence.

The hypothesis is ThirdEnergy n (n^300), an upper bound D^4/n^1500
for the sum of squared signed four-point correlations of the actual
smoothed weights. This module does not establish that input.
-/
module

public import Erdos470Rough

@[expose] public section

/-! ## Cutoffs and the exceptional range -/

namespace Local470.Gain
open Smooth Bilinear Sift Filter

noncomputable def y (n : ℕ) := 2^(third n-4*n)
noncomputable def Y (n : ℕ) := 2^(third n+2*n)
noncomputable def b (n : ℕ) := third n / 32
noncomputable def P (n : ℕ) := (n:ℝ)^300
noncomputable def Q (n : ℕ) := (n:ℝ)^40

/-- Keep the full exponent in the width, including its residue modulo three. -/
lemma exact_D {n : ℕ} (_a : 5≤n) : D n = 2^(k n+2-(third n+n)) := by
  have := third_bounds n
  unfold D X side Fold470.H m
  have e : 2^(k n+2) = 2^(k n+2-(third n+n)) * (2:ℕ)^(third n+n) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : third n+n ≤ k n+2)]
  rw [e]
  exact Nat.mul_div_cancel _ (by positivity)

/-- Exponential separation between the two lengths, uniformly throughout
the linear block. This is the width estimate used in both analytic routes. -/
lemma width_gap {n : ℕ} (a : 5≤n) : 2^n*side n ≤ D n := by
  have := third_bounds n
  rw [exact_D a,side,Fold470.H,m,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma span {n : ℕ} (_a : 5≤n) : Y n = y n * 2^(6*n) := by
  have := third_bounds n
  unfold Y y
  rw [← pow_add,show third n-4*n+6*n=third n+2*n by omega]

lemma room {n : ℕ} (a : 5≤n) : Y n*y n*Y n ≤ X n-2*D n := by
  have := third_bounds n
  have d : 2*D n ≤ 2^(k n) := by
    rw [exact_D a,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cut : Y n*y n*Y n ≤ 2^(k n) := by
    unfold Y y
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold X
  rw [pow_add (2:ℕ) (k n) 2]
  omega

lemma places {n : ℕ} (a : 5≤n) :
    1≤y n ∧ y n<Y n ∧ Y n ≤ Linear.level n ∧
    8≤b n ∧ (8^b n)^4≤y n ∧ (8^b n)^4*Y n≤D n := by
  have := third_bounds n
  have p : 0<y n := by unfold y; positivity
  have lt : y n < Y n := by
    rw [span a]
    exact lt_mul_of_one_lt_right p (one_lt_pow₀ (by decide) (by omega))
  refine ⟨p,lt,?_,by unfold b; omega,?_,?_⟩
  · unfold Y Linear.level Linear.gain side Fold470.H m
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold y b
    rw [show (8:ℕ)=2^3 by decide,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [exact_D a]
  unfold Y b
  rw [show (8:ℕ)=2^3 by decide,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Keep the dependence on b until the range of exponents is known. -/
lemma sparse_of_depth {n : ℕ} (a : 5≤n) {c : ℝ}
    (depth : 224 * 6 * 3456 * (n:ℝ) ≤ c * b n) :
    Real.log (X n)*((thin n (y n) (Y n)).card:ℝ) ≤ c * D n := by
  obtain ⟨p,l,_,enough,lower,len⟩ := places a
  have fit : Y n ≤ X n-2*D n :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (p.trans l.le) p)).trans (room a)
  have f := (Nat.le_self_pow (by decide : 4≠0) ((8:ℕ)^b n)).trans lower
  rw [span a] at fit len ⊢
  have bound : Real.log (X n) ≤ 224*(b n:ℝ) := by
    unfold X
    push_cast
    rw [Real.log_pow]
    have l2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply (mul_le_of_le_one_right (Nat.cast_nonneg _) l2).trans
    exact_mod_cast (show k n+2 ≤ 224*b n by have := third_bounds n; unfold b; omega)
  have bp : (0:ℝ) < b n := by exact_mod_cast (show 0 < b n by omega)
  apply (mul_le_mul bound (Rough.thin_bound a enough f lower (6*n) fit len)
    (Nat.cast_nonneg _) (by positivity)).trans
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right depth (Nat.cast_nonneg (α:=ℝ) (D n))]

/-- On the full range the weighted exceptional set costs a small fixed fraction. -/
lemma sparse {n : ℕ} (a : 5≤n) :
    Real.log (X n)*((thin n (y n) (Y n)).card:ℝ) ≤ (D n:ℝ)/2^34 := by
  rw [show (D n:ℝ)/2^34 = (1/2^34:ℝ)*D n by ring]
  apply sparse_of_depth a
  have low : 2^59*(n:ℝ) ≤ b n := by
    exact_mod_cast (show 2^59*n ≤ b n by have := third_bounds n; unfold b; omega)
  linarith only [low, Nat.cast_nonneg (α:=ℝ) n]

/-- On the polynomial block b ≥ n^10/64, so the exceptional contribution
also tends to zero. Retain the coefficient used in the original reduction. -/
lemma sparse_decay {n : ℕ} (a : 5≤n) (lo : 3*n^10 ≤ k n) :
    Real.log (X n)*((thin n (y n) (Y n)).card:ℝ) ≤
      (100000000/(n:ℝ)^7) * D n := by
  apply sparse_of_depth a
  have large : 5 ≤ (n:ℝ) := by exact_mod_cast a
  have np : 0 < (n:ℝ) := by linarith
  have low : (n:ℝ)^10 ≤ 64*b n := by
    have := third_bounds n
    exact_mod_cast (show n^10 ≤ 64*b n by unfold b; omega)
  have grow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) large 2)
    (show 0 ≤ (n:ℝ)^8 by positivity)
  field_simp
  linarith only [low,grow,show 0 ≤ (n:ℝ)^8 by positivity]

end Local470.Gain

/-! ## The polynomial loss and the exponential saving -/

namespace Local470.Gain
open Smooth Bilinear Sift Filter

lemma exponents {n : ℕ} (a : 1000≤n) :
    amplitude n ≤ (n:ℝ)^11 ∧ loss n ≤ (n:ℝ)^24 ∧
    Linear.L n ≤ (n:ℝ)^11 ∧ (bits n:ℝ)+1 ≤ (n:ℝ)^11 ∧
    0 ≤ Real.log (X n) ∧ Real.log (X n) ≤ (n:ℝ)^11 := by
  have l : (1000:ℝ)≤n := by exact_mod_cast a
  have p : (1:ℝ)≤n := by linarith
  have big := one_le_pow₀ (n:=10) p
  have t := mul_le_mul_of_nonneg_left l (by positivity : 0≤(n:ℝ)^10)
  have cap : (k n:ℝ) ≤ 6*(n:ℝ)^10 := by exact_mod_cast polynomial_cap a
  have size : 12*(n:ℝ)^10+12≤(n:ℝ)^11 := by rw [pow_succ _ 10]; linarith
  have amp : amplitude n ≤ (n:ℝ)^11 := by unfold amplitude; push_cast; linarith
  have cost : loss n ≤ (n:ℝ)^24 := by
    have e : (((k n+4:ℕ):ℝ)+1) ≤ (n:ℝ)^11 := by push_cast; linarith
    have q := pow_le_pow_left₀ (by positivity) e 2
    rw [← pow_mul] at q
    have g := one_le_pow₀ (n:=22) p
    have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l 2)
      (by positivity : 0≤(n:ℝ)^22)
    rw [← pow_add] at m
    norm_num only [show 11*2=22 by decide,show 22+2=24 by decide] at q m
    unfold loss
    linarith only [q,m,g]
  have x : 1≤(X n:ℝ) := by unfold X; push_cast; exact one_le_pow₀ (by norm_num)
  refine ⟨amp,cost,?_,?_,Real.log_nonneg x,?_⟩
  · unfold Linear.L
    push_cast
    linarith
  · unfold bits
    push_cast
    linarith
  unfold X
  push_cast
  rw [Real.log_pow]
  have le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_of_le_one_right (Nat.cast_nonneg _) le).trans
  push_cast
  linarith

lemma pay {n : ℕ} (a : 1000≤n) : 72000*Q n^4*overhead n ≤ P n := by
  obtain ⟨amp,cost,_⟩ := exponents a
  have l : (1000:ℝ)≤n := by exact_mod_cast a
  have p : (1:ℝ)≤n := by linarith
  have b : 0≤amplitude n := by unfold amplitude; positivity
  have s : 0≤loss n := by unfold loss; positivity
  have m : overhead n ≤ 10000*(n:ℝ)^68 := by
    unfold overhead
    apply le_trans (b:=12*(n:ℝ)^24*((n:ℝ)^11)^4+4*(6+2160*((n:ℝ)^11)^4))
    · gcongr
    have z := one_le_pow₀ (n:=68) p
    have g := pow_le_pow_right₀ p (by decide : 44≤68)
    linarith only [g,z]
  apply (mul_le_mul_of_nonneg_left m (by unfold Q; positivity)).trans
  unfold P Q
  apply le_trans (b:=(n:ℝ)^231)
  · rw [show (n:ℝ)^231 = (n:ℝ)^228*n^3 by ring]
    have big := pow_le_pow_left₀ (by norm_num) l 3
    linarith only [mul_le_mul_of_nonneg_left big (by positivity : 0≤(n:ℝ)^228),
      show 0≤(n:ℝ)^228 by positivity]
  exact pow_le_pow_right₀ p (by decide)

theorem power_gap : ∀ᶠ n : ℕ in atTop, 72000*(n:ℝ)^600 ≤ (11/10:ℝ)^n := by
  have z := (tendsto_pow_const_div_const_pow_of_one_lt 600
    (by norm_num : (1:ℝ)<11/10)).const_mul 72000
  rw [mul_zero] at z
  filter_upwards [z.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n small
  change 72000*((n:ℝ)^600/(11/10:ℝ)^n)<1 at small
  rw [← mul_div_assoc,div_lt_one (by positivity)] at small
  exact small.le

end Local470.Gain

/-! ## Verifying every scale hypothesis -/

namespace Local470.Gain
open Smooth Bilinear Sift Filter

structure Ready (n : ℕ) : Prop where
  age : 1000≤n
  gap : 72000*(n:ℝ)^600 ≤ (11/10:ℝ)^n

lemma eventually_ready : ∀ᶠ n in atTop, Ready n := by
  filter_upwards [eventually_ge_atTop 1000,power_gap] with n a b
  exact ⟨a,b⟩

namespace Ready
variable {n : ℕ} (u : Ready n)
include u

lemma a : 5≤n := le_trans (by decide) u.age
lemma one : (1:ℝ)≤n := by have := u.age; exact_mod_cast (show 1≤n by omega)
lemma np : 0<(n:ℝ) := zero_lt_one.trans_le u.one
lemma qp : 0<Q n := pow_pos u.np _
lemma pp : 20≤P n := by
  have t := pow_le_pow_right₀ u.one (by decide : 1≤300)
  rw [pow_one] at t
  exact le_trans (by exact_mod_cast (show 20≤n by have := u.age; omega)) t

lemma bound {i : ℕ} (e : i≤600) : 2*(n:ℝ)^i ≤ (2:ℝ)^n := by
  apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤11/10) (by norm_num : (11/10:ℝ)≤2) n)
  apply le_trans _ u.gap
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ u.one e) (by positivity) (by norm_num)

lemma tail : 72000*Q n^4 ≤ (11/10:ℝ)^n := by
  unfold Q
  rw [← pow_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.one
    (by decide : 40*4≤600)) (by norm_num)) u.gap

lemma pay_mean : Q n^8≤P n^5 := by
  unfold Q P
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ u.one (by decide)

lemma q_gain : Q n ≤ Linear.gain n := by
  have g : (2:ℝ)^n ≤ Linear.gain n := by
    unfold Linear.gain
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 40) (by norm_num : (1:ℝ)≤2)).trans
    ((u.bound (by decide : 40≤600)).trans g)

lemma q_side : Q n ≤ side n := by
  obtain ⟨_,l,_⟩ := Linear.admissible u.a
  have g : Linear.gain n ≤ side n :=
    (Nat.le_self_pow (by decide : 13≠0) _).trans l
  exact u.q_gain.trans (by exact_mod_cast g)

lemma q_width : (side n:ℝ)*Q n≤D n := by
  obtain ⟨_,_,l,_⟩ := Linear.admissible u.a
  have g := (Nat.mul_le_mul_left (side n)
    (Nat.le_self_pow (by decide : 19≠0) (Linear.gain n))).trans l
  exact (mul_le_mul_of_nonneg_left u.q_gain (by positivity : 0≤(side n:ℝ))).trans
    (by exact_mod_cast g)

lemma cutoff : 2*P n*(side n:ℝ) ≤ Y n := by
  have e : Y n=2^n*side n := by
    unfold Y side Fold470.H m
    rw [← pow_add,show n+(third n+n)=third n+2*n by omega]
  rw [e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (u.bound (by decide : 300≤600)) (Nat.cast_nonneg _)

lemma square : P n^2*(2*X n) ≤ (D n:ℝ)^2 := by
  have h := width_gap u.a
  have g : 2*P n^2≤(2:ℝ)^n := by
    unfold P
    rw [← pow_mul]
    exact u.bound (by decide)
  rw [(dyadic u.a).2.2.1,show P n^2*(2*((D n:ℝ)*side n)) =
    2*P n^2*side n*(D n:ℝ) by ring,sq (D n:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (side n))).trans (by exact_mod_cast h)

end Ready
end Local470.Gain

/-! ## The normalized error terms -/

namespace Local470.Gain.Ready
open Smooth Bilinear Sift
variable {n : ℕ} (u : Ready n)
include u

lemma edge : edgeCost n ≤ 6*(D n:ℝ)*(n:ℝ)^11/Q n := by
  obtain ⟨amp,_,_,_,ln,l⟩ := exponents u.age
  have hp := u.qp
  have dp : 0<(D n:ℝ) := by exact_mod_cast (Mean.scale_basic u.a).1
  have sp := hp.trans_le u.q_side
  have e := (dyadic u.a).2.2.1
  have first : (2*(D n:ℝ))*(2*(D n:ℝ)/X n*amplitude n) ≤ 4*D n*(n:ℝ)^11/Q n := by
    rw [e]
    calc
      _ = 4*D n*amplitude n/(side n:ℝ) := by field_simp; ring
      _ ≤ _ := div_le_div₀ (by positivity) (by gcongr) hp u.q_side
  have last : Real.log (X n)*(2*side n) ≤ 2*D n*(n:ℝ)^11/Q n := by
    apply (mul_le_mul_of_nonneg_right l (by positivity : 0≤2*(side n:ℝ))).trans
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left u.q_width (by positivity : 0≤(n:ℝ)^11)]
  exact (add_le_add first last).trans_eq (by ring)

lemma sieve : sieveCost n (Q n) ≤ 27*D n*(n:ℝ)^22/Q n := by
  obtain ⟨_,_,l,b,_⟩ := exponents u.age
  have qp := u.qp
  have gp := qp.trans_le u.q_gain
  have h : (14:ℝ)/Linear.gain n + 9/Q n ≤ 23/Q n := by
    rw [show (23:ℝ)=14+9 by norm_num,add_div]
    exact add_le_add (div_le_div_of_nonneg_left (by norm_num) qp u.q_gain) le_rfl
  have small : linearCost n (Q n) ≤ 23*D n*(n:ℝ)^22/Q n := by
    unfold linearCost
    have g := l.trans (pow_le_pow_right₀ u.one (by decide : 11≤22))
    apply le_trans (b:=(D n:ℝ)*(n:ℝ)^22*(23/Q n))
    · have h' : 0≤Linear.L n := by unfold Linear.L; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)) h
        (by positivity) (by positivity)
    exact le_of_eq (by ring)
  have b' : (bits n:ℝ) ≤ (n:ℝ)^11 := by linarith
  have big : blockCost n ((D n:ℝ)/Q n) ≤ 2*D n*(n:ℝ)^22/Q n := by
    unfold blockCost
    apply le_trans (b:=(n:ℝ)^11*(2*((n:ℝ)^11*((D n:ℝ)/Q n))))
    · gcongr
    exact le_of_eq (by ring)
  exact (add_le_add small (mul_le_mul_of_nonneg_left big (by norm_num :
    (0:ℝ)≤2))).trans_eq (by ring)

lemma combined_of_sparse {C : ℝ}
    (exceptional : Real.log (X n)*((thin n (y n) (Y n)).card:ℝ) ≤ C) :
    Real.log (X n)*(sieveCost n (Q n)+((thin n (y n) (Y n)).card:ℝ))+edgeCost n ≤
      C + 33*D n/(n:ℝ)^7 := by
  obtain ⟨_,_,_,_,p,l⟩ := exponents u.age
  have n0 := u.np
  have sp : sieveCost n (Q n) ≤ 27*D n/(n:ℝ)^18 := by
    apply u.sieve.trans_eq
    unfold Q
    field_simp
  have u1 : edgeCost n ≤ 6*D n/(n:ℝ)^7 := by
    apply u.edge.trans
    unfold Q
    calc
      _ = 6*D n/(n:ℝ)^29 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ u.one (by decide))
  rw [mul_add]
  have t := (mul_le_mul_of_nonneg_left sp p).trans (mul_le_mul_of_nonneg_right l (by positivity))
  apply (add_le_add (add_le_add t exceptional) u1).trans_eq
  field_simp
  ring

lemma combined :
    Real.log (X n)*(sieveCost n (Q n)+((thin n (y n) (Y n)).card:ℝ))+edgeCost n ≤
      (D n:ℝ)/2^34 + 33*D n/(n:ℝ)^7 :=
  u.combined_of_sparse (sparse u.a)

end Local470.Gain.Ready

/-! ## From the third Gowers energy to primitive weird numbers -/

namespace Local470.Gain
open Smooth Bilinear Sift Filter

lemma mean_bound {n : ℕ} (u : Ready n) (input : ThirdEnergy n (P n)) :
    |meanSum n| ≤ 11*D n/(n:ℝ)^7 := by
  have np := u.np
  have p := u.pp
  have tot := Linear.mean_saving u.a (by linarith : 0<P n) u.qp u.pay_mean input
  have one : |Mean.total n| ≤ 9*D n/(n:ℝ)^7 :=
    tot.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ u.one (by decide : 7≤40)))
  have two : |meanSum n-Mean.total n| ≤ 2*D n/(n:ℝ)^7 := by
    apply (Mean.compared u.a).trans
    apply (mul_le_mul_of_nonneg_left (exponents u.age).1 (by positivity :
      0≤2*(side n:ℝ))).trans
    have e : (side n:ℝ)*(n:ℝ)^18 ≤ D n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.one (by decide : 18≤40))
        (Nat.cast_nonneg _)).trans u.q_width
    rw [le_div_iff₀ (by positivity)]
    linarith only [e]
  have z := abs_sub_le (meanSum n) (Mean.total n) 0
  rw [sub_zero,sub_zero] at z
  exact (z.trans (add_le_add two one)).trans_eq (by ring)

/-- No independent bound on the weighted prime sum is assumed here. -/
theorem prime_from_energy : ∀ᶠ n in atTop, ThirdEnergy n (P n) →
    primeSum n ≤ (D n:ℝ)/2^34 + 33*D n/(n:ℝ)^7 := by
  filter_upwards [prime_upper,eventually_ready] with n h u
  intro input
  obtain ⟨yp,yy,yl,_⟩ := places u.a
  exact (h _ _ _ _ u.qp (pay u.age) u.tail u.pp u.cutoff u.square u.pay_mean
    yp yy (room u.a) yl input).trans u.combined

theorem variance_from_energy : ∀ᶠ n in atTop, ThirdEnergy n (P n) →
    corr (X n) (D n) (side n) ≤
      ((1/2^34:ℝ)+44/(n:ℝ)^7)*(D n:ℝ)*(side n:ℝ)^2 := by
  filter_upwards [prime_from_energy,eventually_ready] with n prime u
  intro input
  have lo := (abs_le.mp (mean_bound u input)).1
  have hp : (0:ℝ)<side n := by unfold side Fold470.H; positivity
  rw [← div_le_iff₀ (by positivity : 0<(side n:ℝ)^2),← weighted_identity]
  exact (sub_le_sub (prime input) lo).trans_eq (by ring)

lemma coefficient_small :
    ∀ᶠ n : ℕ in atTop, (1/2^34:ℝ)+44/(n:ℝ)^7 ≤ 1/2^30 := by
  filter_upwards [eventually_ge_atTop (2^40)] with n hn
  have l : (2:ℝ)^40 ≤ n := by exact_mod_cast hn
  have p : 1 ≤ (n:ℝ) := by linarith
  have h : (2:ℝ)^40 ≤ (n:ℝ)^7 := l.trans (le_self_pow₀ p (by decide))
  exact (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 44)
    (by positivity) h)).trans (by norm_num)

theorem local_mean_square (energy : ∀ᶠ n in atTop, ThirdEnergy n (P n)) :
    LocalMeanSquare := by
  filter_upwards [variance_from_energy,energy,coefficient_small] with n h input small
  exact (h input).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)) (sq_nonneg _))

/-- The arithmetic conclusion needs the Gowers energy bound only for
arbitrarily large n. This bound is the remaining hypothesis. -/
theorem infinite (energy : ∃ᶠ n in atTop, ThirdEnergy n (P n)) :
    Set.Infinite {n : ℕ | Erdos470.PrimitiveWeird n} := by
  apply infinite_of_frequent_small
  apply (energy.and_eventually (variance_from_energy.and
    (coefficient_small.and
      (eventually_ge_atTop 5)))).mono
  rintro n ⟨input,h,small,a⟩
  have dp : 0<(D n:ℝ) := by exact_mod_cast (Mean.scale_basic a).1
  have hp : 0<(side n:ℝ) := by unfold side Fold470.H; positivity
  have le := (h input).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small dp.le) (sq_nonneg _))
  linarith only [le,show 0<(D n:ℝ)*(side n:ℝ)^2 by positivity]

end Local470.Gain
