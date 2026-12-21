/-
Erdős 470(ii). Control of the resonant frequencies in a product grid.
Lean and Mathlib v4.33.1. SPDX-License-Identifier: Apache-2.0

The input Cancellation bounds individual quadratic sums. Frame.hit_total
uses it to bound the aggregate mass of near-integer frequencies. The
first-difference and geometric-sum estimates control the other terms
without cancellation hypotheses. Frame.row_bound keeps the signs until
after summing over column differences.
-/
import Erdos470Modes

/-! ## Parameters and the sum over rational slopes -/

namespace Local470.Mode
open Finset Block

noncomputable def origin (X D : ℕ) : ℤ := X-2*(D:ℤ)-1
def span (D : ℕ) := 4*D+3
noncomputable def box (X D : ℕ) := strip (origin X D) (span D)
noncomputable def shifts (D : ℕ) := Icc (1:ℤ) (2*D)
def period (D : ℕ) := 32*D
noncomputable def grid (W : ℝ → ℝ) (i : ℤ) := W i
noncomputable def slope (X : ℕ) (z : ℤ × ℤ) := ((z.2:ℝ)/z.1)/X
noncomputable def slopes (K : ℝ) := near 0 (K^5) ×ˢ near 0 (K^5)
noncomputable def thick (D : ℕ) (K : ℝ) := 2*K^7/D

/-- A bound for the quadratic twists on the finite support of W. -/
def Cancellation (W : ℝ → ℝ) (X D : ℕ) (K : ℝ) :=
  ∀ z∈slopes K, ∀ θ : ℝ, ‖ft (box X D) (chirp (grid W) (slope X z)) θ‖ ≤ D/K^40

structure Frame (W : ℝ → ℝ) (X D h : ℕ) (S K : ℝ) : Prop where
  dp : 1≤D
  hp : 1≤h
  big : 10≤K
  size : S^2≤K
  w : Window W X D S (S/h)
  eq : (X:ℝ)=D*h

namespace Frame
variable {W : ℝ → ℝ} {X D h : ℕ} {S K : ℝ} (f : Frame W X D h S K)

lemma dp' (f : Frame W X D h S K) : 0 < (D:ℝ) := by exact_mod_cast f.dp
lemma kp (f : Frame W X D h S K) : 0<K := by linarith [f.big]
lemma one (f : Frame W X D h S K) : 1≤K := by linarith [f.big]
lemma within (f : Frame W X D h S K) {i : ℤ} (v : grid W i≠0) : i∈box X D := by
  have g := abs_le.mp (f.w.1 i v)
  have l : -2*(D:ℤ) ≤ i-X := by exact_mod_cast (show -2*(D:ℝ)≤(i:ℝ)-X by linarith)
  have r : i-(X:ℤ)≤2*D := by exact_mod_cast g.2
  simp only [box,strip,origin,span,mem_Ico]
  omega

include f
lemma band : ∀ i∈box X D, ∀ j∈box X D, |i-j| < period D := by
  intro i hi j hj
  have := f.dp
  simp only [box,strip,mem_Ico,span] at hi hj
  rw [abs_lt]
  unfold period
  omega
lemma shift_band : ∀ t∈shifts D, ∀ i∈box X D, ∀ j∈box X D, |i+t-j| < period D := by
  intro t ht i hi j hj
  have := f.dp
  simp only [box,strip,mem_Ico,span,shifts,mem_Icc] at hi hj ht
  rw [abs_lt]
  unfold period
  omega
lemma width : ∀ t∈shifts D, ∀ s∈shifts D, |t-s| < period D := by
  intro t ht s hs
  have := f.dp
  simp only [shifts,mem_Icc] at ht hs
  rw [abs_lt]
  unfold period
  omega
lemma lengths : (span D:ℝ) ≤ 7*D ∧ ((shifts D).card:ℝ)=2*D ∧ 0<period D := by
  have := f.dp
  rw [shifts,Int.card_Icc]
  unfold span period
  exact ⟨by exact_mod_cast (show 4*D+3≤7*D by omega),
    by exact_mod_cast (show (2*(D:ℤ)+1-1).toNat=2*D by omega),by omega⟩

noncomputable def major (W : ℝ → ℝ) (X D : ℕ) (K : ℝ) (t : ℤ) :=
  ∑ z∈slopes K, envelope (origin X D) (span D) (grid W) (slope X z) (thick D K) t

lemma major_nn (t : ℤ) : 0≤major W X D K t := by
  have := f.kp
  exact sum_nonneg (fun _ _ => envelope_nonneg _ _ _ _ (by unfold thick; positivity) _)

lemma total (c : Cancellation W X D K) :
    ∑ t∈shifts D, major W X D K t ≤ (D:ℝ)^2/K^17 := by
  have kp := f.kp
  have dp := f.dp'
  have one := f.one
  obtain ⟨l,r,p⟩ := f.lengths
  unfold major
  rw [sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun z hz =>
    line_mass (N:=period D) (w:=grid W) (a:=origin X D) (L:=span D) (R:=thick D K)
      (fun i miss => Classical.byContradiction (fun h => miss (f.within h))) (fun i => f.w.2.1 i)
      f.band f.shift_band f.width (c z hz) p (by unfold thick; positivity)))
  rw [nsmul_eq_mul,r,slopes,card_product,Nat.cast_mul]
  have z := near_card 0 (one_le_pow₀ (n:=5) one)
  have a : 1+16*thick D K*span D ≤ 225*K^7 := by
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left l
      (by unfold thick; positivity : 0≤16*thick D K)))
    unfold thick
    field_simp
    linarith only [one_le_pow₀ one (n:=7)]
  have b : (span D:ℝ)*S^2+2*D ≤ 9*D*K := by
    nlinarith only [mul_le_mul l f.size (sq_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left one dp.le]
  apply le_trans (b:=(6*K^5)*(6*K^5)*(225*K^7*(D/K^40*(9*D*K))))
  · unfold thick at *
    gcongr
  field_simp
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) f.big 5
  linarith

end Frame
end Local470.Mode

/-! ## Bounding the exceptional frequencies -/

namespace Local470.Mode
open Finset Block

noncomputable def F (W : ℝ → ℝ) (X D : ℕ) (s : ℤ) (u : ℕ) :=
  ft (box X D) (pair (grid W) s) (freq (period D) u)
noncomputable def mass2 (W : ℝ → ℝ) (X D : ℕ) (s : ℤ) (u : ℕ) :=
  ‖F W X D s u‖^2

namespace Frame
variable {W : ℝ → ℝ} {X D h : ℕ} {S K : ℝ} (f : Frame W X D h S K)
include f

lemma coeff (s : ℤ) (i : ℤ) : ‖pair (grid W) s i‖ ≤ S^2 := by
  simp only [pair,Complex.norm_real,Real.norm_eq_abs,abs_mul,grid,sq]
  exact mul_le_mul (f.w.2.1 _) (f.w.2.1 _) (abs_nonneg _) f.w.sp
lemma support (s : ℤ) : Within (box X D) (pair (grid W) s) := by
  intro i hi
  have z : grid W i=0 := Classical.byContradiction (fun h => hi (f.within h))
  simp [pair,z]

lemma trivial (s : ℤ) (u : ℕ) : ‖F W X D s u‖ ≤ 7*D*S^2 := by
  unfold F ft
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (S^2) (fun i _ => by
    rw [norm_mul,norm_e,mul_one]; exact f.coeff s i))
  rw [nsmul_eq_mul,box,strip_card]
  exact mul_le_mul_of_nonneg_right f.lengths.1 (sq_nonneg _)

lemma total2 (s : ℤ) :
    ∑ u∈range (period D), mass2 W X D s u ≤ (period D:ℝ)*(7*D*S^4) := by
  simp only [mass2,F,parseval (f.support s) f.band]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (sum_le_card_nsmul _ _ ((S^2)^2) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (f.coeff s i) 2))
  rw [nsmul_eq_mul,box,strip_card,← pow_mul]
  exact mul_le_mul_of_nonneg_right f.lengths.1 (show 0≤S^4 by positivity)

lemma mass_on (s : ℤ) (z : ℤ × ℤ) :
    ∑ u ∈ range (period D),
      (if |freq (period D) u - slope X z * s| ≤ thick D K then mass2 W X D s u else 0)
      ≤ (6*((period D:ℝ)*thick D K)) *
          (7*D*S^2*envelope (origin X D) (span D) (grid W) (slope X z) (thick D K) s) := by
  have nn : 0≤thick D K := by have := f.kp; unfold thick; positivity
  have pp := f.lengths.2.2
  have ne := envelope_nonneg (origin X D) (span D) (grid W) (slope X z) nn s
  rw [← sum_filter]
  apply le_trans (sum_le_card_nsmul _ _ (7*D*S^2*envelope (origin X D) (span D)
    (grid W) (slope X z) (thick D K) s) (fun u hu => ?_))
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply strip_count pp
    have d := f.dp'
    rw [period,Nat.cast_mul,Nat.cast_ofNat,thick]
    field_simp
    linarith only [one_le_pow₀ f.one (n:=7)]
  rw [mass2,sq]
  exact mul_le_mul (f.trivial s u) (on_line (mem_filter.mp hu).2) (norm_nonneg _) (by positivity)

noncomputable def hot (X D : ℕ) (K : ℝ) (s : ℤ) :=
  (range (period D)).filter (fun u =>
    ∃ z∈slopes K, |freq (period D) u - slope X z * s|≤thick D K)

lemma major2 (c : Cancellation W X D K) :
    ∑ s∈shifts D, ∑ u∈hot X D K s, mass2 W X D s u ≤
      (period D:ℝ)*D^2/K^7 := by
  let C := (6*((period D:ℝ)*thick D K)) * (7*D*S^2)
  have kp := f.kp
  have dp := f.dp'
  have cp : 0≤C := by unfold C thick; positivity
  apply le_trans (b:=∑ s∈shifts D, C*major W X D K s)
  · apply sum_le_sum
    intro s _
    unfold major
    rw [mul_sum]
    apply le_trans _ (sum_le_sum (s:=slopes K) (fun z _ =>
      (f.mass_on s z).trans_eq (mul_assoc _ _ _).symm))
    rw [sum_comm]
    unfold hot
    rw [sum_filter]
    apply sum_le_sum
    intro u _
    have nn (z : ℤ × ℤ) : 0 ≤
        (if |freq (period D) u - slope X z * s| ≤ thick D K then mass2 W X D s u else 0) := by
      unfold mass2; split <;> positivity
    split
    · next hz =>
        obtain ⟨z,mem,hit⟩ := hz
        simpa only [if_pos hit] using single_le_sum (fun z _ => nn z) mem
    exact sum_nonneg (fun z _ => nn z)
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (f.total c) cp)
  unfold C thick
  have np := f.lengths.2.2
  field_simp
  have big := f.big
  nlinarith only [f.size,mul_le_mul_of_nonneg_left
    (show 84≤K^2 by nlinarith) kp.le]

end Frame
end Local470.Mode

/-! ## The high-frequency tail -/

namespace Local470.Mode
open Finset Block

noncomputable def diff (f : Signal) (i : ℤ) := f (i+1)-f i
lemma ft_diff {T : Finset ℤ} {f : Signal} (left : Within T f)
    (right : Within T (fun i => f (i+1))) (θ : ℝ) :
    ft T (diff f) θ = (e (-θ)-1)*ft T f θ := by
  simp only [ft,diff,sub_mul,sum_sub_distrib,one_mul,mul_sum]
  congr 1
  apply sum_bij_ne_zero (fun (i : ℤ) _ _ => i+1)
  · intro i _ ne
    by_contra miss
    exact left_ne_zero_of_mul ne (left _ miss)
  · intro i _ _ j _ _ h
    omega
  · intro j _ ne
    have nz : f j≠0 := left_ne_zero_of_mul (right_ne_zero_of_mul ne)
    have mem : j-1∈T := by
      by_contra miss
      exact nz (by simpa using right (j-1) miss)
    refine ⟨j-1,mem,?_,by omega⟩
    rw [sub_add_cancel]
    apply mul_ne_zero nz
    intro h
    have a := norm_e (θ*↑(j-1))
    rw [h,norm_zero] at a
    exact zero_ne_one a
  intro i _ _
  rw [mul_left_comm,← e_add]
  push_cast
  ring_nf

namespace Frame
variable {W : ℝ → ℝ} {X D h : ℕ} {S K : ℝ} (f : Frame W X D h S K)
include f

lemma next_support (s : ℤ) : Within (box X D) (fun i => pair (grid W) s (i+1)) := by
  intro i miss
  have z : grid W (i+1)=0 := by
    by_contra nz
    have g := abs_le.mp (f.w.1 _ nz)
    have l : -2*(D:ℤ) ≤ i+1-X := by exact_mod_cast
      (show -2*(D:ℝ)≤((i+1:ℤ):ℝ)-X by linarith)
    have r : i+1-(X:ℤ)≤2*D := by exact_mod_cast g.2
    exact miss (by simp only [box,strip,origin,span,mem_Ico]; omega)
  simp [pair,z]

lemma step (s i : ℤ) : ‖diff (pair (grid W) s) i‖ ≤ 2*S^2/h := by
  simp only [diff,pair,grid,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have first := f.w.2.2 ((i+1:ℤ):ℝ) i
  have second := f.w.2.2 ((i+1+s:ℤ):ℝ) ((i+s:ℤ):ℝ)
  rw [show ((i+1:ℤ):ℝ)-i=1 by push_cast; ring,abs_one,mul_one] at first
  rw [show ((i+1+s:ℤ):ℝ)-((i+s:ℤ):ℝ)=1 by push_cast; ring,abs_one,mul_one] at second
  apply (prod_diff f.w.sp (f.w.2.1 _) (f.w.2.1 _) first second).trans_eq
  ring

lemma tail (s : ℤ) {V : ℝ} (p : 0<V) :
    ∑ u ∈ (range (period D)).filter (fun u => V/h < |freq (period D) u|),
      mass2 W X D s u ≤ (period D:ℝ)*(7*D*S^4)/V^2 := by
  let T := box X D
  let g := pair (grid W) s
  have hp : (0:ℝ)<h := by exact_mod_cast f.hp
  have supp : Within T (diff g) := fun i m => by
    rw [diff,show g (i+1)=0 from f.next_support s i m,show g i=0 from f.support s i m,sub_zero]
  apply le_of_mul_le_mul_left _ (by positivity : 0<(2*V/h)^2)
  rw [mul_sum]
  apply le_trans (b:=∑ u∈range (period D), ‖ft T (diff g) (freq (period D) u)‖^2)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun u => V/h < |freq (period D) u|) (range (period D))) (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro u hu
    have z := (mem_filter.mp hu).2
    have c := chord (x:=-freq (period D) u) (by rw [abs_neg]; exact close _)
    rw [abs_neg] at c
    rw [mass2,← mul_pow,ft_diff (f.support s) (f.next_support s),norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left z.le (by norm_num : (0:ℝ)≤2)).trans c
  rw [parseval supp f.band]
  have m := sum_le_card_nsmul T (fun i => ‖diff g i‖^2)
    ((2*S^2/h)^2) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (f.step s i) 2)
  rw [nsmul_eq_mul,show T=strip (origin X D) (span D) from rfl,strip_card] at m
  apply le_trans (mul_le_mul_of_nonneg_left
    (m.trans (mul_le_mul_of_nonneg_right f.lengths.1 (sq_nonneg _))) (Nat.cast_nonneg _))
  apply le_of_eq
  field_simp

end Frame
end Local470.Mode

/-! ## Summing the resonances -/

namespace Local470.Mode
open Finset Block

noncomputable def angle (X D : ℕ) (s : ℤ) (u : ℕ) := (X:ℝ)*freq (period D) u / s
def resonant (K B θ : ℝ) (d : ℕ) : Prop :=
  |θ|≤K^2 ∧ |d*θ - nearInt (d*θ)|≤K/B
noncomputable instance (K B θ : ℝ) (d : ℕ) : Decidable (resonant K B θ d) := by
  unfold resonant
  infer_instance

noncomputable def hitMass (W : ℝ → ℝ) (X D : ℕ) (K B : ℝ) (s : ℤ) (d : ℕ) :=
  ∑ u ∈ range (period D), if resonant K B (angle X D s u) d then mass2 W X D s u else 0
lemma hit_nn (W : ℝ → ℝ) (X D : ℕ) (K B : ℝ) (s : ℤ) (d : ℕ) :
    0 ≤ hitMass W X D K B s d := by
  unfold hitMass mass2
  exact sum_nonneg (fun _ _ => by split <;> positivity)

structure Aspect (A : ℕ) (B K : ℝ) (X D : ℕ) : Prop where
  wide : K^8≤A
  tall : K^8≤B
  shape : (A:ℝ)≤2*B
  prod : (A:ℝ)*B*X=(D:ℝ)^2

namespace Frame
variable {W : ℝ → ℝ} {X D h A : ℕ} {S K B : ℝ} (f : Frame W X D h S K)
include f

lemma crowded (g : Aspect A B K X D) {s : ℤ} (hs : s∈shifts D)
    {u : ℕ} (hu : u∈range (period D))
    (many : (A:ℝ)/K < ((range A).filter (resonant K B (angle X D s u))).card) :
    u∈hot X D K s := by
  have kp := f.kp
  have ap : 0 < (A:ℝ) := lt_of_lt_of_le (by positivity) g.wide
  have bp : 0<B := lt_of_lt_of_le (by positivity) g.tall
  have dp := f.dp'
  have xp : 0 < (X:ℝ) := by rw [f.eq]; have := f.hp; positivity
  obtain ⟨l,r⟩ := mem_Icc.mp hs
  have sp : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have ss : (s:ℝ)≤2*D := by exact_mod_cast r
  let T := (range A).filter (resonant K B (angle X D s u))
  have p : 0<(T.card:ℝ) := lt_trans (by positivity) many
  obtain ⟨d,hd⟩ := card_pos.mp (by exact_mod_cast p : 0<T.card)
  obtain ⟨q,a,_,q2,a5,err⟩ := inverse f.big g.wide g.tall g.shape
    (mem_filter.mp hd).2.1 (filter_subset _ _) many (fun i hi => (mem_filter.mp hi).2.2)
  have q5 := q2.trans (pow_le_pow_right₀ f.one (by decide : 2≤5))
  have mem (i : ℤ) (hi : |(i:ℝ)|≤K^5) : i∈near 0 (K^5) :=
    Smooth.in_near_zero (by linarith [abs_nonneg (i:ℝ)])
  refine mem_filter.mpr ⟨hu,(q,a),mem_product.mpr ⟨mem q q5,mem a a5⟩,?_⟩
  have eq : freq (period D) u - slope X (q,a) * s =
      (angle X D s u - a/(q:ℝ))*(s/X) := by
    unfold angle slope
    dsimp
    field_simp
  rw [eq,abs_mul,abs_of_pos (by positivity : 0<(s:ℝ)/X)]
  apply le_trans (mul_le_mul err (div_le_div_of_nonneg_right ss xp.le) (by positivity)
    (by positivity))
  unfold thick
  field_simp
  nlinarith only [g.prod]

theorem hit_total (g : Aspect A B K X D) (c : Cancellation W X D K) :
    ∑ s∈shifts D, ∑ d∈range A, hitMass W X D K B s d ≤
      A*((period D:ℝ)*D^2/K^7)+(2*D)*((A:ℝ)/K*((period D:ℝ)*(7*D*S^4))) := by
  have kp := f.kp
  have each (s : ℤ) (hs : s∈shifts D) :
      ∑ d∈range A, hitMass W X D K B s d ≤
        A*(∑ u∈hot X D K s, mass2 W X D s u) + A/K*((period D:ℝ)*(7*D*S^4)) := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (f.total2 s)
      (by positivity : 0≤(A:ℝ)/K)))
    unfold hitMass hot
    rw [sum_comm,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    have pos : 0≤mass2 W X D s u := sq_nonneg _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    by_cases small : (((range A).filter (resonant K B (angle X D s u))).card:ℝ) ≤ A/K
    · apply le_add_of_nonneg_of_le
      · split <;> positivity
      exact mul_le_mul_of_nonneg_right small pos
    have h := (mem_filter.mp (f.crowded g hs hu (lt_of_not_ge small))).2
    rw [if_pos h]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (card_filter_le (range A) (resonant K B (angle X D s u))).trans_eq (card_range _)) pos
  apply (sum_le_sum each).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,f.lengths.2.1]
  exact add_le_add (mul_le_mul_of_nonneg_left (f.major2 c) (Nat.cast_nonneg _)) le_rfl

end Frame
end Local470.Mode

/-! ## Signed column summation -/

namespace Local470.Mode
open Finset Block Bilinear
open scoped ComplexConjugate

noncomputable def wave (B x : ℝ) := ∑ t∈offsets B, e (x*t)
lemma length {B : ℝ} (p : 1≤B) : ((offsets B).card:ℝ)≤12*B := by
  apply (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
  exact (near_card 0 (show 1≤2*B by linarith)).trans_eq (by ring)
lemma triangle {B : ℝ} (p : 1≤B) (x : ℝ) : ‖wave B x‖≤12*B := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_e,sum_const,nsmul_eq_mul,mul_one] using length p
lemma waves (B x : ℝ) : |x-nearInt x| * ‖wave B x‖ ≤ 1 := by
  let l := ⌈-(4*B)⌉
  let u := ⌊4*B⌋
  let L := (u+1-l).toNat
  have eq : offsets B = strip l L := by
    ext t
    rw [offsets,mem_filter,strip,mem_Ico]
    have test : |(t:ℝ)| ≤ 4*B ↔ l≤t ∧ t≤u := by
      rw [abs_le,← Int.ceil_le,← Int.le_floor]
    constructor
    · rintro ⟨_,h⟩
      have := test.mp h
      unfold L
      omega
    intro h
    have a : |(t:ℝ)|≤4*B := test.mpr (by unfold L at h; omega)
    exact ⟨Smooth.in_near_zero (by linarith),a⟩
  have z (i : ℕ) : e (x*↑(l+i))= e (x*l)*e (x*i) := by
    rw [← e_add]
    push_cast
    ring_nf
  unfold wave
  rw [eq,of_strip]
  simp_rw [z,← mul_sum,norm_mul,norm_e,one_mul]
  exact geometric x L

namespace Frame
variable {W : ℝ → ℝ} {X D h : ℕ} {S K : ℝ} (f : Frame W X D h S K)
include f

lemma autocorrelation (s t : ℤ) (small : |(t:ℝ)|≤8*D) :
    ∑ u∈range (period D), (mass2 W X D s u:ℂ)*e (freq (period D) u*t) =
      (period D:ℂ)*↑(correlation W s t) := by
  have ok : ∀ i∈box X D, ∀ j∈box X D, |i+t-j| < period D := by
    intro i hi j hj
    have := f.dp
    have b : |t|≤8*(D:ℤ) := by exact_mod_cast small
    rw [abs_le] at b
    simp only [box,strip,mem_Ico,span] at hi hj
    rw [abs_lt]
    unfold period
    omega
  have eq : correlation W s t = ∑ i∈box X D, shifted W s t i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply f.within
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (show shifted W s t i≠0 from hi))
  simp only [mass2,F,Mode.corr (f.support s) t ok,eq,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [pair,grid,shifted,corner,map_mul,Complex.conj_ofReal,Int.cast_add,Complex.ofReal_mul]
  ring_nf

lemma spectrum (s : ℤ) {B : ℝ} {m : ℕ} (size : B*m≤2*D) :
    (period D:ℝ) * |∑ t∈offsets B, correlation W s ((t:ℝ)*m)| ≤
      ∑ u∈range (period D), mass2 W X D s u * ‖wave B (m*freq (period D) u)‖ := by
  have eq : (period D:ℂ)*↑(∑ t∈offsets B, correlation W s ((t:ℝ)*m)) =
      ∑ u∈range (period D), (mass2 W X D s u:ℂ) * wave B (m*freq (period D) u) := by
    simp only [wave,Complex.ofReal_sum,mul_sum]
    rw [sum_comm (s:=range _)]
    apply sum_congr rfl
    intro t ht
    have z : |((t*m:ℤ):ℝ)| ≤ 8*D := by
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
      linarith only [mul_le_mul_of_nonneg_right (mem_filter.mp ht).2
        (Nat.cast_nonneg (α:=ℝ) m),size]
    have o := f.autocorrelation s (t*m) z
    rw [Int.cast_mul,Int.cast_natCast] at o
    rw [← o]
    apply sum_congr rfl
    intro u _
    rw [show freq (period D) u*((t:ℝ)*m)=m*freq (period D) u*t by ring]
  have a := norm_sum_le (range (period D)) (fun u =>
    (mass2 W X D s u:ℂ) * wave B (m*freq (period D) u))
  rw [← eq,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at a
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mass2,abs_pow,abs_norm] using a

end Frame
end Local470.Mode

/-! ## Recovering the slope -/

namespace Local470.Mode
open Finset Block Bilinear

lemma nearest (x : ℝ) (i : ℤ) : |x-nearInt x| ≤ |x-i| := by
  by_contra! h
  have sm := close x
  have d : |((i-nearInt x:ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub]
    apply lt_of_le_of_lt (abs_sub_le (i:ℝ) x (nearInt x))
    rw [abs_sub_comm (i:ℝ)]
    linarith
  rw [← Int.cast_abs] at d
  have eq := Int.abs_lt_one_iff.mp (show |i-nearInt x| < 1 by exact_mod_cast d)
  rw [sub_eq_zero.mp eq] at h
  exact lt_irrefl _ h

namespace Frame
variable {W : ℝ → ℝ} {X D h : ℕ} {S R B : ℝ} (f : Frame W X D h S (R^10))
include f

lemma detect (p : 10≤R) (bp : 1≤B) {s : ℤ} {d m u : ℕ} (mp : 0 < (m:ℝ))
    (size : B*m≤2*D) (wide : D/R^3 ≤ (s:ℝ)) (hit : |d*(X:ℝ)/m-s|≤h/R^10)
    (low : |freq (period D) u| ≤ R^6/h)
    (loud : B/R^8 < ‖wave B (m*freq (period D) u)‖) :
    resonant (R^10) B (angle X D s u) d := by
  have rp : 0<R := by linarith
  have one : 1≤R := by linarith
  have dp := f.dp'
  have sp : 0<(s:ℝ) := lt_of_lt_of_le (by positivity) wide
  have hp : (0:ℝ)<h := by exact_mod_cast f.hp
  have b : 0<B := by linarith
  let v := freq (period D) u
  have v1 : |v| ≤ R^6/h := low
  let θ := angle X D s u
  have theta : |θ| ≤ (R^10)^2 := by
    change |(X:ℝ)*v/s| ≤ _
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),abs_of_pos sp,f.eq]
    apply le_trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left v1 (by positivity : 0≤(D:ℝ)*h))
      (by positivity) wide)
    apply le_trans _ (pow_le_pow_right₀ one (by decide : 9≤10*2) |>.trans_eq (pow_mul _ _ _))
    exact le_of_eq (by field_simp)
  have diff : |d*θ - m*v| ≤ 2/B := by
    have eq : d*θ - m*v = (d*(X:ℝ)/m-s)*v*m/s := by
      unfold θ angle v
      field_simp
    rw [eq,abs_div,abs_mul,abs_mul,abs_of_pos mp,abs_of_pos sp]
    apply le_trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul hit v1 (abs_nonneg _) (by positivity)) mp.le)
      (by positivity) wide)
    field_simp
    nlinarith only [size,mul_le_mul_of_nonneg_left one dp.le]
  have z : |m*v-nearInt (m*v)| ≤ R^8/B := by
    rw [le_div_iff₀ b]
    have w := (mul_le_mul_of_nonneg_left loud.le (abs_nonneg (m*v-nearInt (m*v)))).trans
      (waves B (m*v))
    rwa [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at w
  refine ⟨theta,(nearest _ (nearInt (m*v))).trans ((abs_sub_le _ (m*v) _).trans
    ((add_le_add diff z).trans ?_))⟩
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ b.le
  nlinarith only [one_le_pow₀ one (n:=8),mul_le_mul_of_nonneg_right
    (show 3≤R^2 by nlinarith) (show 0≤R^8 by positivity)]

end Frame
end Local470.Mode

/-! ## From a single row to its resonant mass -/

namespace Local470.Mode
open Finset Block Bilinear

noncomputable def row (W : ℝ → ℝ) (X D : ℕ) (B : ℝ) (d m : ℕ) :=
  ∑ t∈offsets B, mass X D (moving W X d t m)

namespace Frame
variable {W : ℝ → ℝ} {X D h : ℕ} {S R B : ℝ} (f : Frame W X D h S (R^10))
include f

theorem single (p : 10≤R) (bp : 1≤B) {s : ℤ} {d m : ℕ} (mp : 0 < (m:ℝ))
    (size : B*m≤2*D) (wide : D/R^3 ≤ (s:ℝ)) (hit : |d*(X:ℝ)/m-s|≤h/R^10) :
    (period D:ℝ) * |∑ t∈offsets B, correlation W s ((t:ℝ)*m)| ≤
      12*B*hitMass W X D (R^10) B s d +
      (period D:ℝ)*(91*D*S^4*B/R^8) := by
  let N := period D
  let G := mass2 W X D s
  let U := (range N).filter (fun u => R^6/h < |freq N u|)
  have rp : 0<R := by linarith
  have b : 0<B := by linarith
  apply (f.spectrum s size).trans
  apply le_trans (b:=12*B*hitMass W X D (R^10) B s d +
    (B/R^8*(∑ u∈range N, G u) + 12*B*(∑ u∈U, G u)))
  · unfold U hitMass
    rw [sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro u _
    have nn : 0≤G u := sq_nonneg _
    change G u * ‖wave B (m*freq N u)‖ ≤ 12*B*
      (if resonant (R^10) B (angle X D s u) d then G u else 0) +
      (B/R^8*G u + 12*B*(if R^6/h < |freq N u| then G u else 0))
    have base := mul_le_mul_of_nonneg_right (triangle bp (m*freq N u)) nn
    rw [mul_comm (G u)]
    by_cases v : R^6/h < |freq N u|
    · rw [if_pos v]
      split <;> linarith only [base,mul_nonneg (by positivity : 0≤B/R^8) nn,
        mul_nonneg (by positivity : 0≤12*B) nn]
    rw [if_neg v,mul_zero,add_zero]
    by_cases e : B/R^8 < ‖wave B (m*freq N u)‖
    · rw [if_pos (f.detect p bp mp size wide hit (le_of_not_gt v) e)]
      exact le_add_of_le_of_nonneg base (by positivity)
    exact le_add_of_nonneg_of_le (by split <;> positivity)
      (mul_le_mul_of_nonneg_right (le_of_not_gt e) nn)
  apply add_le_add le_rfl
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (f.total2 s) (by positivity :
    0≤B/R^8)) (mul_le_mul_of_nonneg_left (f.tail s (by positivity : 0<R^6))
      (by positivity : 0≤12*B)))
  have g : (1:ℝ)/((R^6)^2) ≤ 1/R^8 := by
    rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith : 1≤R) (by decide))
  rw [div_eq_mul_one_div ((period D:ℝ)*(7*D*S^4))]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left g (by positivity : 0≤(period D:ℝ)*(7*D*S^4))) (by positivity : 0≤12*B)))
  exact le_of_eq (by ring)

lemma row_bound (p : 10≤R) (bp : 1≤B) (small : S^4 ≤ R) (width : R^10≤h)
    (away : 2*(D:ℝ)<X) {s : ℤ} {d m : ℕ} (mp : 0 < (m:ℝ))
    (size : B*m≤2*D) (wide : D/R^3 ≤ (s:ℝ)) (hit : |d*(X:ℝ)/m-s|≤h/R^10) :
    |row W X D B d m| ≤
      12*B*hitMass W X D (R^10) B s d / period D + 2000*D*B/R^7 := by
  have rp : 0<R := by linarith
  have hp : (0:ℝ)<h := by exact_mod_cast f.hp
  have b : 0<B := by linarith
  have np : 0<(period D:ℝ) := by exact_mod_cast f.lengths.2.2
  have dp : 1≤(D:ℝ) := by exact_mod_cast f.dp
  have mesh : |row W X D B d m - ∑ t∈offsets B, correlation W s ((t:ℝ)*m)| ≤
      12*B*(144*D*S^4/R^10) := by
    rw [row,← sum_sub_distrib]
    apply (Rotation.abs_sum_bound _ _ (C:=144*D*S^4/R^10) ?_).trans
      (mul_le_mul_of_nonneg_right (length bp) (by positivity))
    intro t _
    apply (f.w.mesh dp away hit (by rw [sub_self,abs_zero]; positivity :
      |(t:ℝ)*m-t*m|≤h/R^10)).trans
    unfold meshCost
    have sn := f.w.sp
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 1+2*((h:ℝ)/R^10)≤3*(h/R^10) by linarith [(one_le_div (by positivity)).mpr width])
      (by positivity : 0≤48*(D:ℝ)*S^3*(S/h)))
    field_simp
    exact le_of_eq (by ring)
  have z : |∑ t∈offsets B, correlation W s ((t:ℝ)*m)| ≤
      12*B*hitMass W X D (R^10) B s d / period D + 91*D*S^4*B/R^8 := by
    apply le_of_mul_le_mul_left _ np
    rw [mul_add,mul_div_cancel₀ _ np.ne']
    exact f.single p bp mp size wide hit
  have u := abs_sub_le (row W X D B d m) (∑ t∈offsets B, correlation W s ((t:ℝ)*m)) 0
  rw [sub_zero,sub_zero] at u
  apply (u.trans (add_le_add mesh z)).trans
  rw [← add_assoc,add_comm _ (12*B*hitMass _ _ _ _ _ _ _ / _),add_assoc]
  apply add_le_add le_rfl
  have ex : S^4/R^10 ≤ R/R^8 := div_le_div₀ (by positivity) small (by positivity)
    (pow_le_pow_right₀ (by linarith : 1≤R) (by decide))
  have g := mul_le_mul_of_nonneg_left ex (show 0≤1728*(D:ℝ)*B by positivity)
  have u := mul_le_mul_of_nonneg_left small (show 0≤91*(D:ℝ)*B/R^8 by positivity)
  calc
    _ ≤ 1728*(D:ℝ)*B*(R/R^8) + 91*(D:ℝ)*B/R^8*R := by
      apply le_trans _ (add_le_add g u)
      exact le_of_eq (by ring)
    _ ≤ _ := by field_simp; norm_num

end Frame
end Local470.Mode
#print axioms Local470.Mode.Frame.hit_total
#print axioms Local470.Mode.Frame.tail
#print axioms Local470.Mode.Frame.row_bound
