/-
Erdős 470(ii). Averaging for the smoothed prime weights.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

Smooth.sum_rectangles gives a uniform, exponentially decreasing relative
error in passing from (4) to the integral sums in (5) for the dyadic
sequence of Erdos470Local. Smooth.weighted_identity relates these weights
to the original sum of squares. Smooth.infinite_of_weighted is conditional
on a bound for the signed weighted prime sum.
-/
import Erdos470Quadrature

/-! ## Linear interpolation on the integer lattice -/

namespace Local470.Smooth

/-- Linear interpolation between integer values, including negative arguments. -/
noncomputable def linear (f : ℤ → ℝ) (x : ℝ) :=
  f ⌊x⌋ + (x-⌊x⌋)*(f (⌊x⌋+1)-f ⌊x⌋)

lemma at_int (f : ℤ → ℝ) (i : ℤ) : linear f i = f i := by
  simp [linear]

lemma bounded {f : ℤ → ℝ} {S : ℝ} (sup : ∀ i, |f i|≤S) (x : ℝ) :
    |linear f x|≤S := by
  let t := x - (⌊x⌋:ℝ)
  have tp : 0≤t := sub_nonneg.mpr (Int.floor_le _)
  have u : 0≤1-t := by unfold t; linarith [Int.lt_floor_add_one x]
  rw [show linear f x = (1-t)*f ⌊x⌋+t*f (⌊x⌋+1) by unfold linear t; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg tp,abs_of_nonneg u]
  exact (add_le_add (mul_le_mul_of_nonneg_left (sup _) u)
    (mul_le_mul_of_nonneg_left (sup _) tp)).trans_eq (by ring)

lemma discrete_lip {f : ℤ → ℝ} {L : ℝ} (step : ∀ i, |f (i+1)-f i|≤L)
    (i j : ℤ) (le : i≤j) : |f j-f i|≤L*((j:ℝ)-i) := by
  induction j, le using Int.leInduction with
  | base => simp
  | succ k _ ih =>
    apply (abs_sub_le _ (f k) _).trans
    apply (add_le_add (step k) ih).trans_eq
    push_cast
    ring

lemma linear_lip {f : ℤ → ℝ} {L : ℝ} (step : ∀ i, |f (i+1)-f i|≤L)
    (x y : ℝ) : |linear f x-linear f y|≤L*|x-y| := by
  wlog le : y≤x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this y x (le_of_not_ge le)
  rw [abs_of_nonneg (sub_nonneg.mpr le)]
  rcases (Int.floor_mono le).eq_or_lt with same | before
  · have eq : linear f x - linear f y = (x-y)*(f (⌊x⌋+1)-f ⌊x⌋) := by
      unfold linear
      rw [same]
      ring
    rw [eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr le),mul_comm]
    exact mul_le_mul_of_nonneg_right (step _) (sub_nonneg.mpr le)
  have first : |linear f x-f ⌊x⌋| ≤ L*(x-⌊x⌋) := by
    rw [linear,add_sub_cancel_left,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _)),mul_comm]
    exact mul_le_mul_of_nonneg_right (step _) (sub_nonneg.mpr (Int.floor_le _))
  have last : |f (⌊y⌋+1)-linear f y| ≤ L*((⌊y⌋:ℝ)+1-y) := by
    have pos := sub_nonneg.mpr (Int.lt_floor_add_one y).le
    rw [show f (⌊y⌋+1)-linear f y = (f (⌊y⌋+1)-f ⌊y⌋)*((⌊y⌋:ℝ)+1-y) by unfold linear; ring,
        abs_mul,abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_right (step _) pos
  have mid := discrete_lip step (⌊y⌋+1) ⌊x⌋ (by omega)
  push_cast at mid
  apply (abs_sub_le _ (f ⌊x⌋) _).trans
  apply (add_le_add first ((abs_sub_le _ (f (⌊y⌋+1)) _).trans (add_le_add mid last))).trans_eq
  ring

end Local470.Smooth

/-! ## The integer tent and its two moving endpoints -/

namespace Local470.Smooth
open Finset Wide470 Rotation

def active (X D h : ℕ) (i : ℤ) := (range (X+D)).filter fun n : ℕ => (n:ℤ) ≤ i ∧ i < n+(h:ℤ)
noncomputable def weights (X D h : ℕ) (i : ℤ) :=
  ∑ n ∈ active X D h i, error X D h n
noncomputable def W (X D h : ℕ) (x : ℝ) :=
  linear (weights X D h) x / (h:ℝ)^2

lemma W_nat (X D h i : ℕ) : W X D h i = tent X D h i / (h:ℝ)^2 := by
  rw [W,← Int.cast_natCast,at_int,weights,active,sum_filter,tent]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [box,mem_Ico,← Nat.cast_add,Int.ofNat_le,Int.ofNat_lt]

lemma adjoint_normalized (X D h : ℕ) :
    ∑ i ∈ region X D, centered X D i * W X D h i = corr X D h / (h:ℝ)^2 := by
  simp only [W_nat,corr,mul_div_assoc,sum_div]

lemma active_size (X D h : ℕ) (i : ℤ) : (active X D h i).card ≤ h := by
  have sm : (active X D h i).card ≤ (Ioc (i-h) i).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n:ℤ))
    · intro n hn
      obtain ⟨_,l,r⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨by change i-(h:ℤ)<(n:ℤ); omega,l⟩
    exact Int.ofNat_injective.injOn
  simpa [Int.card_Ioc] using sm

lemma weights_bound {X D h : ℕ} {B : ℝ} (p : 0≤B)
    (bound : ∀ n, |error X D h n|≤B) (i : ℤ) : |weights X D h i| ≤ h*B := by
  exact (abs_sum_bound (active X D h i) (error X D h) (fun n _ => bound n)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast active_size X D h i) p)

lemma step_bound {X D h : ℕ} {B : ℝ} (p : 0≤B)
    (bound : ∀ n, |error X D h n|≤B) (i : ℤ) :
    |weights X D h (i+1)-weights X D h i| ≤ 2*B := by
  let F (k : ℤ) (n : ℕ) := if (n:ℤ) ≤ k ∧ k < n+(h:ℤ) then error X D h n else 0
  let T := (range (X+D)).filter (fun n : ℕ => (n:ℤ) = i+1 ∨ (n:ℤ) = i+1-h)
  have size : T.card ≤ 2 := by
    apply le_trans _ (card_le_two (a:=i+1) (b:=i+1-(h:ℤ)))
    apply card_le_card_of_injOn (fun n : ℕ => (n:ℤ))
    · intro n hn
      exact mem_insert.mpr ((mem_filter.mp hn).2.imp_right mem_singleton.mpr)
    exact Int.ofNat_injective.injOn
  have red : (∑ n ∈ T, (F (i+1) n - F i n)) =
      weights X D h (i+1) - weights X D h i := by
    conv_rhs => rw [weights,weights,active,active,sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_subset (filter_subset _ _)
    intro n hn hn'
    have hne : ¬((n:ℤ)=i+1 ∨ (n:ℤ)=i+1-h) := fun he => hn' (mem_filter.mpr ⟨hn,he⟩)
    unfold F
    split_ifs <;> first | omega | simp
  rw [← red]
  refine (abs_sum_bound T _ (C:=B) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size) p)
  intro n _
  unfold F
  split_ifs <;> simp [p,bound]

lemma weights_support {X D h : ℕ} {i : ℤ} (le : h≤D) (nz : weights X D h i ≠ 0) :
    (X:ℤ)-2*D+1 ≤ i ∧ i ≤ (X:ℤ)+2*D-1 := by
  obtain ⟨n,hn,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨_,l,r⟩ := mem_filter.mp hn
  obtain ⟨j,hj,hc⟩ := exists_ne_zero_of_sum_ne_zero ne
  have a := mem_Ico.mp hj
  have b : j ∈ region X D := by
    by_contra miss
    exact hc (by simp [centered,miss])
  rw [region,mem_Ico] at b
  omega

end Local470.Smooth

/-! ## Bounds for the interpolated prime weights -/

namespace Local470.Smooth
open Finset Wide470 Rotation Block

lemma supported {X D h : ℕ} (le : h≤D) :
    Supported (W X D h) (X:ℝ) D := by
  intro x hx
  have someValue : weights X D h ⌊x⌋ ≠ 0 ∨ weights X D h (⌊x⌋+1) ≠ 0 := by
    by_contra! hzero
    exact hx (by simp [W,linear,hzero.1,hzero.2])
  have fromIndex (i : ℤ) (nz : weights X D h i ≠ 0) :
      (X:ℝ)-2*D+1 ≤ i ∧ (i:ℝ) ≤ X+2*D-1 := by
    obtain ⟨l,r⟩ := weights_support le nz
    constructor
    · exact_mod_cast l
    · exact_mod_cast r
  rw [abs_le]
  rcases someValue with h|h
  · have a := fromIndex _ h
    constructor <;> linarith only [a.1,a.2,Int.floor_le x,Int.lt_floor_add_one x]
  have a := fromIndex _ h
  push_cast at a
  constructor <;> linarith only [a.1,a.2,Int.floor_le x,Int.lt_floor_add_one x]

lemma error_bound {X D : ℕ} {B : ℝ}
    (bound : ∀ i, |centered X D i|≤B) (h n : ℕ) :
    |error X D h n| ≤ h*B := by
  have e := abs_sum_bound (box n h) _ (fun i _ => bound i)
  simpa only [error,box,Nat.card_Ico,Nat.add_sub_cancel_left] using e

/-- The extension of the exact tent weight in corr has the support, uniform
bound, and Lipschitz constant required by the quadrature argument. -/
theorem window {X D h : ℕ} {B : ℝ} (hp : 0<h) (le : h≤D) (p : 0≤B)
    (bound : ∀ i, |centered X D i|≤B) :
    Window (W X D h) X D (2*B) (2*B/h) := by
  have e := error_bound bound h
  have nn : 0≤(h:ℝ)*B := by positivity
  have h0 : 0<(h:ℝ) := by positivity
  refine ⟨supported le,?_,?_⟩
  · intro x
    rw [W,abs_div,abs_of_pos (by positivity : 0<(h:ℝ)^2)]
    apply (div_le_div_of_nonneg_right (bounded (weights_bound nn e) x) (by positivity)).trans
    field_simp
    linarith
  intro x y
  rw [W,W,← sub_div,abs_div,abs_of_pos (by positivity : 0<(h:ℝ)^2)]
  apply (div_le_div_of_nonneg_right (linear_lip (step_bound nn e) x y) (by positivity)).trans_eq
  field_simp

lemma centered_bound {X D k : ℕ} (a : X+D ≤ 2^k) (i : ℕ) :
    |centered X D i| ≤ (k:ℝ)+1 := by
  by_cases mem : i ∈ region X D
  · rw [centered,if_pos mem]
    by_cases pi : i.Prime
    · rw [if_pos pi]
      have ip : 1≤(i:ℝ) := by exact_mod_cast pi.one_lt.le
      have l : (i:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (mem_Ico.mp mem).2.le.trans a
      have up := Real.log_le_log (by linarith : 0<(i:ℝ)) l
      rw [Real.log_pow] at up
      have two := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      rw [abs_le]
      constructor <;> linarith only [up,Real.log_nonneg ip,Nat.cast_nonneg (α:=ℝ) k,
        mul_le_mul_of_nonneg_left two (Nat.cast_nonneg k)]
    simp [pi]
  simp only [centered,if_neg mem,abs_zero]
  positivity

end Local470.Smooth
#print axioms Local470.Smooth.window
#print axioms Local470.Smooth.adjoint_normalized

/-! ## Averaging at the dyadic scales -/

namespace Local470.Smooth
open Fold470 Finset Block

noncomputable def amplitude (n : ℕ) := 2*(((k n+3:ℕ):ℝ)+1)
noncomputable def weight (n : ℕ) := W (X n) (D n) (side n)

lemma dyadic {n : ℕ} (a : 5≤n) :
    2 < (side n:ℝ) ∧ side n ≤ D n ∧ (X n:ℝ) = D n*(side n:ℝ) ∧
    (D n:ℝ)*((6/5:ℝ)^n)^7 ≤ (side n:ℝ)^2 := by
  obtain ⟨s,x,d⟩ := setup a
  have hp := s.hp
  have up := s.up
  have positive : 2 < (side n:ℝ) := by exact_mod_cast (show 2<side n by omega)
  have e : X n=D n*side n := by rw [x,d]; exact (location s).1
  have e' : (X n:ℝ) = D n*(side n:ℝ) := by exact_mod_cast e
  have hd : side n ≤ D n := by
    rw [d,radius]
    have := Nat.le_mul_of_pos_left (side n) (by omega : 0<U (k n) (m n))
    omega
  refine ⟨positive,hd,e',?_⟩
  have g : ((6/5:ℝ)^n)^7 ≤ (2:ℝ)^(2*n) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have small : X n * 2^(2*n) ≤ side n^3 := by
    have := third_bounds n
    unfold X side H m
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sm : (X n:ℝ) * (2:ℝ)^(2*n) ≤ (side n:ℝ)^3 := by exact_mod_cast small
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (side n:ℝ))
  rw [mul_right_comm,← e',← pow_succ]
  exact (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans sm

lemma weight_window {n : ℕ} (a : 5≤n) :
    Window (weight n) (X n) (D n) (amplitude n) (amplitude n/side n) := by
  obtain ⟨hp,le,_,_⟩ := dyadic a
  have enough : X n+D n ≤ 2^(k n+3) := by
    have d : D n ≤ X n := Nat.div_le_self _ _
    rw [show k n+3=k n+2+1 by omega,pow_succ]
    unfold X at *
    omega
  exact window (by unfold side H; positivity) le (by positivity) (centered_bound enough)

noncomputable def relativeError (n : ℕ) :=
  amplitude n^4*(8664/(6/5:ℝ)^n)

/-- Quantitative base-point averaging on the exact sequence in LocalMeanSquare.
The continuous function here is the normalized adjoint of the moving box sum. -/
theorem prime_rectangles {n N : ℕ} (a : 5≤n) {M d e v : ℝ}
    (hb : (side n:ℝ)≤M) (width : M≤D n) (scale : M^2≤4*(X n:ℝ))
    (hd : |d| ≤ M/side n) (he : |e| ≤ 4*((D n:ℝ)/M))
    (b : M≤v) (start : v≤2*M) (endpt : v+N≤2*M+1) :
    |(∑ j ∈ range N, ∑ᶠ i : ℤ, rectangle (weight n) d e (v+j) i) -
      ∑ j ∈ range N, target (X n) (D n) (moving (weight n) (X n) d e) (v+j)| ≤
        (D n:ℝ)*relativeError n := by
  obtain ⟨p,_,eq,sm⟩ := dyadic a
  have w := weight_window a
  rw [eq] at scale w ⊢
  rw [relativeError,← mul_assoc]
  exact w.rectangle_saving p hb width scale (one_le_pow₀ (by norm_num)) sm hd he b start endpt

open Filter

lemma relative_decay : ∀ᶠ n in atTop, 72*relativeError n ≤ 1/(11/10:ℝ)^n := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 40
    (by norm_num : (1:ℝ)<12/11)).const_mul (72*8664*14^4)
  rw [mul_zero] at t
  filter_upwards [t.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 4] with n small hn
  have cast : (4:ℝ)≤n := by exact_mod_cast hn
  have amp : amplitude n ≤ 14*(n:ℝ)^10 := by
    have cap : (k n:ℝ) ≤ 6*(n:ℝ)^10 := by exact_mod_cast (k_bounds n).2
    have lower : (4:ℝ) ≤ (n:ℝ)^10 :=
      cast.trans (le_self_pow₀ (by linarith) (by decide))
    unfold amplitude
    push_cast
    linarith only [cap,lower]
  have np : 0≤amplitude n := by unfold amplitude; positivity
  have sm : 72*8664*14^4*((n:ℝ)^40/(12/11:ℝ)^n) ≤ 1 := small.le
  rw [← mul_div_assoc,div_le_one (by positivity)] at sm
  unfold relativeError
  apply le_trans (b:=72*((14*(n:ℝ)^10)^4*(8664/(6/5:ℝ)^n)))
  · gcongr
  rw [show (6/5:ℝ) = 12/11*(11/10) by norm_num,mul_pow (12/11:ℝ) (11/10) n]
  rw [← mul_div_assoc,← mul_div_assoc,← div_div,
    div_le_div_iff_of_pos_right (by positivity),div_le_one (by positivity)]
  linarith only [sm]

end Local470.Smooth
#print axioms Local470.Smooth.prime_rectangles
#print axioms Local470.Smooth.relative_decay

/-! ## Summing over shift pairs -/

namespace Local470.Smooth
open Finset Block Filter

lemma in_near_zero {i : ℤ} {B : ℝ} (h : |(i:ℝ)| ≤ 2*B) :
    i ∈ near 0 B := by
  apply mem_Icc.mpr
  refine ⟨?_,Int.le_floor.mpr (by linarith only [(abs_le.mp h).2])⟩
  apply (Int.cast_le (R:=ℝ)).mp
  linarith only [Int.floor_le (0-2*B),(abs_le.mp h).1]

lemma pair_count {D M h : ℝ} (T : Finset (ℤ × ℤ)) (hp : 0<h)
    (hb : h≤M) (width : M≤D)
    (shifts : ∀ t ∈ T, |(t.1:ℝ)| ≤ M/h ∧ |(t.2:ℝ)| ≤ 4*(D/M)) :
    (T.card:ℝ) ≤ 72*(D/h) := by
  have p := hp.trans_le hb
  have a := (one_le_div hp).mpr hb
  have b := (one_le_div p).mpr width
  have c : 1≤2*(D/M) := by linarith
  have sub : T ⊆ near 0 (M/h) ×ˢ near 0 (2*(D/M)) := by
    intro t ht
    obtain ⟨s,u⟩ := shifts t ht
    exact mem_product.mpr ⟨in_near_zero (by linarith),in_near_zero (by linarith)⟩
  have sz := card_le_card sub
  rw [card_product] at sz
  have sz' : (T.card:ℝ) ≤ ((near 0 (M/h)).card:ℝ)*(near 0 (2*(D/M))).card :=
    by exact_mod_cast sz
  apply sz'.trans
  apply (mul_le_mul (near_card 0 a) (near_card 0 c) (Nat.cast_nonneg _) (by positivity)).trans_eq
  field_simp
  ring

noncomputable def products (n : ℕ) (v : ℝ) (N : ℕ) (t : ℤ × ℤ) :=
  ∑ j ∈ range N, ∑ᶠ i : ℤ, rectangle (weight n) t.1 t.2 (v+j) i

noncomputable def integrals (n : ℕ) (v : ℝ) (N : ℕ) (t : ℤ × ℤ) :=
  ∑ j ∈ range N, target (X n) (D n) (moving (weight n) (X n) t.1 t.2) (v+j)

/-- The total quadrature error from (4) to the integral side of (5).
K = D/h. The error is at most D K (10/11)^n, uniformly in the choice
of shift pairs, interval endpoints, and real weights bounded by one. -/
theorem sum_rectangles :
    ∀ᶠ n in atTop, ∀ (M : ℝ) (T : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → ℝ)
      (v : ℤ → ℝ) (N : ℤ → ℕ),
      (side n:ℝ)≤M → M≤D n → M^2≤4*(X n:ℝ) →
      (∀ t ∈ T, |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M)) →
      (∀ t ∈ T, |ω t|≤1) →
      (∀ t ∈ T, M≤v t.1 ∧ v t.1≤2*M ∧ v t.1+N t.1≤2*M+1) →
      |(∑ t ∈ T, ω t * products n (v t.1) (N t.1) t) -
        ∑ t ∈ T, ω t * integrals n (v t.1) (N t.1) t| ≤
          (D n:ℝ)*((D n:ℝ)/side n) * (1/(11/10:ℝ)^n) := by
  filter_upwards [eventually_ge_atTop 5,relative_decay] with n a sm
  intro M T ω v N hb width scale shifts wt ranges
  have hp : (0:ℝ)<side n := by unfold side Fold470.H; positivity
  have count := pair_count T hp hb width shifts
  have er : 0 ≤ relativeError n := by unfold relativeError; positivity
  rw [← sum_sub_distrib]
  apply le_trans (b:=(T.card:ℝ)*((D n:ℝ)*relativeError n))
  · apply Rotation.abs_sum_bound
    intro t ht
    obtain ⟨d,e⟩ := shifts t ht
    obtain ⟨b,start,last⟩ := ranges t ht
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt t ht)).trans
      (prime_rectangles a hb width scale d e b start last)
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0≤(D n:ℝ)*relativeError n)).trans
  rw [show 72*((D n:ℝ)/side n)*((D n:ℝ)*relativeError n) =
    (D n:ℝ)*((D n:ℝ)/side n)*(72*relativeError n) by ring]
  exact mul_le_mul_of_nonneg_left sm (by positivity)

end Local470.Smooth
#print axioms Local470.Smooth.sum_rectangles

/-! ## The remaining signed prime sum criterion -/

namespace Local470
open Filter Fold470

theorem infinite_of_frequent_small
    (often : ∃ᶠ n in atTop,
      (2 : ℝ)^38 * corr (X n) (D n) (side n) <
        6128 * (D n : ℝ) * (side n : ℝ)^2) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  apply Wide470.infinite
  rw [frequently_atTop]
  intro b
  obtain ⟨n, small, hn⟩ :=
    (often.and_eventually (eventually_ge_atTop (b + 5))).exists
  have le : n ≤ n^10 := Nat.le_self_pow (by decide) _
  refine ⟨k n, by have := k_bounds n; omega, ?_⟩
  intro miss
  obtain ⟨g, x, d⟩ := setup (n := n) (by omega)
  have lower := cost g (S₀_eq _) miss
  rw [x, d] at small
  unfold radius at small lower
  push_cast at small lower
  nlinarith only [small, lower]

end Local470
#print axioms Local470.infinite_of_frequent_small

namespace Local470.Smooth
open Filter Finset

noncomputable def primeSum (n : ℕ) :=
  ∑ i ∈ (region (X n) (D n)).filter Nat.Prime, Real.log i * weight n i

noncomputable def meanSum (n : ℕ) := ∑ i ∈ region (X n) (D n), weight n i

theorem weighted_identity (n : ℕ) :
    primeSum n - meanSum n = corr (X n) (D n) (side n) / (side n:ℝ)^2 := by
  rw [← adjoint_normalized,primeSum,meanSum,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [centered,if_pos hi,weight,sub_mul,ite_mul,zero_mul,one_mul]

/-- It suffices to control the signed weighted prime sum along a cofinal
subsequence, with a fixed constant. This is still a hypothesis. -/
theorem infinite_of_weighted
    (often : ∃ᶠ n in atTop, (2:ℝ)^38 * (primeSum n - meanSum n) < 6128*(D n:ℝ)) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  apply infinite_of_frequent_small
  apply often.mono
  intro n h
  have p : 0 < (side n:ℝ)^2 := by unfold side Fold470.H; positivity
  rwa [weighted_identity,← mul_div_assoc,div_lt_iff₀ p] at h

end Local470.Smooth
#print axioms Local470.Smooth.weighted_identity
#print axioms Local470.Smooth.infinite_of_weighted
