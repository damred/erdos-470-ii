/-
Erdős 470(ii). From twisted prime sums to the quadratic estimate.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

The rational quadratic coefficient permits extraction of a real
logarithmic phase and a periodic factor. Ordinary partial summation
pays for the change in phase across the interval. The high linear
frequencies are bounded directly using the smoothness of the tent.
Mellin.PrefixBounds states the two remaining bounds for prime sums.
-/
import Erdos470Quadratic
import Erdos470Transfer

/-! ## Scale inequalities and summation by parts -/

namespace Local470.Mellin
open Finset Mode Gain Smooth Filter
open scoped ComplexConjugate

noncomputable def scale (n : ℕ) := P n^10
noncomputable def left (n : ℕ) := X n-D n
noncomputable def len (n : ℕ) := 2*D n
noncomputable def quad (x α θ y : ℝ) := -α/x*y^2/2 + θ*y

/-- All the polynomial losses are absorbed by the dyadic separation. -/
structure Large (n : ℕ) : Prop extends Prepared n where
  slack : scale n^2000 ≤ (2:ℝ)^n

lemma eventual : ∀ᶠ n in atTop, Large n := by
  have z := tendsto_pow_const_div_const_pow_of_one_lt 6000000 (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_prepared,z.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n r small
  change (n:ℝ)^6000000/2^n<1 at small
  rw [div_lt_one (by positivity)] at small
  refine ⟨r,?_⟩
  unfold scale P
  rw [← pow_mul,← pow_mul]
  exact small.le

namespace Large
variable {n : ℕ} (u : Large n)
include u

lemma a : 5≤n := u.toPrepared.toReady.a
lemma big : 10≤scale n := u.toPrepared.frame.big
lemma kp : 0<scale n := by linarith [u.big]
lemma one : 1≤scale n := by linarith [u.big]
lemma dp : 0<(D n:ℝ) := u.toPrepared.frame.dp'
lemma hp : 0<(side n:ℝ) := u.toPrepared.hp
lemma eq : (X n:ℝ)=D n*(side n:ℝ) := u.toPrepared.frame.eq
lemma xp : 0<(X n:ℝ) := by rw [u.eq]; exact mul_pos u.dp u.hp
lemma width : (side n:ℝ)≤D n := by exact_mod_cast (dyadic u.a).2.1
lemma short : (D n:ℝ) ≤ (side n:ℝ)^2 :=
  (le_mul_of_one_le_right u.dp.le
    (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤6/5)))).trans (dyadic u.a).2.2.2
lemma away : 2*D n < X n := by
  have a := (dyadic u.a).1
  have t := mul_lt_mul_of_pos_left a u.dp
  rw [← u.eq,mul_comm] at t
  exact_mod_cast t
lemma hbig {j : ℕ} (small : j≤2000) : scale n^j ≤ side n := by
  apply ((pow_le_pow_right₀ u.one small).trans u.slack).trans
  exact_mod_cast (show 2^n≤side n from Nat.pow_le_pow_right (by decide)
    (show n≤m n by unfold m; omega))
lemma dbig {j : ℕ} (small : j≤2000) : scale n^j*side n ≤ D n := by
  apply (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ u.one small).trans u.slack)
    (Nat.cast_nonneg (side n))).trans
  exact_mod_cast (show 2^n*side n≤D n by
    have sz := Gain.large u.a
    have := third_bounds n
    rw [exact_D u.a,side,Fold470.H,m,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))
lemma size : amplitude n ≤ scale n := by
  have := u.toPrepared.frame.size
  change amplitude n ^2 ≤ scale n at this
  nlinarith [u.big]

lemma location {i : ℕ} (h : i≤len n) :
    (X n:ℝ)/2 ≤ left n+i ∧ |((left n+i:ℕ):ℝ)-X n| ≤ D n ∧
    left n+i≤2*X n := by
  have a := u.away
  unfold len at h
  unfold left
  refine ⟨?_,?_,by omega⟩
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show X n ≤ (X n-D n+i)*2 by omega)
  rw [abs_le]
  exact ⟨by linarith only [show (X n:ℝ)≤↑(X n-D n+i)+D n by exact_mod_cast (show X n≤X n-D n+i+D n by omega)],
    sub_le_iff_le_add.mpr (by exact_mod_cast (show X n-D n+i≤D n+X n by omega))⟩

end Large

lemma variation (N : ℕ) (g v : ℕ → ℂ) {Z B : ℝ} (pos : 0≤B)
    (partSum : ∀ j≤N, ‖∑ i∈range j, g i‖ ≤ Z) (unit : ∀ i, ‖v i‖=1)
    (step : ∀ i<N, ‖v (i+1)-v i‖≤B) :
    ‖∑ i∈range N, v i*g i‖ ≤ (1+N*B)*Z := by
  have h := sum_range_by_parts v g N
  simp only [smul_eq_mul] at h
  rw [h,add_mul,one_mul,mul_assoc]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul,unit,one_mul]
    exact partSum N le_rfl
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (B*Z) (fun i hi => ?_))
  · rw [card_range,nsmul_eq_mul]
    have z := (norm_nonneg _).trans (partSum N le_rfl)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
  have a := mem_range.mp hi
  rw [norm_mul]
  exact mul_le_mul (step i (by omega)) (partSum (i+1) (by omega)) (norm_nonneg _) pos

end Local470.Mellin

/-! ## First differences of the centered chirp -/

namespace Local470.Mellin
open Finset Mode Gain Smooth
open scoped ComplexConjugate

lemma jump (x y : ℝ) : ‖e x-e y‖ ≤ 16*|x-y| := by
  rw [show e x-e y=(e (x-y)-1)*e y by rw [sub_mul,one_mul,← e_add,sub_add_cancel],
      norm_mul,norm_e,mul_one]
  exact lipschitz _

lemma reduced (x α θ : ℝ) (i : ℤ) :
    e (quad x α θ i)=e (quad x α (θ-nearInt (θ-α)) i) := by
  have eq : quad x α θ i = quad x α (θ-nearInt (θ-α)) i +
      ((nearInt (θ-α)*i:ℤ):ℝ) := by
    unfold quad
    push_cast
    ring
  rw [eq,e_add,e_int,mul_one]

noncomputable def centeredChirp (n : ℕ) (α : ℝ) (i : ℤ) :=
  (grid (weight n) i:ℂ) * e (quad (X n) α α i)

namespace Large
variable {n : ℕ} (u : Large n)
include u

lemma within {i : ℤ} (h : i ∈ box (X n) (D n)) :
    |(i:ℝ)-X n| ≤ 3*D n := by
  have p := u.toPrepared.frame.dp
  simp only [box,strip,origin,Mode.span,mem_Ico] at h
  exact_mod_cast (show |i-(X n:ℤ)|≤3*D n by rw [abs_le]; omega)

lemma increment {i : ℤ} (hi : i ∈ box (X n) (D n)) {α : ℝ} (a : |α|≤scale n^6) :
    ‖diff (centeredChirp n α) i‖ ≤ 65*scale n^7/side n := by
  have w := u.toPrepared.frame.w
  have xp := u.xp
  have hp := u.hp
  have dp := u.dp
  have kp := u.kp
  have eq : quad (X n) α α ((i+1:ℤ):ℝ) - quad (X n) α α i =
      -α*((i-X n:ℝ)+1/2)/X n := by unfold quad; push_cast; field_simp; ring
  have step : |quad (X n) α α ((i+1:ℤ):ℝ) - quad (X n) α α i|≤
      4*scale n^6/side n := by
    rw [eq,abs_div,abs_mul,abs_neg,abs_of_pos xp]
    have l := u.within hi
    have d : 1≤(D n:ℝ) := by exact_mod_cast u.toPrepared.frame.dp
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul a
      (show |(i-X n:ℝ)+1/2|≤4*D n by rw [abs_le]; constructor <;> linarith [abs_le.mp l])
      (abs_nonneg _) (by positivity)) xp.le)
    rw [u.eq]
    exact le_of_eq (by field_simp)
  have bd := w.2.2 ((i+1:ℤ):ℝ) i
  rw [show ((i+1:ℤ):ℝ)-i=1 by push_cast; ring,abs_one,mul_one] at bd
  have de := jump (quad (X n) α α ((i+1:ℤ):ℝ)) (quad (X n) α α i)
  unfold diff centeredChirp grid
  rw [show (↑(weight n ((i+1:ℤ):ℝ)):ℂ) * e (quad (X n) α α ((i+1:ℤ):ℝ)) -
      (↑(weight n i):ℂ) * e (quad (X n) α α i) =
      (↑(weight n ((i+1:ℤ):ℝ))-↑(weight n (i:ℝ)):ℂ)*e (quad (X n) α α ((i+1:ℤ):ℝ)) +
        ↑(weight n (i:ℝ))*(e (quad (X n) α α ((i+1:ℤ):ℝ))-e (quad (X n) α α i)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_e,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (add_le_add (bd.trans (div_le_div_of_nonneg_right u.size hp.le))
    (mul_le_mul ((w.2.1 _).trans u.size) (de.trans (mul_le_mul_of_nonneg_left step
      (by norm_num))) (norm_nonneg _) kp.le))
  field_simp
  linarith only [one_le_pow₀ u.one (n:=6)]

end Large
end Local470.Mellin

/-! ## Removing high linear frequencies -/

namespace Local470.Mellin
open Finset Mode Gain Smooth
open scoped ComplexConjugate

namespace Large
variable {n : ℕ} (u : Large n)
include u

lemma high {α θ : ℝ} (a : |α|≤scale n^6) (c : |θ-α| ≤ 1/2)
    (big : scale n^50 / side n ≤ |θ-α|) :
    ‖ft (box (X n) (D n)) (chirp (grid (weight n)) (α/X n)) θ‖ ≤ D n/scale n^40 := by
  let T := box (X n) (D n)
  let g := centeredChirp n α
  have hp := u.hp
  have kp := u.kp
  have dp := u.dp
  have prev (i : ℤ) (nz : grid (weight n) (i+1)≠0) : i∈T := by
    have g1 := abs_le.mp (u.toPrepared.frame.w.1 _ nz)
    have l : -2*(D n:ℤ) ≤ i+1-X n := by exact_mod_cast
      (show -2*(D n:ℝ)≤((i+1:ℤ):ℝ)-X n by linarith)
    have r : i+1-(X n:ℤ)≤2*D n := by exact_mod_cast g1.2
    simp only [T,box,strip,origin,Mode.span,mem_Ico]
    omega
  have sf : Within T g := by
    intro i miss
    have h : grid (weight n) i=0 := Classical.byContradiction (fun h => miss (u.toPrepared.frame.within h))
    simp [g,centeredChirp,h]
  have sg : Within T (fun i => g (i+1)) := by
    intro i miss
    have h : grid (weight n) (i+1)=0 := Classical.byContradiction (fun h => miss (prev i h))
    simp [g,centeredChirp,h]
  have e1 : ft T (chirp (grid (weight n)) (α/X n)) θ = ft T g (θ-α) := by
    apply sum_congr rfl
    intro i _
    simp only [g,centeredChirp,chirp,quad,mul_assoc,← e_add]
    ring_nf
  have b := chord (x:=-(θ-α)) (by rwa [abs_neg])
  rw [abs_neg] at b
  rw [e1]
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*(scale n^50/side n))
  apply le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left big (by norm_num : (0:ℝ)≤2)).trans b)
    (norm_nonneg _))
  rw [← norm_mul,← ft_diff sf sg]
  unfold ft
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (65*scale n^7/side n) (fun i hi => by
    rw [norm_mul,norm_e,mul_one]; exact u.increment hi a))
  rw [nsmul_eq_mul,show T=strip _ _ from rfl,strip_card]
  apply le_trans (mul_le_mul_of_nonneg_right u.toPrepared.frame.lengths.1 (by positivity))
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) u.big 3]

end Large
end Local470.Mellin

/-! ## Pair expansion and geometric progression -/

namespace Local470.Mellin
open Finset Mode
open scoped ComplexConjugate

noncomputable def intervalShift (a : ℤ) (L : ℕ) (s : ℤ) :=
  (strip a L).filter fun i => i+s ∈ strip a L

lemma pair_expand (a : ℤ) (L : ℕ) (f : ℤ → ℂ) :
    ‖∑ i∈strip a L, f i‖^2 ≤
      ∑ s∈Icc (-(L:ℤ)) (L:ℤ), ‖∑ i∈intervalShift a L s, f i * conj (f (i+s))‖ := by
  let I := strip a L
  let S := Icc (-(L:ℤ)) (L:ℤ)
  have byRow (i : ℤ) (hi : i∈I) :
      ∑ j∈I, f i*conj (f j) =
      ∑ s∈S, if i+s∈I then f i*conj (f (i+s)) else 0 := by
    rw [← sum_filter]
    apply sum_bij' (fun (j : ℤ) _ => j-i) (fun (s : ℤ) _ => i+s)
    · intro j hj
      simp only [I,strip,mem_Ico] at hi hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [I,strip] using hj⟩
    · exact fun _ h => (mem_filter.mp h).2
    · intro j _
      omega
    · intro s _
      omega
    intro j _
    rw [add_sub_cancel]
  have sum : (∑ i∈I, f i)*conj (∑ i∈I, f i) =
      ∑ s∈S, ∑ i∈intervalShift a L s, f i * conj (f (i+s)) := by
    simp only [map_sum,sum_mul,mul_sum,intervalShift,sum_filter]
    rw [sum_comm (s:=S),sum_comm (s:=I)]
    exact sum_congr rfl byRow
  have t := norm_sum_le S (fun s => ∑ i∈intervalShift a L s, f i * conj (f (i+s)))
  rw [← sum,norm_mul,Complex.norm_conj,← sq] at t
  exact t

lemma progression (θ : ℝ) (a : ℤ) (L : ℕ) (h : |θ| ≤ 1/2) :
    |θ| * ‖∑ i∈strip a L, e (θ*i)‖ ≤ 1 := by
  have z (i : ℕ) : e (θ*↑(a+i))= e (θ*a)*e (θ*i) := by
    rw [← e_add]
    push_cast
    ring_nf
  rw [of_strip]
  simp_rw [z,← mul_sum,norm_mul,norm_e,one_mul,e_pow]
  have g := congrArg norm (geom_sum_mul (e θ) L)
  rw [norm_mul] at g
  have hi := norm_sub_le (e θ^L) 1
  rw [norm_pow,norm_e,one_pow,norm_one] at hi
  nlinarith only [mul_le_mul_of_nonneg_left (chord h) (norm_nonneg (∑ i∈range L, e θ^i)),g,hi]

lemma quadratic_progression (X α θ : ℝ) (a : ℤ) (L : ℕ) (s : ℤ)
    (small : |α*s/X|≤1/2) :
    |α*s/X| * ‖∑ i∈intervalShift a L s, e (quad X α θ i)*conj (e (quad X α θ (i+s)))‖ ≤ 1 := by
  let b := max a (a-s)
  let N := (min (a+L) (a+L-s) - b).toNat
  have eq : intervalShift a L s = strip b N := by
    ext i
    simp only [intervalShift,strip,mem_filter,mem_Ico,b,N]
    omega
  have de (i : ℤ) : e (quad X α θ i)*conj (e (quad X α θ (i+s))) =
      e (α/X*(s:ℝ)^2/2-θ*s) * e ((α*s/X)*i) := by
    rw [e_conj,← e_add,← e_add]
    congr 1
    unfold quad
    ring
  simp_rw [eq,de,← mul_sum,norm_mul,norm_e,one_mul]
  exact progression _ _ _ small

end Local470.Mellin

/-! ## The unweighted quadratic sum -/

namespace Local470.Mellin
open Finset Mode
open scoped ComplexConjugate

namespace Large
variable {n : ℕ} (u : Large n)
include u

lemma weyl {α θ : ℝ} (a : |α|≤scale n^6) (lo : 1/scale n^6 ≤ |α|) (δ : ℤ) :
    ‖∑ j∈range (len n), e (quad (X n) α θ (((left n+j:ℕ):ℝ)-δ))‖ ≤
      D n / scale n^41 := by
  let K := scale n
  let L := len n
  let v := (left n:ℤ)-δ
  let f (i : ℤ) := e (quad (X n) α θ i)
  let S := Icc (-(L:ℤ)) (L:ℤ)
  let T := S.filter (fun (t : ℤ) => |(t:ℝ)| ≤ D n/K^90)
  let g (t : ℤ) := ‖∑ i∈intervalShift v L t, f i * conj (f (i+t))‖
  have kp := u.kp
  have hp := u.hp
  have dp := u.dp
  have xp := u.xp
  have big := u.big
  have one := u.one
  have lp : 1≤(D n:ℝ)/K^90 := (one_le_div (by positivity)).mpr
    ((u.hbig (by decide : 90≤2000)).trans u.width)
  have length : (L:ℝ)=2*D n := by unfold L len; push_cast; rfl
  have card : (S.card:ℝ) ≤ 5*D n := by
    have := u.toPrepared.frame.dp
    rw [show S=Icc (-(L:ℤ)) (L:ℤ) from rfl,Int.card_Icc]
    exact_mod_cast (show ((L:ℤ)+1- -L).toNat≤5*D n by unfold L len; omega)
  have count : (T.card:ℝ) ≤ 6*(D n/K^90) := by
    apply le_trans _ (Block.near_card 0 lp)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro t ht
    exact Smooth.in_near_zero (by linarith only [lp,(mem_filter.mp ht).2])
  have trivial (t : ℤ) : g t ≤ 2*D n := by
    apply (norm_sum_le _ _).trans
    simp only [f,norm_mul,Complex.norm_conj,norm_e,mul_one,sum_const,nsmul_eq_mul]
    rw [← length]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (strip_card _ _))
  have small (t : ℤ) (ht : t∈S) : |α*t/(X n:ℝ)|≤1/2 := by
    have ts : |(t:ℝ)| ≤ 2*D n := by
      rw [← length]
      exact_mod_cast (abs_le.mpr (mem_Icc.mp ht))
    rw [abs_div,abs_of_pos xp,abs_mul]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul a ts (abs_nonneg _) (by positivity)) xp.le)
    rw [u.eq]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right big (show 0≤scale n^6 by positivity),
      u.hbig (by decide : 7≤2000),show 0≤scale n^6 by positivity]
  have saving (t : ℤ) (ht : t∈S) (miss : t∉T) : g t ≤ D n/K^90 := by
    have z : D n/K^90 ≤ |(t:ℝ)| := le_of_lt (lt_of_not_ge (fun e => miss (mem_filter.mpr ⟨ht,e⟩)))
    have eq := quadratic_progression _ _ θ v L t (small t ht)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (1/K^6)*(D n/K^90)/X n)
    apply le_trans _ (show (1:ℝ)≤1/K^6*(D n/K^90)/X n*(D n/K^90) by
      rw [u.eq]
      unfold K
      field_simp
      convert u.dbig (by decide : 186≤2000) using 1)
    apply le_trans _ eq
    simp only [g,f,Int.cast_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [abs_div,abs_mul,abs_of_pos xp]
    exact div_le_div_of_nonneg_right (mul_le_mul lo z (by positivity) (abs_nonneg _)) xp.le
  have iden : ∑ j∈range (len n), e (quad (X n) α θ (((left n+j:ℕ):ℝ)-δ)) = ∑ i∈strip v L, f i := by
    rw [of_strip]
    apply sum_congr rfl
    intro i _
    unfold f v
    push_cast
    ring_nf
  rw [iden]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  apply (pair_expand v L f).trans
  change ∑ t∈S, g t ≤ _
  have sub : T⊆S := filter_subset _ _
  rw [← sum_sdiff sub,add_comm]
  apply le_trans (add_le_add (sum_le_card_nsmul T g _ (fun t _ => trivial t))
    (sum_le_card_nsmul (S \ T) g _ (fun t ht => saving t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2)))
  rw [nsmul_eq_mul,nsmul_eq_mul]
  have count2 := (Nat.cast_le.mpr (card_le_card (show S \ T ⊆ S from sdiff_subset))).trans card
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right count (by positivity : 0≤2*(D n:ℝ)))
    (mul_le_mul_of_nonneg_right count2 (by positivity : 0≤D n/K^90)))
  unfold K
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) big 8]
end Large
end Local470.Mellin

/-! ## Approximating the phase by a Mellin twist -/

namespace Local470.Mellin
open Finset Mode Real

lemma log_gap {i : ℝ} (p : 0 < i) :
    |1/i - (log (i+1)-log i)| ≤ 1/i^2 := by
  have a := log_le_sub_one_of_pos (show 0<(i+1)/i by positivity)
  have b := log_le_sub_one_of_pos (show 0 < i/(i+1) by positivity)
  rw [log_div (by positivity) p.ne'] at a
  rw [log_div p.ne' (by positivity)] at b
  rw [abs_le]
  constructor
  · have u : (i+1)/i-1=1/i := by field_simp; ring
    linarith only [u,a,show 0≤1/i^2 by positivity]
  have u : 1/i + (i/(i+1)-1) ≤ 1/i^2 := by
    field_simp
    linarith
  linarith only [b,u]

noncomputable def slow (X α θ δ i : ℝ) :=
  quad X α θ (i-δ) - (θ*X*log i - α*i)

/-- On our interval the quadratic phase divided by the product of a
Mellin twist and a rational additive character has small variation. -/
theorem derivative {X D h K i δ α θ : ℝ} (hp : 1≤h) (dp : 0<D) (kp : 10≤K)
    (eq : X=D*h) (sq : D≤h^2) (pos : X/2 ≤ i) (span : |i-X|≤D)
    (shift : |δ|≤h) (a : |α|≤K^6) (small : |θ-α|≤K^50/h) (b : |θ|≤K^7) :
    |slow X α θ δ (i+1)-slow X α θ δ i| ≤ 10*K^50/D := by
  have hn : 0<h := by linarith
  have xp : 0<X := eq ▸ mul_pos dp hn
  have ip : 0 < i := by linarith
  have one : 1≤K := by linarith
  have k : 0<K := by linarith
  have a' := a.trans (pow_le_pow_right₀ one (by decide : 6≤50))
  have b' := b.trans (pow_le_pow_right₀ one (by decide : 7≤50))
  have dx : D≤X := eq.symm ▸ le_mul_of_one_le_right dp.le hp
  have e1 : |α*(δ-1/2)/X| ≤ 2*K^50/D := by
    rw [abs_div,abs_of_pos xp,abs_mul]
    have z : |δ-1/2|≤2*h := by rw [abs_le]; constructor <;> linarith [abs_le.mp shift]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul a' z (abs_nonneg _) (by positivity)) xp.le)
    rw [eq]
    exact le_of_eq (by field_simp)
  have e2 : |α*(i-X)^2/(X*i)| ≤ 2*K^50/D := by
    rw [abs_div,abs_of_pos (mul_pos xp ip),abs_mul,abs_pow]
    apply le_trans (div_le_div₀ (by positivity)
      (mul_le_mul a' (pow_le_pow_left₀ (abs_nonneg _) span 2) (by positivity) (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left pos xp.le))
    rw [eq]
    field_simp
    linarith only [sq]
  have e3 : |(θ-α)*(i-X)/i| ≤ 2*K^50/D := by
    rw [abs_div,abs_of_pos ip,abs_mul]
    apply le_trans (div_le_div₀ (by positivity) (mul_le_mul small span (abs_nonneg _)
      (by positivity)) (by positivity) pos)
    rw [eq]
    field_simp
    linarith only [sq]
  have e4 : |θ*X*(1/i-(log (i+1)-log i))| ≤ 4*K^50/D := by
    rw [abs_mul,abs_mul,abs_of_pos xp]
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right b' xp.le)
      ((log_gap ip).trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) pos 2))) (abs_nonneg _) (by positivity))
    field_simp
    linarith only [dx]
  have form : slow X α θ δ (i+1)-slow X α θ δ i =
      α*(δ-1/2)/X-α*(i-X)^2/(X*i)+(θ-α)*(i-X)/i+θ*X*(1/i-(log (i+1)-log i)) := by
    unfold slow quad
    field_simp
    ring
  rw [form]
  apply le_trans ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add e1 e2)) e3)) e4))
  exact le_of_eq (by ring)
end Local470.Mellin

/-! ## The two prime sums and the variation loss -/

namespace Local470.Mellin
open Finset Mode Real

noncomputable def primeLog (j : ℕ) := if j.Prime then log (j:ℝ) else 0
noncomputable def intervalSum (n L : ℕ) (f : ℕ → ℂ) :=
  ∑ j∈range L, f (left n+j)

/-- The two estimates needed for the prime weights in the window. -/
structure PrefixBounds (n : ℕ) : Prop where
  plain : ∀ L≤len n, ‖intervalSum n L (fun j => (primeLog j:ℂ)-1)‖ ≤ D n/scale n^300
  twist : ∀ (q : ℕ) (a : ℤ) (t : ℝ), 0<q → (q:ℝ)≤scale n^6 →
    scale n^200*side n≤ |t| → |t|≤scale n^7*X n →
    ∀ L≤len n, ‖intervalSum n L (fun j => primeLog j * e (t*log j-a/(q:ℝ)*j))‖ ≤
      D n/scale n^150

lemma weighted {n : ℕ} (u : Large n) (δ : ℤ) {α θ : ℝ}
    (hd : |(δ:ℝ)| ≤ side n) (a : |α|≤scale n^6) (small : |θ-α|≤scale n^50/side n)
    (b : |θ|≤scale n^7)
    (h : ∀ L≤len n, ‖intervalSum n L (fun j =>
      primeLog j * e (θ*X n*log j-α*j))‖ ≤ D n/scale n^150) :
    ‖intervalSum n (len n) (fun j => primeLog j * e (quad (X n) α θ (j-δ)))‖ ≤
      D n/scale n^41 := by
  let v (i : ℕ) := e (slow (X n) α θ δ (left n+i))
  let g (i : ℕ) := (primeLog (left n+i):ℂ) * e (θ*X n*log (left n+i)-α*((left n+i:ℕ):ℝ))
  have kp := u.kp
  have dp := u.dp
  have hp := u.hp
  have x (i : ℕ) : v i * g i =
      primeLog (left n+i)*e (quad (X n) α θ (((left n+i:ℕ):ℝ)-δ)) := by
    unfold v g slow
    push_cast
    rw [mul_left_comm,← e_add,sub_add_cancel]
  have bd (i : ℕ) (hi : i<len n) : ‖v (i+1)-v i‖≤160*scale n^50/D n := by
    have l := u.location hi.le
    have est := derivative (by exact_mod_cast u.toPrepared.frame.hp : (1:ℝ)≤side n)
      u.dp u.big u.eq u.short l.1 (by simpa only [Nat.cast_add] using l.2.1) hd a small b
    unfold v
    rw [Nat.cast_add i 1,Nat.cast_one,← add_assoc]
    apply (jump _ _).trans
    exact (mul_le_mul_of_nonneg_left est (by norm_num : (0:ℝ)≤16)).trans_eq (by ring)
  have prefixEst (L : ℕ) (le : L≤len n) : ‖∑ i∈range L,g i‖≤D n/scale n^150 := by
    simpa only [g,intervalSum,Nat.cast_add] using h L le
  unfold intervalSum
  simp_rw [← x]
  apply (variation (len n) g v (by positivity) prefixEst (fun _ => norm_e _) bd).trans
  unfold len
  push_cast
  field_simp
  have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) u.big 3
  have one := one_le_pow₀ (n:=50) u.one
  have e1 := pow_le_pow_right₀ u.one (by decide : 53≤109)
  linarith only [e1,one,mul_le_mul_of_nonneg_right big (show 0≤scale n^50 by positivity)]

end Local470.Mellin

/-! ## Low frequencies with and without a quadratic term -/

namespace Local470.Mellin
open Finset Mode Real

def admissible (K α : ℝ) := |α|≤K^6 ∧ (α=0 ∨ 1/K^6≤ |α|) ∧
  ∃ (q : ℕ) (a : ℤ), 0<q ∧ (q:ℝ)≤K^6 ∧ α=a/(q:ℝ)

noncomputable def target (n : ℕ) (δ : ℤ) (α θ : ℝ) :=
  intervalSum n (len n) (fun j => ((primeLog j:ℂ)-1) * e (quad (X n) α θ (j-δ)))

namespace Large
variable {n : ℕ} (u : Large n)
include u

lemma slow_zero (h : PrefixBounds n) (δ : ℤ) {θ : ℝ} (low : |θ|≤scale n^200/D n) :
    ‖target n δ 0 θ‖ ≤ D n/scale n^40 := by
  let g (i : ℕ) := (primeLog (left n+i):ℂ)-1
  let v (i : ℕ) := e (quad (X n) 0 θ (((left n+i:ℕ):ℝ)-δ))
  have kp := u.kp
  have dp := u.dp
  have d (i : ℕ) (_hi : i<len n) : ‖v (i+1)-v i‖≤16*(scale n^200/D n) := by
    apply (jump _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ low
    apply le_of_eq
    congr 1
    unfold quad
    push_cast
    ring
  have eq : target n δ 0 θ = ∑ i∈range (len n), v i*g i :=
    sum_congr (s₁:=range (len n)) rfl fun i _ => mul_comm (g i) (v i)
  rw [eq]
  apply (variation (len n) g v (by positivity) h.plain (fun _ => norm_e _) d).trans
  unfold len
  push_cast
  field_simp
  have m := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) u.big 2)
    (show 0≤scale n^200 by positivity)
  linarith only [m,one_le_pow₀ u.one (n:=200),pow_le_pow_right₀ u.one (by decide : 202≤260)]

lemma linear_trivial (δ : ℤ) {θ : ℝ} (b : |θ|≤1/2) (low : scale n^200/D n ≤ |θ|) :
    ‖intervalSum n (len n) (fun j => e (quad (X n) 0 θ (j-δ)))‖ ≤
      D n / scale n^41 := by
  let v := (left n:ℤ)-δ
  have kp := u.kp
  have dp := u.dp
  have h := progression θ v (len n) b
  have iden : intervalSum n (len n) (fun j => e (quad (X n) 0 θ (j-δ))) =
      ∑ i∈strip v (len n), e (θ*i) := by
    rw [of_strip,intervalSum]
    apply sum_congr rfl
    intro i _
    unfold v quad
    push_cast
    ring_nf
  rw [iden]
  apply le_of_mul_le_mul_left _ (by positivity : 0<scale n^200/D n)
  apply le_trans ((mul_le_mul_of_nonneg_right low (norm_nonneg _)).trans h)
  field_simp
  exact one_le_pow₀ u.one

lemma near (h : PrefixBounds n) {δ : ℤ} (hd : |(δ:ℝ)| ≤ side n)
    {α θ : ℝ} (a : admissible (scale n) α) (c : |θ-α|≤1/2)
    (small : |θ-α|≤scale n^50/side n) :
    ‖target n δ α θ‖ ≤ D n / scale n^40 := by
  have kp := u.kp
  have hp := u.hp
  have dp := u.dp
  have xp := u.xp
  have e1 : (scale n)^6 + 1/2 ≤ scale n^7 := by
    linarith only [one_le_pow₀ u.one (n:=6),mul_le_mul_of_nonneg_right u.big
      (show 0≤scale n^6 by positivity)]
  have b : |θ|≤scale n^7 := by
    have := abs_sub_le θ α 0
    rw [sub_zero,sub_zero] at this
    linarith only [this,c,a.1,e1]
  have z : α≠0 → scale n^200/D n ≤ |θ| := by
    intro nz
    have lo := a.2.1.resolve_left nz
    have r : scale n^50/side n + scale n^200/D n ≤ 1/scale n^6 := by
      have l : scale n^50/side n ≤ 1/scale n^7 := by field_simp; exact u.hbig (by decide)
      have m : scale n^200/D n ≤ 1/scale n^7 := by
        field_simp
        exact (u.hbig (by decide : 207≤2000)).trans u.width
      apply (add_le_add l m).trans
      field_simp
      linarith only [u.big]
    have := abs_sub_le α θ 0
    rw [sub_zero,sub_zero,abs_sub_comm] at this
    linarith only [this,r,lo,small]
  by_cases large : scale n^200/D n ≤ |θ|
  · have l : scale n^200*side n≤ |θ*X n| := by
      rw [abs_mul,abs_of_pos xp,u.eq]
      apply le_trans _ (mul_le_mul_of_nonneg_right large (by positivity : 0≤(D n:ℝ)*side n))
      exact le_of_eq (by field_simp)
    have r : |θ*X n|≤scale n^7*X n := by
      rw [abs_mul,abs_of_pos xp]
      exact mul_le_mul_of_nonneg_right b xp.le
    obtain ⟨q,j,qp,le,eq⟩ := a.2.2
    have twist := h.twist q j (θ*X n) qp le l r
    rw [← eq] at twist
    have prime := weighted u δ hd a.1 small b twist
    have reg : ‖intervalSum n (len n) (fun j => e (quad (X n) α θ (j-δ)))‖ ≤
        D n/scale n^41 := by
      rcases a.2.1 with h0|lo
      · rw [h0] at c ⊢
        rw [sub_zero] at c
        exact u.linear_trivial δ c large
      exact u.weyl a.1 lo δ
    unfold target
    simp only [intervalSum,sub_mul,one_mul,sum_sub_distrib]
    apply (norm_sub_le _ _).trans
    apply (add_le_add prime reg).trans
    field_simp
    linarith only [u.big]
  have a0 := Classical.byContradiction (fun h => large (z h))
  rw [a0]
  exact u.slow_zero h δ (le_of_not_ge large)

end Large
end Local470.Mellin

/-! ## Translating the triangular average -/

namespace Local470.Mellin
open Finset Mode Gain Smooth
open scoped ComplexConjugate

namespace Large
variable {n : ℕ} (u : Large n)
include u

lemma translate {δ : ℤ} (hd : |δ|≤side n) (α θ : ℝ) :
    ∑ i∈box (X n) (D n), (Cube.base n (i+δ):ℂ)*e (quad (X n) α θ i) =
      target n δ α θ := by
  let loc (j : ℕ) := (left n:ℤ)+j-δ
  let T := (range (len n)).image loc
  have x := u.away
  have w := (dyadic u.a).2.1
  have spine (j : ℕ) (hj : j∈range (len n)) : left n+j∈region (X n) (D n) := by
    rw [region,mem_Ico,left]
    rw [mem_range,len] at hj
    omega
  have sub : T⊆box (X n) (D n) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range,len] at hj
    simp only [box,strip,origin,Mode.span,mem_Ico,loc,left]
    rw [abs_le] at hd
    omega
  have empty (i : ℤ) (_hi : i∈box (X n) (D n)) (miss : i∉T) : Cube.base n (i+δ)=0 := by
    by_contra nz
    have mem := Cube.base_on u.a _ nz
    rw [Cube.interval,mem_Ico] at mem
    apply miss
    refine mem_image.mpr ⟨(i+δ-left n).toNat,?_,?_⟩
    · rw [mem_range,len,left]
      omega
    unfold loc left
    omega
  rw [← sum_subset sub (by intro i hi m; rw [empty i hi m,Complex.ofReal_zero,zero_mul]),
    show T=(range (len n)).image loc from rfl,sum_image (by
      intro i _ j _ eq
      unfold loc at eq
      omega),target,intervalSum]
  apply sum_congr rfl
  intro i hi
  have eq : (loc i+δ).toNat=left n+i := by unfold loc; omega
  simp only [Cube.base,eq,centered,if_pos (spine i hi),primeLog,loc,Int.cast_sub,
    Int.cast_add,Int.cast_natCast,Nat.cast_add,Complex.ofReal_sub,Complex.ofReal_one]

lemma from_near (h : PrefixBounds n) {α θ : ℝ} (a : admissible (scale n) α)
    (c : |θ-α|≤1/2) (small : |θ-α|≤scale n^50/side n) :
    ‖∑ i∈box (X n) (D n), (weight n i:ℂ)*e (quad (X n) α θ i)‖ ≤ D n/scale n^40 := by
  let V := range (side n) ×ˢ range (side n)
  let T := box (X n) (D n)
  have non : 0 < (V.card:ℝ) := by
    unfold V
    rw [card_product,card_range]
    have := u.toPrepared.frame.hp
    positivity
  let v (i : ℤ) := e (quad (X n) α θ i)
  let d (z : ℕ × ℕ) : ℤ := (z.2:ℤ)-z.1
  have eq : ∑ i∈T,(weight n i:ℂ)*v i =
      (∑ z∈V, ∑ i∈T,(Cube.base n (i+d z):ℂ)*v i)/(V.card:ℂ) := by
    rw [sum_comm (s:=V),sum_div]
    apply sum_congr rfl
    intro i _
    simp only [Cube.weight_eq u.a,Cube.smooth,Cube.avg,Cube.shift,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_natCast,← sum_mul,V,d,div_mul_eq_mul_div]
  change ‖∑ i∈T,(weight n i:ℂ)*v i‖ ≤ _
  rw [eq,norm_div,Complex.norm_natCast,div_le_iff₀ non,mul_comm,← nsmul_eq_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_card_nsmul
  intro z hz
  have h1 := mem_range.mp (mem_product.mp hz).1
  have h2 := mem_range.mp (mem_product.mp hz).2
  have gap : |d z|≤side n := by unfold d; rw [abs_le]; omega
  rw [show (∑ i∈T,(Cube.base n (i+d z):ℂ)*v i) = target n (d z) α θ from
    u.translate gap α θ]
  exact u.near h (by exact_mod_cast gap) a c small

lemma reduce (h : PrefixBounds n) {α : ℝ} (a : admissible (scale n) α) (θ : ℝ) :
    ‖ft (box (X n) (D n)) (chirp (grid (weight n)) (α/X n)) θ‖ ≤ D n/scale n^40 := by
  let y := θ-nearInt (θ-α)
  have c : |y-α|≤1/2 := by
    rw [show y-α=θ-α-nearInt (θ-α) by unfold y; ring]
    exact close _
  have repr (x : ℝ) : ft (box (X n) (D n)) (chirp (grid (weight n)) (α/X n)) x =
      ∑ i∈box (X n) (D n), (weight n i:ℂ)*e (quad (X n) α x i) := by
    apply sum_congr rfl
    intro i _
    simp only [quad,chirp,grid,mul_assoc,← e_add,neg_div]
  rw [repr]
  simp_rw [reduced (X n) α θ]
  rcases le_total |y-α| (scale n^50/side n) with lo|hi
  · exact u.from_near h a c lo
  rw [← repr]
  exact u.high a.1 c hi

end Large
end Local470.Mellin

/-! ## Rational parameters and the infinitude deduction -/

namespace Local470.Mellin
open Finset Mode Gain Smooth Filter

lemma fraction {K : ℝ} (big : 10≤K) {z : ℤ × ℤ} (hz : z∈slopes K) :
    admissible K ((z.2:ℝ)/z.1) := by
  obtain ⟨q,a⟩ := z
  have kp : 0<K := by linarith
  have one : 1≤K := by linarith
  have bound (i : ℤ) (hi : i∈Block.near 0 (K^5)) : |(i:ℝ)| ≤ K^6 := by
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have low := (Int.lt_floor_add_one (0-2*K^5)).trans_le
      (add_le_add (Int.cast_le (R:=ℝ) |>.mpr l) le_rfl)
    have high := Int.le_floor.mp r
    rw [abs_le]
    constructor <;> linarith only [low,high,mul_le_mul_of_nonneg_right big
      (show 0≤K^5 by positivity),one_le_pow₀ (n:=5) one]
  have qa := bound q (mem_product.mp hz).1
  have aa := bound a (mem_product.mp hz).2
  have pos (i : ℤ) (hi : i≠0) : 1≤ |(i:ℝ)| := by
    exact_mod_cast not_lt.mp (mt Int.abs_lt_one_iff.mp hi)
  change admissible K ((a:ℝ)/q)
  by_cases zero : q=0
  · rw [zero,Int.cast_zero,div_zero]
    exact ⟨by rw [abs_zero]; positivity,.inl rfl,1,0,by decide,by
      simp only [Nat.cast_one]; exact one_le_pow₀ one,by simp⟩
  have q1 := pos q zero
  refine ⟨?_,?_,q.natAbs,(if q<0 then -a else a),Int.natAbs_pos.mpr zero,?_,?_⟩
  · rw [abs_div]
    exact (div_le_self (abs_nonneg _) q1).trans aa
  · by_cases eq : a=0
    · exact .inl (by simp [eq])
    right
    rw [abs_div]
    exact div_le_div₀ (abs_nonneg _) (pos a eq) (by linarith) qa
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact qa
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    split
    · next neg =>
        rw [Int.cast_neg,abs_of_neg (by exact_mod_cast neg : (q:ℝ)<0),neg_div_neg_eq]
    next nn => rw [abs_of_nonneg (by exact_mod_cast (not_lt.mp nn) : 0≤(q:ℝ))]

theorem quadratic {n : ℕ} (u : Large n) (h : PrefixBounds n) : QuadraticInput n := by
  intro z hz θ
  exact u.reduce h (fraction u.big hz) θ

theorem erdos_470_ii (h : ∃ᶠ n in atTop, PrefixBounds n) : Set.Infinite Erdos470.PrimitiveWeird :=
  Mode.erdos_470_ii ((h.and_eventually eventual).mono (fun _ z => quadratic z.2 z.1))

theorem family (h : ∀ᶠ n in atTop, PrefixBounds n) :
    ∀ᶠ n : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      Erdos470.PrimitiveWeird (2^n*p*q) :=
  Mode.family ((h.and eventual).mono (fun _ z => quadratic z.2 z.1))

end Local470.Mellin
#print axioms Local470.Mellin.Large.weyl
#print axioms Local470.Mellin.derivative
#print axioms Local470.Mellin.quadratic
#print axioms Local470.Mellin.erdos_470_ii
#print axioms Local470.Mellin.family
