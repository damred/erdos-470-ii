/-
Erdős 470(ii). A quadratic-sum criterion independent of the U³ theorem.
SPDX-License-Identifier: Apache-2.0

The argument uses the discrete estimates of Erdos470Modes and Erdos470Arcs.
Layout.cover and Layout.overlap control changes of variables on the grid.
The resulting bound supplies the Type II input. Frequency zero supplies
the mean needed by Type I. Mode.erdos_470_ii assumes QuadraticInput for
arbitrarily large n. Erdos470Mellin reduces this estimate to bounds on prime sums.
-/
module

public import Erdos470Arcs

@[expose] public section

/-! ## Multiplicity and coverage of the shifted rows -/

namespace Local470.Mode
open Finset Block

structure Layout (X D h A M : ℕ) (R B : ℝ) : Prop where
  big : 10≤R
  lo : R^10≤h
  wide : (h:ℝ)≤D
  aspect : Aspect A B (R^10) X D
  rows : (A:ℝ)*h=M
  cols : B*M=D
  thick : (D:ℝ)*R^7≤(M:ℝ)*h

noncomputable def touches (X D h : ℕ) (R : ℝ) (d m : ℕ) :=
  (shifts D).filter (fun (s : ℤ) => D/R^3 ≤ (s:ℝ) ∧ |d*(X:ℝ)/m-s|≤h/R^10)

namespace Layout
variable {X D h A M : ℕ} {R B : ℝ} (g : Layout X D h A M R B)
include g

lemma rp : 0<R := by linarith [g.big]
lemma one : 1≤R := by linarith [g.big]
lemma wideA : R^80≤A := by simpa only [← pow_mul] using g.aspect.wide
lemma wideB : R^80≤B := by simpa only [← pow_mul] using g.aspect.tall
lemma hp : 0 < (h:ℝ) := lt_of_lt_of_le (pow_pos g.rp _) g.lo
lemma dp : 0 < (D:ℝ) := g.hp.trans_le g.wide
lemma ap : 0 < (A:ℝ) := lt_of_lt_of_le (pow_pos g.rp _) g.wideA
lemma mp : 0 < (M:ℝ) := by rw [← g.rows]; exact mul_pos g.ap g.hp
lemma bp : 1≤B := (one_le_pow₀ g.one).trans g.wideB

lemma cover (eq : (X:ℝ)=D*h) {d m : ℕ} (u : d∈range A) (v : m∈Ico M (M+M))
    (large : A/R^2 ≤ (d:ℝ)) :
    h/R^10/2 ≤ ((touches X D h R d m).card:ℝ) := by
  let L := (h:ℝ)/R^10
  let z := d*(X:ℝ)/m
  have p := g.rp
  have a := g.ap
  have b := g.dp
  have c := g.hp
  have w := g.mp
  have low : (M:ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp v).1
  have high : (m:ℝ) ≤ 2*M := by
    exact_mod_cast (show m≤2*M by have := (mem_Ico.mp v).2; omega)
  have mp := w.trans_le low
  have big := g.big
  have zs : (D:ℝ)/R^3 ≤ z := by
    unfold z
    rw [eq]
    apply le_trans _ (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right large (by positivity : 0≤(D:ℝ)*h)) mp high)
    rw [← g.rows]
    field_simp
    linarith
  have zu : z≤D := by
    unfold z
    have d1 : (d:ℝ)≤A := by exact_mod_cast (mem_range.mp u).le
    rw [eq,div_le_iff₀ mp]
    exact (mul_le_mul_of_nonneg_right d1 (by positivity : 0≤(D:ℝ)*h)).trans
      ((show (A:ℝ)*(D*h)=D*(M:ℝ) by rw [← g.rows]; ring).trans_le
        (mul_le_mul_of_nonneg_left low b.le))
  have lp : 1≤L := (one_le_div (by positivity)).mpr g.lo
  have lu : L ≤ D := (div_le_self c.le (one_le_pow₀ g.one)).trans g.wide
  have cover : ∀ i∈range ⌊L⌋₊, ⌈z⌉+(i:ℤ) ∈ touches X D h R d m := by
    intro i hi
    have ma : z≤((⌈z⌉+(i:ℤ):ℤ):ℝ) := by
      push_cast
      exact (Int.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
    have mi : ((⌈z⌉+(i:ℤ):ℤ):ℝ)≤z+L := by
      have l : (i:ℝ)+1≤L := (show (i:ℝ)+1≤⌊L⌋₊ by exact_mod_cast mem_range.mp hi).trans
        (Nat.floor_le (by linarith))
      push_cast
      linarith only [l,Int.ceil_lt_add_one z]
    have pos := (lt_of_lt_of_le (by positivity : (0:ℝ)<D/R^3) (zs.trans ma))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,zs.trans ma,?_⟩
    · exact Int.add_one_le_of_lt (by exact_mod_cast pos : (0:ℤ)<⌈z⌉+(i:ℤ))
    · exact_mod_cast (show ((⌈z⌉+(i:ℤ):ℤ):ℝ)≤2*D by linarith)
    change |z-((⌈z⌉+(i:ℤ):ℤ):ℝ)| ≤ L
    rw [abs_le]
    constructor <;> linarith
  have card := card_le_card_of_injOn (fun (i : ℕ) => ⌈z⌉+(i:ℤ)) cover
    (by intro i _ j _ e; exact Int.ofNat_injective (add_left_cancel e))
  rw [card_range] at card
  apply le_trans _ (Nat.cast_le.mpr card)
  have k : (1:ℝ)≤⌊L⌋₊ := by exact_mod_cast Nat.floor_pos.mpr lp
  change L/2 ≤ _
  linarith only [k,Nat.lt_floor_add_one L]

lemma overlap (d : ℕ) (s : ℤ) :
    (((Ico M (M+M)).filter (fun m => s∈touches X D h R d m)).card:ℝ) ≤
      6*((M:ℝ)*h/(D*R^7)) := by
  have dp := g.dp
  have rp := g.rp
  have hp := g.hp
  have mp := g.mp
  have big := (one_le_div (by positivity : 0<(D:ℝ)*R^7)).mpr g.thick
  apply le_trans _ (near_card (d*(X:ℝ)/s) big)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ)) _ (by intro i _ j _ e; exact Int.ofNat_injective e)
  intro m hm
  obtain ⟨mem,hit⟩ := mem_filter.mp hm
  obtain ⟨_,ss,u⟩ := mem_filter.mp hit
  have sp : 0<(s:ℝ) := lt_of_lt_of_le (by positivity) ss
  have small : (m:ℝ) ≤ 2*M := by
    exact_mod_cast (show m≤2*M by have := (mem_Ico.mp mem).2; omega)
  have v := mp.trans_le (show (M:ℝ)≤m by exact_mod_cast (mem_Ico.mp mem).1)
  have a : |(m:ℝ)-d*(X:ℝ)/s| ≤ 2*((M:ℝ)*h/(D*R^7)) := by
    rw [abs_sub_comm,show d*(X:ℝ)/s-m=(d*(X:ℝ)/m-s)*m/s by field_simp,
      abs_div,abs_mul,abs_of_pos v,abs_of_pos sp]
    apply le_trans (div_le_div₀ (by positivity)
      (mul_le_mul u small v.le (by positivity)) (by positivity) ss)
    exact le_of_eq (by field_simp)
  have l := abs_le.mp a
  apply mem_Icc.mpr
  rw [Int.le_floor,Int.cast_natCast]
  refine ⟨?_,by linarith⟩
  apply Int.cast_le (R:=ℝ) |>.mp
  rw [Int.cast_natCast]
  linarith only [l.1,Int.floor_le (d*(X:ℝ)/s-2*((M:ℝ)*h/(D*R^7)))]

end Layout
end Local470.Mode

/-! ## An averaged bound for each row -/

namespace Local470.Mode
open Finset Block Bilinear

noncomputable def charge (W : ℝ → ℝ) (X D h : ℕ) (R B : ℝ) (d m : ℕ) :=
  ∑ s∈touches X D h R d m, hitMass W X D (R^10) B s d

lemma charge_nn (W : ℝ → ℝ) (X D h : ℕ) (R B : ℝ) (d m : ℕ) :
    0 ≤ charge W X D h R B d m := sum_nonneg (fun _ _ => hit_nn _ _ _ _ _ _ _)

namespace Layout
variable {W : ℝ → ℝ} {X D h A M : ℕ} {S R B : ℝ} (g : Layout X D h A M R B)
  (f : Frame W X D h S (R^10))
include g f

lemma charged (small : S^4 ≤ R) (c : Cancellation W X D (R^10)) :
    ∑ d∈range A, ∑ m∈Ico M (M+M), charge W X D h R B d m ≤
      90*(A:ℝ)*(period D:ℝ)*D*M*h/R^16 := by
  have rp := g.rp
  have dp := g.dp
  let C := 6*((M:ℝ)*h/(D*R^7))
  have pos : 0≤C := by unfold C; positivity
  have agg : ∑ s∈shifts D, ∑ d∈range A, hitMass W X D (R^10) B s d ≤
      15*A*(period D:ℝ)*D^2/R^9 := by
    apply (f.hit_total g.aspect c).trans
    have le : 1/((R^10)^7) ≤ 1/R^9 := by
      rw [← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ g.one (by decide))
    apply le_trans (b:=(A:ℝ)*((period D:ℝ)*D^2/R^9)+
      2*D*(A/R^10*((period D:ℝ)*(7*D*R))))
    · apply add_le_add
      · rw [div_eq_mul_one_div,div_eq_mul_one_div _ (R^9)]
        gcongr
      gcongr
    exact le_of_eq (by field_simp; ring)
  apply le_trans (b:=C*∑ s∈shifts D, ∑ d∈range A, hitMass W X D (R^10) B s d)
  · rw [sum_comm (s:=shifts D),mul_sum]
    apply sum_le_sum
    intro d _
    unfold charge touches
    simp only [sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro s hs
    have eq (m : ℕ) : (D/R^3 ≤ (s:ℝ) ∧ |d*(X:ℝ)/m-s|≤h/R^10) ↔
        s∈touches X D h R d m := by simp [touches,hs]
    simp_rw [eq]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (g.overlap d s) (hit_nn _ _ _ _ _ _ _)
  apply le_trans (mul_le_mul_of_nonneg_left agg pos)
  unfold C
  apply le_of_eq
  field_simp
  ring

lemma average (small : S^4≤R) (away : 2*(D:ℝ)<X)
    {d m : ℕ} (u : d∈range A) (v : m∈Ico M (M+M)) :
    |row W X D B d m| ≤
      (if (d:ℝ)<A/R^2 then 48*D*B*R else 0) +
       2000*D*B/R^7 + 24*B*R^10/(h*period D) * charge W X D h R B d m := by
  have rp := g.rp
  have hp := g.hp
  have dp := g.dp
  have bp : 0<B := by linarith [g.bp]
  have np : 0<(period D:ℝ) := by exact_mod_cast f.lengths.2.2
  have mp := g.mp.trans_le (show (M:ℝ)≤m by exact_mod_cast (mem_Ico.mp v).1)
  have size : B*m≤2*D := by
    have h1 : (m:ℝ)≤2*M := by exact_mod_cast (show m≤2*M by have := (mem_Ico.mp v).2; omega)
    rw [← g.cols]
    linarith only [mul_le_mul_of_nonneg_left h1 bp.le]
  have nn := charge_nn W X D h R B d m
  split
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    unfold row
    apply le_trans (b:=((offsets B).card:ℝ)*(R*(4*D)))
    · apply Rotation.abs_sum_bound
      intro t _
      have l := intervalIntegral.norm_integral_le_of_norm_le_const
        (f:=moving W X d t m) (a:=(X:ℝ)-2*D) (b:=(X:ℝ)+2*D) (C:=R)
        (fun z _ => by rw [Real.norm_eq_abs]; exact (f.w.four _ _ _ _).trans small)
      rwa [Real.norm_eq_abs, show (X:ℝ)+2*D-(X-2*D)=4*D by ring,
        abs_of_pos (mul_pos (by norm_num) dp)] at l
    exact (mul_le_mul_of_nonneg_right (Mode.length g.bp) (by positivity : 0≤R*(4*D))).trans_eq
      (by ring)
  next large =>
    rw [zero_add]
    let T := touches X D h R d m
    have each (s : ℤ) (hs : s∈T) := f.row_bound g.big g.bp small g.lo away mp size
      (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2
    have h1 : ((T.card:ℝ)) * (|row W X D B d m| - 2000*D*B/R^7) ≤
        (12*B/period D)*charge W X D h R B d m := by
      rw [charge,mul_sum,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro s hs
      rw [sub_le_iff_le_add,div_mul_eq_mul_div]
      exact each s hs
    rw [add_comm,← sub_le_iff_le_add]
    by_cases z : |row W X D B d m| - 2000*D*B/R^7 ≤ 0
    · exact z.trans (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0<(h:ℝ)/R^10/2)
    apply le_trans ((mul_le_mul_of_nonneg_right (g.cover f.eq u v (le_of_not_gt large))
      (le_of_not_ge z)).trans h1)
    exact le_of_eq (by field_simp; ring)

end Layout
end Local470.Mode

/-! ## The complete signed sum -/

namespace Local470.Mode.Layout
open Finset Block Bilinear

variable {W : ℝ → ℝ} {X D h A M : ℕ} {S R B : ℝ} (g : Layout X D h A M R B)
  (f : Frame W X D h S (R^10))

lemma early (g : Layout X D h A M R B) :
    (((range A).filter (fun (d : ℕ) => (d:ℝ)<A/R^2)).card:ℝ)≤2*A/R^2 := by
  have p := g.rp
  have l : 1≤(A:ℝ)/R^2 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ g.one (by decide : 2≤80)).trans g.wideA)
  have sub : (range A).filter (fun (d : ℕ) => (d:ℝ)<A/R^2) ⊆ range (⌊(A:ℝ)/R^2⌋₊+1) :=
    fun d hd => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hd).2.le))
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  rw [card_range,Nat.cast_add,Nat.cast_one,mul_div_assoc]
  linarith only [l,Nat.floor_le (by positivity : 0≤(A:ℝ)/R^2)]

include g f

theorem row_total (small : S^4 ≤ R) (away : 2*(D:ℝ)<X)
    (c : Cancellation W X D (R^10)) :
    ∑ d∈range A, ∑ m∈Ico M (M+M), |row W X D B d m| ≤
      5000*(M:ℝ)*D*A*B/R := by
  have rp := g.rp
  have hp := g.hp
  have dp := g.dp
  have ap := g.ap
  have mp := g.mp
  have bp : 0<B := by linarith [g.bp]
  have np : 0<(period D:ℝ) := by exact_mod_cast f.lengths.2.2
  have first : ∑ d∈range A, ∑ _m∈Ico M (M+M),
      (if (d:ℝ)<A/R^2 then 48*D*B*R else 0) ≤ 96*(M:ℝ)*D*A*B/R := by
    rw [sum_comm]
    simp only [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g.early
      (by positivity : 0≤48*D*B*R)) mp.le)
    exact le_of_eq (by field_simp; ring)
  have second : ∑ _d∈range A, ∑ _m∈Ico M (M+M), 2000*D*B/R^7 ≤ 2000*(M:ℝ)*D*A*B/R := by
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,card_range]
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div₀ (by positivity) (le_of_eq (by ring)) rp
    exact le_self_pow₀ g.one (by decide)
  have third : ∑ d∈range A, ∑ m∈Ico M (M+M),
      24*B*R^10/(h*period D)*charge W X D h R B d m ≤ 2160*(M:ℝ)*D*A*B/R := by
    simp only [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (g.charged f small c) (by positivity))
    calc
      _ = 2160*(M:ℝ)*D*A*B/R^6 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) rp (le_self_pow₀ g.one (by decide))
  apply (sum_le_sum (fun d hd => sum_le_sum (fun m hm => g.average f small away hd hm))).trans
  simp only [sum_add_distrib]
  apply le_trans (add_le_add (add_le_add first second) third)
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [show 0≤(M:ℝ)*D*A*B by positivity]) rp.le

end Local470.Mode.Layout

/-! ## Putting the integral back into the product sum -/

namespace Local470.Mode
open Finset Block Smooth Bilinear
open Filter

noncomputable def pairs (A : ℕ) (B : ℝ) :=
  ((range A).image (fun i : ℕ => (i:ℤ))) ×ˢ offsets B

theorem integral_bound {n A M : ℕ} {R B : ℝ}
    (g : Layout (X n) (D n) (side n) A M R B)
    (f : Frame (weight n) (X n) (D n) (side n) (amplitude n) (R^10))
    (small : amplitude n^4≤R) (away : 2*(D n:ℝ)<X n)
    (c : Cancellation (weight n) (X n) (D n) (R^10)) :
    |∑ t∈pairs A B, integrals n M (M-t.1.toNat) t| ≤
      (D n:ℝ)*(D n/side n)*(5000/R) := by
  have mp := g.mp
  have hp := g.hp
  have rp := g.rp
  have agg := g.row_total f small away c
  rw [pairs,sum_product,sum_image (by intro i _ j _ e; exact Int.ofNat_injective e)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ d∈range A, (M:ℝ)⁻¹ *
    (∑ m∈Ico M (M+M), |row (weight n) (X n) (D n) B d m|))
  · apply sum_le_sum
    intro d _
    simp only [integrals,Int.toNat_natCast,Int.cast_natCast,target]
    rw [sum_comm]
    simp only [← mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le M d))
      (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_pos (by positivity : 0<((M:ℝ)+i)⁻¹),row,Nat.cast_add]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [one_div] using one_div_le_one_div_of_le mp
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) i))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left agg (by positivity))
  have eq : (A:ℝ)*B = D n / (side n:ℝ) := by
    rw [eq_div_iff hp.ne',mul_right_comm,g.rows,mul_comm,g.cols]
  rw [← eq]
  exact le_of_eq (by field_simp)

theorem product_bound :
    ∀ᶠ n in atTop, ∀ {A M : ℕ} {R B : ℝ},
    Layout (X n) (D n) (side n) A M R B →
    Frame (weight n) (X n) (D n) (side n) (amplitude n) (R^10) →
    amplitude n^4≤R → 2*(D n:ℝ)<X n → (M:ℝ)^2≤4*X n →
    Cancellation (weight n) (X n) (D n) (R^10) →
    |∑ t∈pairs A B, products n M (M-t.1.toNat) t| ≤
      (D n:ℝ)*(D n/side n)*(5000/R+1/(11/10:ℝ)^n) := by
  filter_upwards [sum_rectangles] with n approx
  intro A M R B g f small away sq c
  have mp := g.mp
  have hp := g.hp
  have pa : (A:ℝ)=M/(side n:ℝ) := (eq_div_iff hp.ne').mpr g.rows
  have pb : B=D n/(M:ℝ) := (eq_div_iff mp.ne').mpr g.cols
  have h : (side n:ℝ)≤M := (one_le_div hp).mp (by
    rw [← pa]; exact (one_le_pow₀ g.one).trans g.wideA)
  have w : (M:ℝ)≤D n := (one_le_div mp).mp (by rw [← pb]; exact g.bp)
  have shifts (t : ℤ × ℤ) (ht : t∈pairs A B) :
      |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M) := by
    obtain ⟨l,u⟩ := mem_product.mp ht
    obtain ⟨j,hj,e⟩ := mem_image.mp l
    rw [← e,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),← pa,← pb]
    exact ⟨by exact_mod_cast (mem_range.mp hj).le,(mem_filter.mp u).2⟩
  have err := approx M (pairs A B) (fun _ => 1) (fun _ => M) (fun d => M-d.toNat)
    h w sq shifts (by simp) (fun t _ => ⟨le_rfl,by linarith, by
      have v : ((M-t.1.toNat:ℕ):ℝ)≤M := by exact_mod_cast Nat.sub_le M _
      linarith⟩)
  simp only [one_mul] at err
  have bound := integral_bound g f small away c
  rw [mul_add,add_comm]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans
    ((abs_abs_sub_abs_le _ _).trans err))).trans (add_le_add le_rfl bound)

end Local470.Mode

/-! ## The dyadic scales -/

namespace Local470.Mode
open Smooth Gain Filter

structure Prepared (n : ℕ) : Prop extends Ready n where
  room : 4*P n^80 ≤ (2:ℝ)^n

lemma eventually_prepared : ∀ᶠ n in atTop, Prepared n := by
  have z := (tendsto_pow_const_div_const_pow_of_one_lt 24000
    (by norm_num : (1:ℝ)<2)).const_mul 4
  rw [mul_zero] at z
  filter_upwards [eventually_ready,z.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n r small
  change 4*((n:ℝ)^24000/2^n)<1 at small
  rw [← mul_div_assoc,div_lt_one (by positivity)] at small
  exact ⟨r,by unfold P; rw [← pow_mul]; exact small.le⟩

namespace Prepared
variable {n : ℕ} (u : Prepared n)
include u

lemma rp : 1≤P n := by linarith [u.toReady.pp]
lemma hp : 0 < (side n:ℝ) := by linarith [(dyadic u.toReady.a).1]
lemma small : amplitude n^4≤P n := by
  apply (pow_le_pow_left₀ (by unfold amplitude; positivity) (exponents u.age).1 4).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ u.toReady.one (by decide)
lemma frame : Frame (weight n) (X n) (D n) (side n) (amplitude n) (P n^10) := by
  have t := u.toReady
  have h : 0≤amplitude n := by unfold amplitude; positivity
  have hp := t.pp
  have le : P n ≤ P n^10 := le_self_pow₀ u.rp (by decide)
  refine ⟨(Mean.scale_basic t.a).1,by exact_mod_cast (show (1:ℝ)≤side n by linarith [u.hp,
    (dyadic t.a).1]),by linarith,?_,weight_window t.a,(dyadic t.a).2.2.1⟩
  apply le_trans _ le
  have := pow_le_pow_left₀ h (exponents u.age).1 2
  rw [← pow_mul] at this
  exact this.trans (pow_le_pow_right₀ t.one (by decide))

lemma layout {r : ℕ} (y : Y n≤2*2^r) (bound : (2^r)^2≤2*X n) :
    ∃ A : ℕ, Layout (X n) (D n) (side n) A (2^r) (P n) ((D n:ℝ)/↑(2^r:ℕ)) := by
  let M := (2^r:ℕ)
  let H := side n
  let B := (D n:ℝ)/M
  have mp : 0<(M:ℝ) := by unfold M; positivity
  have hp := u.hp
  have lo : H*2^n ≤ 2*M := by
    unfold Y at y
    unfold H side Fold470.H m
    rw [← pow_add,show third n+n+n=third n+2*n by omega]
    exact y
  have hle : H≤M := by
    have := u.age
    have a := Nat.mul_le_mul_left H (show 2≤2^n from Nat.pow_le_pow_right
      (by decide : 0<2) (show 1≤n by omega))
    omega
  have lr : m n≤r := by
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hle
  let A : ℕ := 2^(r-m n)
  have eq : (A:ℝ)*side n=M := by
    exact_mod_cast (show A*side n=M by unfold A M side Fold470.H; rw [← pow_add]; congr 1; omega)
  have aq : (2:ℝ)^n≤2*A := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm,mul_comm (side n:ℝ) (A:ℝ),eq]
    exact_mod_cast lo
  have g : 2*P n^80≤A := by linarith only [aq,u.room]
  have col : B*M=D n := div_mul_cancel₀ _ mp.ne'
  have ratio : (A:ℝ)≤2*B := by
    apply le_of_mul_le_mul_right _ mp
    rw [mul_assoc,col]
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm,eq,mul_assoc,← u.frame.eq,← sq]
    exact_mod_cast bound
  have height : (2:ℝ)^n ≤ side n := by
    exact_mod_cast (show 2^n≤side n from Nat.pow_le_pow_right (by decide)
      (show n≤m n by unfold m; omega))
  have base : P n^80 ≤ (2:ℝ)^n := by linarith only [u.room,show 0≤P n^80 by positivity]
  refine ⟨A,by linarith [u.toReady.pp],
    (pow_le_pow_right₀ u.rp (by decide : 10≤80)).trans (base.trans height),
    by exact_mod_cast (dyadic u.toReady.a).2.1,⟨?_,?_,ratio,?_⟩,eq,col,?_⟩
  · rw [← pow_mul,show 10*8=80 by decide]
    linarith only [g,show 0≤P n^80 by positivity]
  · rw [← pow_mul,show 10*8=80 by decide]
    linarith only [g,ratio]
  · rw [u.frame.eq]
    linear_combination B*(D n:ℝ)*eq + (D n:ℝ)*col
  have v : (D n:ℝ)*2^n ≤ (side n:ℝ)^2 := by
    exact_mod_cast (show D n*2^n ≤ side n^2 by
      have := third_bounds n
      rw [exact_D u.toReady.a,side,Fold470.H,m,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by have := u.age; omega))
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ u.rp (by decide : 7≤80)).trans base)
    (Nat.cast_nonneg (D n))).trans
  rw [← eq, mul_assoc,← sq]
  exact v.trans (le_mul_of_one_le_left (sq_nonneg _)
    (by linarith only [one_le_pow₀ u.rp (n:=80),g]))

end Prepared
end Local470.Mode

/-! ## Bilinear cancellation without an energy hypothesis -/

namespace Local470.Mode
open Smooth Gain Bilinear Sift Finset Filter

def QuadraticInput (n : ℕ) :=
  Cancellation (weight n) (X n) (D n) (P n^10)

lemma payment {n : ℕ} (u : Prepared n) :
    36000*(5000/P n + 1/(11/10:ℝ)^n) ≤ 1/Q n^4 := by
  have p := u.toReady.pp
  have q := u.toReady.qp
  have budget := pay u.age
  have overhead : (5000:ℝ) ≤ Bilinear.overhead n := by
    have a : (2:ℝ) ≤ amplitude n := by unfold amplitude; linarith [Nat.cast_nonneg (α:=ℝ) (k n+3)]
    have b : 0≤loss n := by unfold loss; positivity
    unfold Bilinear.overhead
    linarith only [mul_nonneg b (show 0≤amplitude n^4 by positivity),
      pow_le_pow_left₀ (by norm_num) a 4]
  have x : 5000/P n ≤ 1/(72000*Q n^4) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity),one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left overhead (by positivity)).trans budget
  have y := one_div_le_one_div_of_le (by positivity) u.toReady.tail
  apply (mul_le_mul_of_nonneg_left (add_le_add x y) (by norm_num : (0:ℝ)≤36000)).trans_eq
  field_simp
  ring

theorem blocks :
    ∀ᶠ n in atTop, QuadraticInput n → Cut.Blocks n (Y n) ((D n:ℝ)/Q n) := by
  filter_upwards [eventually_prepared,product_bound] with n u est
  intro c r y bound a b ha hb
  obtain ⟨A,g⟩ := u.layout y bound
  let M := (2^r:ℕ)
  have hp := g.hp
  have dp := g.dp
  have mp := g.mp
  have f := u.frame
  have scale : (M:ℝ)^2≤4*X n :=
    (show (M:ℝ)^2 ≤ 2*X n by exact_mod_cast bound).trans
      (by linarith [Nat.cast_nonneg (α:=ℝ) (X n)])
  have h2 := (dyadic u.toReady.a).1
  have away : 2*(D n:ℝ) < X n := by rw [f.eq,mul_comm]; gcongr
  have rect := est g f u.small away scale c
  have one : (1:ℝ)≤A := (one_le_pow₀ g.one).trans g.wideA
  have pa : (M:ℝ)/side n = A := (div_eq_iff hp.ne').mpr g.rows.symm
  have small : (side n:ℝ)≤M := (one_le_div hp).mp (by rwa [pa])
  have width : (M:ℝ)≤D n := (one_le_div mp).mp g.bp
  have supp := f.w.1
  rw [f.eq] at supp
  have q := u.toReady.qp
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity)
  rw [Even.pow_abs (by decide : Even 4)]
  apply (partition supp (by linarith : 1≤(side n:ℝ)) small width (v:=M) (N:=M) le_rfl
    (by linarith only [mp]) ha hb).trans
  rw [pa,Nat.floor_natCast,rectangle_identity u.toReady.a mp le_rfl]
  apply le_trans (b:=(5*(side n:ℝ))^3*((12*((D n:ℝ)/side n))^2*
      (2*((D n:ℝ)*((D n:ℝ)/side n)*(5000/P n+1/(11/10:ℝ)^n)))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans rect) (by norm_num)) (sq_nonneg _)) (by positivity)
  apply le_trans _ (show (D n:ℝ)^4*(1/Q n^4) ≤ ((D n:ℝ)/Q n)^4 by rw [div_pow]; exact le_of_eq (by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left (payment u) (by positivity : 0≤(D n:ℝ)^4))
  exact le_of_eq (by field_simp; ring)

end Local470.Mode

/-! ## Using frequency zero in the sieve -/

namespace Local470.Mode
open Smooth Gain Finset Sift Filter

lemma total_bound {n : ℕ} (u : Prepared n) (c : QuadraticInput n) :
    |Mean.total n| ≤ 9*D n/Q n := by
  let K := P n^10
  have z : ((0:ℤ),(0:ℤ))∈slopes K := by
    have mem : (0:ℤ)∈Block.near 0 (K^5) := Smooth.in_near_zero (by
      simp only [Int.cast_zero,abs_zero]
      unfold K
      positivity)
    exact mem_product.mpr ⟨mem,mem⟩
  have sm := c _ z 0
  have sub : Mean.band n ⊆ box (X n) (D n) := by
    have := (Mean.scale_basic u.toReady.a).2.2
    intro i hi
    simp only [Mean.band,box,strip,origin,span,mem_Ico] at hi ⊢
    omega
  have eq : ft (box (X n) (D n)) (chirp (grid (weight n)) (slope (X n) (0,0))) 0 =
      (Mean.total n:ℂ) := by
    simp only [ft,chirp,grid,slope,Int.cast_zero,zero_div,neg_zero,zero_mul,e_zero,mul_one,
      Mean.total,Complex.ofReal_sum]
    symm
    apply sum_subset sub
    intro i _ miss
    have h : weight n i = 0 := Classical.byContradiction (fun h => miss (Mean.inside n _ h))
    simp [h]
  rw [eq,Complex.norm_real,Real.norm_eq_abs] at sm
  apply sm.trans
  have zq : Q n ≤ (P n^10)^40 := by
    unfold Q P
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ u.toReady.one (by decide)
  exact div_le_div₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (D n)])
    u.toReady.qp zq

lemma linear_bound {n : ℕ} (u : Prepared n) (c : QuadraticInput n) :
    ∑ d ∈ Icc 1 (Linear.level n), |Linear.multiple (X n) (D n) (side n) d| ≤
      linearCost n (Q n) := by
  have a := u.toReady.a
  have qp := u.toReady.qp
  unfold linearCost
  have m := total_bound u c
  have h := Linear.distribution a
  have l := Linear.sum_recip a
  apply le_trans (b:=∑ d ∈ Icc 1 (Linear.level n),
    (|Linear.multiple (X n) (D n) (side n) d - Mean.total n/d| + |Mean.total n| * (1/d)))
  · apply sum_le_sum
    intro d _
    have t := abs_sub_le (Linear.multiple (X n) (D n) (side n) d) (Mean.total n/d) 0
    rw [sub_zero,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at t
    rw [mul_one_div]
    exact t
  rw [sum_add_distrib,← mul_sum]
  exact (add_le_add h (mul_le_mul m l (by positivity) (by positivity))).trans_eq (by ring)

lemma mean_bound {n : ℕ} (u : Prepared n) (input : QuadraticInput n) :
    |meanSum n| ≤ 11*D n/(n:ℝ)^7 := by
  have np := u.toReady.np
  have tot := total_bound u input
  have one : |Mean.total n| ≤ 9*D n/(n:ℝ)^7 :=
    tot.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ u.toReady.one (by decide : 7≤40)))
  have two : |meanSum n-Mean.total n| ≤ 2*D n/(n:ℝ)^7 := by
    apply (Mean.compared u.toReady.a).trans
    apply (mul_le_mul_of_nonneg_left (exponents u.age).1 (by positivity :
      0≤2*(side n:ℝ))).trans
    have e : (side n:ℝ)*(n:ℝ)^18 ≤ D n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.toReady.one (by decide : 18≤40))
        (Nat.cast_nonneg _)).trans u.toReady.q_width
    rw [le_div_iff₀ (by positivity)]
    linarith only [e]
  have z := abs_sub_le (meanSum n) (Mean.total n) 0
  rw [sub_zero,sub_zero] at z
  exact (z.trans (add_le_add two one)).trans_eq (by ring)

theorem prime_of_sparse {n : ℕ} (u : Prepared n) (c : QuadraticInput n)
    (bl : Cut.Blocks n (Y n) ((D n:ℝ)/Q n)) {C : ℝ}
    (exceptional : Real.log (X n)*((thin n (y n) (Y n)).card:ℝ) ≤ C) :
    primeSum n ≤ C + 33*D n/(n:ℝ)^7 := by
  have a := u.toReady.a
  have yp := places a
  obtain ⟨pos,yy,yl,_⟩ := yp
  have room := Gain.room a
  have cut := pos.trans_lt yy
  have cp : 0 ≤ (D n:ℝ)/Q n := by unfold Q; positivity
  have bulk : |Sift.bulk n (y n) (Y n)| ≤ linearCost n (Q n) := by
    have ss : Ico 1 (Y n) ⊆ Icc 1 (Linear.level n) :=
      fun d hd => mem_Icc.mpr ⟨(mem_Ico.mp hd).1,(mem_Ico.mp hd).2.le.trans yl⟩
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (linear_bound u c)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => abs_nonneg _))
    apply sum_le_sum
    intro d _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (coeff_bound _ _ _)
  have bd := (abs_le.mp (boundary_bound a bl cp cut room)).2
  have lo := (abs_le.mp (large_bound a bl cp cut)).1
  have lower := (Nat.le_mul_of_pos_left (Y n) (Nat.mul_pos (show 0<Y n by omega) pos)).trans room
  have raw := remove_composites a yy lower
  rw [split_sum a pos cut room] at raw
  apply le_trans _ (u.toReady.combined_of_sparse exceptional)
  apply (restore a).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (exponents u.age).2.2.2.2.1
  unfold sieveCost
  linarith only [raw,bd,lo,(abs_le.mp bulk).2]

theorem prime {n : ℕ} (u : Prepared n) (c : QuadraticInput n)
    (bl : Cut.Blocks n (Y n) ((D n:ℝ)/Q n)) :
    primeSum n ≤ (D n:ℝ)/2^34 + 33*D n/(n:ℝ)^7 :=
  prime_of_sparse u c bl (sparse u.toReady.a)

end Local470.Mode

/-! ## Variance and the conclusion of part (ii) -/

namespace Local470.Mode
open Smooth Gain Filter

theorem variance : ∀ᶠ n in atTop, QuadraticInput n →
    Local470.corr (X n) (D n) (side n) ≤
      ((1/2^34:ℝ)+44/(n:ℝ)^7)*(D n:ℝ)*(side n:ℝ)^2 := by
  filter_upwards [blocks,eventually_prepared] with n b u
  intro input
  have lo := (abs_le.mp (mean_bound u input)).1
  have hp : (0:ℝ)<side n := by unfold side Fold470.H; positivity
  rw [← div_le_iff₀ (by positivity : 0<(side n:ℝ)^2),← weighted_identity]
  exact (sub_le_sub (prime u input (b input)) lo).trans_eq (by ring)

/-- The same argument with the sharper sieve estimate on the polynomial block. -/
theorem variance_decay : ∀ᶠ n in atTop, QuadraticInput n →
    3*n^10 ≤ k n → DecayingAtScale (k n) n := by
  filter_upwards [blocks,eventually_prepared] with n b u
  intro input low
  have lo := (abs_le.mp (mean_bound u input)).1
  have hp : (0:ℝ)<side n := by unfold side Fold470.H; positivity
  change Local470.corr (X n) (D n) (side n) ≤
    (100000044/(n:ℝ)^7)*(D n:ℝ)*(side n:ℝ)^2
  rw [← div_le_iff₀ (by positivity : 0<(side n:ℝ)^2),← weighted_identity]
  have hi := prime_of_sparse u input (b input) (sparse_decay u.toReady.a low)
  exact (sub_le_sub hi lo).trans_eq (by ring)

theorem local_mean_square (energy : ∀ᶠ n in atTop, QuadraticInput n) :
    LocalMeanSquare := by
  filter_upwards [variance,energy,coefficient_small] with n h input small
  exact (h input).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)) (sq_nonneg _))

/-- Infinitude requires only an unbounded sequence of successful quadratic estimates. -/
theorem erdos_470_ii (energy : ∃ᶠ n in atTop, QuadraticInput n) :
    Set.Infinite {n : ℕ | Erdos470.PrimitiveWeird n} := by
  apply infinite_of_frequent_small
  apply (energy.and_eventually (variance.and
    (coefficient_small.and
      (eventually_ge_atTop 5)))).mono
  rintro n ⟨input,h,small,a⟩
  have dp : 0<(D n:ℝ) := by exact_mod_cast (Mean.scale_basic a).1
  have hp : 0<(side n:ℝ) := by unfold side Fold470.H; positivity
  have le := (h input).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small dp.le) (sq_nonneg _))
  linarith only [le,show 0<(D n:ℝ)*(side n:ℝ)^2 by positivity]

/-- The selected exponent cannot fail. Overlap now gives every large exponent. -/
theorem family (h : ∀ᶠ n in atTop, QuadraticInput n) :
    ∀ᶠ n : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      Erdos470.PrimitiveWeird (2^n*p*q) :=
  all_of_selected (Local470.witness (local_mean_square h))

end Local470.Mode
