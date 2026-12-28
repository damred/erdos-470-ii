/-
Erdős 470(ii). A joint sieve via interpolated periodic weights and short translations.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.Blocks

@[expose] public section

namespace Erdos470.Upper
open Finset

noncomputable def blend (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1-(x-⌊x⌋₊))*f ⌊x⌋₊ + (x-⌊x⌋₊)*f (⌊x⌋₊+1)

lemma blend_frac {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x-(⌊x⌋₊:ℝ) ∧ x-(⌊x⌋₊:ℝ) ≤ 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hx),by linarith only [Nat.lt_floor_add_one x]⟩

lemma blend_bound {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    |blend f x| ≤ 1 := by
  obtain ⟨lo,hi⟩ := blend_frac hx
  unfold blend
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonneg lo]
  exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr hi) (hf _))
    (mul_le_of_le_one_right lo (hf _))).trans_eq (by ring)

lemma blend_pos {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ blend f x := by
  obtain ⟨lo,hi⟩ := blend_frac hx
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (hf _)) (mul_nonneg lo (hf _))

lemma blend_shift (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    blend f (x+n) = (1-(x-⌊x⌋₊))*f (⌊x⌋₊+n) + (x-⌊x⌋₊)*f (⌊x⌋₊+1+n) := by
  unfold blend
  rw [Nat.floor_add_natCast hx,Nat.add_right_comm ⌊x⌋₊ n 1,Nat.cast_add]
  ring

/-- Two adjacent interpolants majorize a nonnegative weight at the floor. -/
lemma blend_majorant {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {x : ℝ} (hx : 0 ≤ x) :
    f (⌊x⌋₊+1) ≤ blend f x + blend f (x+(1:ℕ)) := by
  rw [blend_shift f hx 1]
  obtain ⟨lo,hi⟩ := blend_frac hx
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr hi) (hf ⌊x⌋₊),mul_nonneg lo (hf (⌊x⌋₊+1+1))]

lemma blend_sum {α : Type} (S : Finset α) (f : α → ℕ → ℝ) (x : ℝ) :
    blend (fun n => ∑ i ∈ S, f i n) x = ∑ i ∈ S, blend (f i) x := by
  simp only [blend,mul_sum,sum_add_distrib]

lemma blend_period {f : ℕ → ℝ} {D : ℕ} (per : ∀ n, f (n+D) = f n)
    {x : ℝ} (hx : 0 ≤ x) {u : ℕ} (div : D ∣ u) : blend f (x+u) = blend f x := by
  have shift (n : ℕ) : f (n+u) = f n := by
    obtain ⟨t,rfl⟩ := div
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,← add_assoc,per,ih]
  rw [blend_shift f hx,shift,shift]
  rfl

lemma blend_period_sum {f : ℕ → ℝ} {D : ℕ} {a : ℝ}
    (avg : ∀ n, ∑ i ∈ range D, f (n+i) ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ range D, blend f (x+i) ≤ a := by
  simp_rw [blend_shift f hx]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  obtain ⟨lo,hi⟩ := blend_frac hx
  exact (add_le_add (mul_le_mul_of_nonneg_left (avg _) (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left (avg _) lo)).trans_eq (by ring)

lemma blend_lipschitz {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |blend f x - blend f y| ≤ 2*|x-y| := by
  have slope (n : ℕ) : |f (n+1)-f n| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (by norm_num))
  wlog le : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact this hy hx (le_of_not_ge le)
  rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr le)]
  have l := Nat.floor_mono le
  rcases lt_trichotomy ⌊y⌋₊ (⌊x⌋₊+1) with h|h|h
  · have eq : ⌊y⌋₊ = ⌊x⌋₊ := by omega
    rw [abs_sub_comm]
    unfold blend
    rw [eq,show (1-(y-⌊x⌋₊))*f ⌊x⌋₊ + (y-⌊x⌋₊)*f (⌊x⌋₊+1) -
      ((1-(x-⌊x⌋₊))*f ⌊x⌋₊ + (x-⌊x⌋₊)*f (⌊x⌋₊+1)) = (f (⌊x⌋₊+1)-f ⌊x⌋₊)*(y-x) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr le)]
    exact mul_le_mul_of_nonneg_right (slope _) (sub_nonneg.mpr le)
  · apply (abs_sub_le (blend f x) (f (⌊x⌋₊+1)) (blend f y)).trans
    have e : (⌊y⌋₊:ℝ) = ⌊x⌋₊+1 := by exact_mod_cast h
    have l := (blend_frac hx).2
    have r := (blend_frac hy).1
    have a : |blend f x - f (⌊x⌋₊+1)| ≤ 2*(1-(x-⌊x⌋₊)) := by
      rw [abs_sub_comm,show f (⌊x⌋₊+1)-blend f x =
        (f (⌊x⌋₊+1)-f ⌊x⌋₊)*(1-(x-⌊x⌋₊)) by unfold blend; ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr l)]
      exact mul_le_mul_of_nonneg_right (slope _) (sub_nonneg.mpr l)
    have b : |f ⌊y⌋₊-blend f y| ≤ 2*(y-⌊y⌋₊) := by
      rw [abs_sub_comm,show blend f y-f ⌊y⌋₊ = (f (⌊y⌋₊+1)-f ⌊y⌋₊)*(y-⌊y⌋₊) by
        unfold blend; ring,abs_mul,abs_of_nonneg r]
      exact mul_le_mul_of_nonneg_right (slope _) r
    rw [← h]
    rw [← h] at a
    exact (add_le_add a b).trans_eq (by rw [e]; ring)
  · have d : (⌊x⌋₊:ℝ)+1+1 ≤ ⌊y⌋₊ := by exact_mod_cast h
    apply (abs_sub _ _).trans
    linarith only [d,Nat.lt_floor_add_one x,Nat.floor_le hy,blend_bound hf hx,blend_bound hf hy]

end Erdos470.Upper

/-! ## Decorrelation by short translations -/

namespace Erdos470.Upper
open Finset Local470.Rough

/-- A horizontal translation through a multiple of each first period can
generate any desired vertical translation modulo the second period. -/
def Translates (z N : ℕ) (ε : ℝ) (X : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → a ≤ z^2 → 0 < b → b ≤ z^2 → ∀ i : ℕ, i < b →
    ∃ s u : ℕ, a ∣ s ∧ b ∣ u+i ∧ (s:ℝ) ≤ ε*N ∧
      ∀ j ∈ range N, |X (s+j)+u-X j| ≤ ε

variable {X : ℕ → ℝ} {a b d e z N : ℕ} {ε : ℝ}

lemma Translates.add_one (h : Translates z N ε X) :
    Translates z N ε (fun j => X j+(1:ℕ)) := by
  intro a b ap az bp bz i ib
  obtain ⟨s,u,r,t,le,ok⟩ := h a b ap az bp bz i ib
  refine ⟨s,u,r,t,le,fun j hj => ?_⟩
  rw [add_right_comm,add_sub_add_right_eq_sub]
  exact ok j hj

lemma translate_sum (h : Translates z N ε X) (pos : ∀ i, 0 ≤ X i)
    (ap : 0 < a) (az : a ≤ z^2) (bp : 0 < b) (bz : b ≤ z^2)
    (f g : ℕ → ℝ) (fb : ∀ i, |f i| ≤ 1) (gb : ∀ i, |g i| ≤ 1)
    (fp : ∀ s, a ∣ s → ∀ i, f (s+i) = f i) (gp : ∀ i, g (i+b) = g i)
    (i : ℕ) (hi : i < b) :
    ∑ j ∈ range N, f j*blend g (X j) ≤
      (∑ j ∈ range N, f j*blend g (X j+i)) + 4*ε*N := by
  obtain ⟨s,u,dv,mod,le,ok⟩ := h a b ap az bp bz i hi
  let F (j : ℕ) := f j*blend g (X j)
  have sup (j : ℕ) : |F j| ≤ 1 := by
    unfold F
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (fb j)).trans (blend_bound gb (pos j))
  have edge := (abs_le.mp (Local470.Rotation.remove_ends (U:=N) F sup (le_refl s))).1
  have cmp (j : ℕ) (hj : j ∈ range N) : F (s+j) ≤ f j*blend g (X j+i)+2*ε := by
    have d := blend_lipschitz gb
      (show 0 ≤ X (s+j)+(↑(u+i):ℝ) by exact add_nonneg (pos _) (by positivity))
      (show 0 ≤ X j+i by exact add_nonneg (pos _) (by positivity))
    rw [blend_period gp (pos _) mod,Nat.cast_add,← add_assoc,add_sub_add_right_eq_sub] at d
    have v := d.trans (mul_le_mul_of_nonneg_left (ok j hj) (by norm_num))
    unfold F
    rw [fp s dv]
    apply sub_le_iff_le_add'.mp
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (fb j)).trans v
  have total := sum_le_sum cmp
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at total
  change (∑ j ∈ range N, F j) ≤ _
  linarith only [edge,total,le]

noncomputable def tensor (d e n : ℕ) : ℝ :=
  wave d.primeFactors n * wave e.primeFactors n

lemma tensor_bound (d e n : ℕ) : |tensor d e n| ≤ 1 := by
  rw [tensor,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (wave_le (factor_good _) _)).trans (wave_le (factor_good _) _)

lemma tensor_period (hd : d ∈ pool z) (he : e ∈ pool z)
    {s : ℕ} (dv : d*e ∣ s) (n : ℕ) : tensor d e (n+s) = tensor d e n := by
  have a : Local470.Sift.value d.primeFactors ∣ s := by
    rw [show Local470.Sift.value d.primeFactors = d from
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2]
    exact dvd_trans (Nat.dvd_mul_right _ _) dv
  have b : Local470.Sift.value e.primeFactors ∣ s := by
    rw [show Local470.Sift.value e.primeFactors = e from
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2]
    exact dvd_trans (Nat.dvd_mul_left _ _) dv
  rw [tensor,wave_period a,wave_period b,tensor]

lemma tensor_size (hd : d ∈ pool z) (he : e ∈ pool z) : 0 < d*e ∧ d*e ≤ z^2 := by
  have da := mem_Icc.mp (mem_filter.mp hd).1
  have ea := mem_Icc.mp (mem_filter.mp he).1
  rw [sq]
  exact ⟨Nat.mul_pos da.1 ea.1,Nat.mul_le_mul da.2 ea.2⟩

lemma detector_square (z v : ℕ) :
    detector z v ^ 2 = ∑ d ∈ pool z, ∑ e ∈ pool z, tensor d e v := by
  simp only [detector,sq,sum_mul,mul_sum,tensor]
  rw [sum_comm]

lemma pool_size (z : ℕ) : ((pool z).card:ℝ) ≤ z := by
  have h : (pool z).card ≤ z := by
    simpa [pool,Nat.card_Icc] using card_filter_le (Icc 1 z) Squarefree
  exact_mod_cast h

lemma sum_modes (z : ℕ) {F G : ℕ → ℕ → ℝ} {E : ℝ} (pos : 0 ≤ E)
    (h : ∀ d ∈ pool z, ∀ e ∈ pool z, F d e ≤ G d e + E) :
    (∑ d ∈ pool z, ∑ e ∈ pool z, F d e) ≤
      (∑ d ∈ pool z, ∑ e ∈ pool z, G d e)+(z:ℝ)^2*E := by
  apply (sum_le_sum (fun d hd => sum_le_sum (h d hd))).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [← mul_assoc,sq]
  have := pool_size z
  gcongr

lemma exchange (T : Finset ℕ) (u : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ T, ∑ d ∈ pool z, ∑ e ∈ pool z, u i d e =
      ∑ d ∈ pool z, ∑ e ∈ pool z, ∑ i ∈ T, u i d e := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma translated_detector (h : Translates z N ε X) (pos : ∀ i, 0 ≤ X i)
    (ep : 0 ≤ ε) (bp : 0 < b) (bz : b ≤ z^2) (v : ℕ)
    (g : ℕ → ℝ) (gb : ∀ i, |g i| ≤ 1) (gp : ∀ i, g (i+b) = g i)
    (i : ℕ) (hi : i < b) :
    ∑ j ∈ range N, detector z (v+j)^2*blend g (X j) ≤
      (∑ j ∈ range N, detector z (v+j)^2*blend g (X j+i)) + (z:ℝ)^2*(4*ε*N) := by
  simp_rw [detector_square,sum_mul]
  rw [exchange,exchange (u:=fun j d e => tensor d e (v+j)*blend g (X j+i))]
  apply sum_modes _ (by positivity)
  intro d hd e he
  obtain ⟨ap,az⟩ := tensor_size hd he
  refine translate_sum h pos ap az bp bz (fun j => tensor d e (v+j)) g
    (fun _ => tensor_bound _ _ _) gb ?_ gp i hi
  intro s dv j
  rw [add_comm s,← add_assoc,tensor_period hd he dv]

end Erdos470.Upper

/-! ## The two-prime sieve under a short-translation hypothesis -/

namespace Erdos470.Upper
open Finset Local470.Rough

variable {X : ℕ → ℝ} {a b d e z N : ℕ} {ε : ℝ}

lemma tensor_avg (hd : d ∈ pool z) (he : e ∈ pool z) :
    ∃ b : ℕ, 0 < b ∧ b ≤ z^2 ∧ (∀ n, tensor d e (n+b) = tensor d e n) ∧
      ∀ n, ∑ i ∈ range b, tensor d e (n+i) ≤ (b:ℝ)*(if d=e then 1/(d:ℝ) else 0) := by
  have xd : Local470.Sift.value d.primeFactors = d :=
    Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  have xe : Local470.Sift.value e.primeFactors = e :=
    Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2
  by_cases same : d=e
  · subst e
    have da := mem_Icc.mp (mem_filter.mp hd).1
    refine ⟨d,da.1,da.2.trans (Nat.le_self_pow (by decide) _),?_,?_⟩
    · intro n
      simp only [tensor,wave_period (show Local470.Sift.value d.primeFactors ∣ d by rw [xd])]
    · intro n
      have h := diag (factor_good d) n
      have dp : (0:ℝ)<d := by exact_mod_cast da.1
      rw [xd] at h
      simpa only [tensor,sq,ite_true,mul_one_div,div_self dp.ne'] using h
  · obtain ⟨pos,size⟩ := tensor_size hd he
    refine ⟨d*e,pos,size,fun i => tensor_period hd he (dvd_refl _) i,?_⟩
    intro n
    have ne : d.primeFactors ≠ e.primeFactors :=
      fun h => same (xd.symm.trans ((congrArg Local470.Sift.value h).trans xe))
    have h := orthogonal (factor_good d) (factor_good e) ne n
    rw [xd,xe] at h
    simpa [same,tensor] using h.le

lemma against_tensor (h : Translates z N ε X) (pos : ∀ i, 0 ≤ X i)
    (ep : 0 ≤ ε) (v : ℕ) (hd : d ∈ pool z) (he : e ∈ pool z) :
    ∑ j ∈ range N, detector z (v+j)^2*blend (tensor d e) (X j) ≤
      (∑ j ∈ range N, detector z (v+j)^2)*(if d=e then 1/(d:ℝ) else 0) +
      (z:ℝ)^2*(4*ε*N) := by
  obtain ⟨b,bp,bz,per,avg⟩ := tensor_avg hd he
  let A := if d=e then 1/(d:ℝ) else 0
  let F (i j : ℕ) := detector z (v+j)^2*blend (tensor d e) (X j+i)
  let E := (z:ℝ)^2*(4*ε*N)
  let U := ∑ j ∈ range N, detector z (v+j)^2*blend (tensor d e) (X j)
  have shifts (i : ℕ) (hi : i ∈ range b) : U ≤ (∑ j ∈ range N, F i j)+E :=
    translated_detector h pos ep bp bz v _ (tensor_bound _ _) per i (mem_range.mp hi)
  have sh := sum_le_sum shifts
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_comm] at sh
  have main (j : ℕ) (_ : j ∈ range N) :
      ∑ i ∈ range b, F i j ≤ detector z (v+j)^2*((b:ℝ)*A) := by
    unfold F
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (blend_period_sum avg (pos j)) (sq_nonneg _)
  have le := sum_le_sum main
  rw [← sum_mul] at le
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b by exact_mod_cast bp)
  apply (sh.trans (add_le_add le le_rfl)).trans_eq
  unfold A E
  ring

lemma joint_sum (h : Translates z N ε X) (pos : ∀ i, 0 ≤ X i)
    (ep : 0 ≤ ε) (v : ℕ) :
    ∑ j ∈ range N, detector z (v+j)^2*blend (fun t => detector z t ^ 2) (X j) ≤
      ((N:ℝ)*mass z+2*(z:ℝ)^4)*mass z + (z:ℝ)^4*(4*ε*N) := by
  let U := ∑ j ∈ range N, detector z (v+j)^2
  have exp (x : ℝ) : blend (fun t => detector z t ^ 2) x =
      ∑ d ∈ pool z, ∑ e ∈ pool z, blend (tensor d e) x := by
    simp_rw [detector_square]
    rw [blend_sum (pool z) (fun d t => ∑ e ∈ pool z, tensor d e t)]
    exact sum_congr rfl fun d _ => blend_sum _ (tensor d) _
  simp_rw [exp,mul_sum]
  rw [exchange]
  have main := sum_modes z (show 0 ≤ (z:ℝ)^2*(4*ε*N) by positivity)
    (fun d hd e he => against_tensor h pos ep v hd he)
  apply main.trans
  have eq (d : ℕ) (hd : d ∈ pool z) :
      ∑ e ∈ pool z, U*(if d=e then 1/(d:ℝ) else 0) = U*(1/d) := by
    rw [← mul_sum,sum_ite_eq,ite_eq_left hd]
  rw [sum_congr rfl eq,← mul_sum]
  have nn : 0 ≤ mass z := by unfold mass; positivity
  exact (add_le_add (mul_le_mul_of_nonneg_right (square_sum v N z) nn) le_rfl).trans_eq
    (by ring)

lemma joint_simple (h : Translates z N ε X) (pos : ∀ i, 0 ≤ X i)
    (ep : 0 ≤ ε) (v : ℕ) (size : z^4 ≤ N) (tiny : (z:ℝ)^4*ε ≤ 1) (w : 1 ≤ mass z) :
    ∑ j ∈ range N, detector z (v+j)^2*blend (fun t => detector z t ^ 2) (X j) ≤
      7*N*(mass z)^2 := by
  apply (joint_sum h pos ep v).trans
  have sq : 1 ≤ (mass z)^2 := one_le_pow₀ w
  have le : (z:ℝ)^4 ≤ N := by exact_mod_cast size
  have t := mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg N)
  have u := mul_le_mul_of_nonneg_right le (show 0 ≤ mass z by linarith)
  have a := mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α:=ℝ) N)
  have b := mul_le_mul_of_nonneg_left (le_self_pow₀ w (by decide : 2 ≠ 0))
    (Nat.cast_nonneg (α:=ℝ) N)
  linarith only [t,u,a,b]

/-- Joint primality on an interval admitting short translations. -/
theorem joint_count {m : ℕ} (defz : z = 8^m) (large : 8 ≤ m)
    (h : Translates z N ε X) (pos : ∀ i, 0 ≤ X i)
    (ep : 0 ≤ ε) (v : ℕ) (size : z^4 ≤ N) (tiny : (z:ℝ)^4*ε ≤ 1)
    {T : Finset ℕ}
    (ok : ∀ i ∈ T, i < N ∧ z < (v+i).minFac ∧ z < (⌊X i⌋₊+1).minFac) :
    (T.card:ℝ) ≤ 896*N/(m:ℝ)^2 := by
  have low : (m:ℝ)/8 ≤ mass z := by rw [defz]; exact lower_mass m
  have ml : (8:ℝ) ≤ m := by exact_mod_cast large
  have w : 1 ≤ mass z := by linarith
  let f (n : ℕ) := detector z n ^ 2
  have nn (n : ℕ) : 0 ≤ f n := sq_nonneg _
  let Y := fun j => X j+(1:ℕ)
  have yp (j : ℕ) : 0 ≤ Y j := add_nonneg (pos j) (by positivity)
  have ub : (T.card:ℝ)*(mass z)^4 ≤ 14*N*(mass z)^2 := by
    calc
      _ = ∑ _i ∈ T, (mass z)^4 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ range N, f (v+i)*(blend f (X i)+blend f (Y i)) := by
        have sub : T ⊆ range N := fun i hi => mem_range.mpr (ok i hi).1
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => mul_nonneg (nn _)
          (add_nonneg (blend_pos nn (pos i)) (blend_pos nn (yp i)))))
        apply sum_le_sum
        intro i hi
        obtain ⟨_,p,q⟩ := ok i hi
        have e : (mass z)^4 = f (v+i)*f (⌊X i⌋₊+1) := by
          unfold f
          rw [hit p,hit q]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (blend_majorant nn (pos i)) (nn _)
      _ ≤ _ := by
        simp_rw [mul_add,sum_add_distrib]
        exact (add_le_add (joint_simple h pos ep v size tiny w)
          (joint_simple h.add_one yp ep v size tiny w)).trans_eq (by ring)
  have t : 0 < mass z := by linarith
  have mp : (0:ℝ) < m := by linarith
  have b : (T.card:ℝ)*(mass z)^2 ≤ 14*N := by
    apply le_of_mul_le_mul_right _ (show 0 < (mass z)^2 by positivity)
    exact le_trans (le_of_eq (by ring)) ub
  rw [le_div_iff₀ (by positivity)]
  have l : (m:ℝ) ≤ 8*mass z := by linarith
  calc
    _ ≤ (T.card:ℝ)*(8*mass z)^2 := by gcongr
    _ ≤ _ := by linarith only [b]

end Erdos470.Upper

#print axioms Erdos470.Upper.joint_count
