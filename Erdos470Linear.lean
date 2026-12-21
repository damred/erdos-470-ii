/-
Erdős 470(ii). The linear estimate by shifts of moving divisor counts.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

Linear.distribution proves cancellation after subtracting the mean for
each divisor d ≤ h * 2^(n^10/32). Linear.typeI restores the mean using
the same Gowers energy hypothesis as the bilinear estimate.
The energy estimate itself remains an explicit premise.
-/
import Erdos470Bilinear

/-! ## Moving counts and their second smoothing -/

namespace Local470.Linear
open Finset Rotation

noncomputable def spike (d t : ℕ) : ℝ := if d ∣ t then 1 else 0
noncomputable def drift (d h t : ℕ) :=
  (∑ i ∈ range h, spike d (t+i+1)) - (h:ℝ)/d
noncomputable def ramp (d h t : ℕ) := ∑ i ∈ range h, drift d h (t+i)

lemma count (d h t : ℕ) :
    ∑ i ∈ range h, spike d (t+i+1) = (((t+h)/d:ℕ):ℝ) - ((t/d:ℕ):ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih,← Nat.add_assoc,Nat.succ_div,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,spike]
    ring

lemma frac {d : ℕ} (p : 0<d) (t : ℕ) :
    (t:ℝ)/d-1 ≤ ((t/d:ℕ):ℝ) ∧ ((t/d:ℕ):ℝ) ≤ (t:ℝ)/d := by
  refine ⟨?_,Nat.cast_div_le⟩
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a:=t) p).le

lemma drift_bound {d : ℕ} (p : 0<d) (h t : ℕ) : |drift d h t| ≤ 1 := by
  rw [drift,count,abs_le]
  have z := frac p (t+h)
  rw [Nat.cast_add,add_div] at z
  constructor <;> linarith only [z.1,z.2,(frac p t).1,(frac p t).2]

lemma drift_period {d : ℕ} (p : 0<d) (h t : ℕ) : drift d h (t+d) = drift d h t := by
  rw [drift,drift,count,count,Nat.add_right_comm t d h,Nat.add_div_right _ p,
    Nat.add_div_right _ p,Nat.cast_add,Nat.cast_add]
  ring

lemma drift_zero {d : ℕ} (p : 0<d) (h t : ℕ) :
    ∑ j ∈ range d, drift d h (t+j) = 0 := by
  have one (i : ℕ) : ∑ j ∈ range d, spike d (t+j+i+1) = 1 := by
    simp_rw [Nat.add_right_comm t _ i]
    rw [count,Nat.add_div_right _ p]
    simp
  unfold drift
  rw [sum_sub_distrib,sum_comm]
  simp_rw [one]
  rw [sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

lemma ramp_bound {d : ℕ} (p : 0<d) (h t : ℕ) : |ramp d h t|≤h := by
  simpa only [ramp,card_range,mul_one] using
    abs_sum_bound (range h) (fun i => drift d h (t+i)) (fun _ _ => drift_bound p _ _)

lemma ramp_period {d : ℕ} (p : 0<d) (h t k : ℕ) : ramp d h (t+k*d) = ramp d h t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,← ih]
    unfold ramp
    apply sum_congr rfl
    intro i _
    rw [Nat.add_right_comm _ d i,drift_period p]

lemma ramp_zero {d : ℕ} (p : 0<d) (h t : ℕ) :
    ∑ j ∈ range d, ramp d h (t+j) = 0 := by
  unfold ramp
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  simp_rw [Nat.add_right_comm t _ i]
  exact drift_zero p h _

lemma ramp_lip {d : ℕ} (p : 0<d) (h u v : ℕ) :
    |ramp d h u - ramp d h v| ≤ 2*|(u:ℝ)-v| := by
  wlog le : v≤u generalizing u v
  · rw [abs_sub_comm,abs_sub_comm (u:ℝ)]
    exact this v u (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have a := remove_ends (U:=h) (fun i => drift d h (v+i))
    (fun i => drift_bound p h _) (le_refl j)
  simp only [ramp,Nat.add_assoc,Nat.cast_add,add_sub_cancel_left,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),mul_one] at a ⊢
  exact a

end Local470.Linear

/-! ## Cancellation by translating one period at a time -/

namespace Local470.Linear
open Finset Rotation

noncomputable def cov (v N h d f r : ℕ) :=
  ∑ i ∈ range N, ramp d h (v+i) * ramp f h (v+i+r)

noncomputable def price (N h Y Q R : ℕ) : ℝ :=
  N*((h:ℝ)*(4*Y/Q)) + 2*((R:ℝ)*Y)*h^2

lemma close_phase {d f Q R : ℕ} (fp : 0<f) (hq : 0<Q) (hr : 0<R)
    (good : ¬ Resonant Q R ((d:ℝ)/f)) (r : ℕ) :
    ∃ j≤R, ∀ h t : ℕ, |ramp f h (t+r) - ramp f h (t+j*d)| ≤ 4*(f:ℝ)/Q := by
  obtain ⟨j,hj,k,hk⟩ := hit hq hr (by positivity) good ((r:ℝ)/f)
  have diff : |(j:ℝ)*d-r-(k:ℝ)*f| ≤ 2*(f:ℝ)/Q := by
    have a := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg f)
    conv_lhs at a => rhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) f)]
    rw [← abs_mul,sub_mul,sub_mul,mul_assoc,
      div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)] at a
    exact a.trans_eq (by ring)
  refine ⟨j,hj,?_⟩
  intro h t
  rw [← ramp_period fp h (t+r) k.toNat,← ramp_period fp h (t+j*d) (-k).toNat]
  apply (ramp_lip fp h _ _).trans
  push_cast
  have e : (k.toNat:ℝ)-((-k).toNat:ℝ)=(k:ℝ) := by exact_mod_cast Int.toNat_sub_toNat_neg k
  rw [abs_sub_comm, show (t:ℝ)+j*d+(-k).toNat*f - (t+r+k.toNat*f) =
      j*d-r-(k:ℝ)*f by rw [← e]; ring]
  exact (mul_le_mul_of_nonneg_left diff (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

lemma cov_bound (v N h : ℕ) {d f : ℕ} (dp : 0<d) (fp : 0<f) :
    |cov v N h d f 0| ≤ N*(h:ℝ)^2 := by
  unfold cov
  apply (abs_sum_bound _ _ (C:=(h:ℝ)^2) ?_).trans_eq (by rw [card_range])
  intro i _
  rw [abs_mul,sq]
  exact mul_le_mul (ramp_bound dp _ _) (ramp_bound fp _ _) (abs_nonneg _) (by positivity)

lemma cov_difference (v N h : ℕ) {Y Q R d f : ℕ} (dp : 0<d) (fp : 0<f)
    (dy : d≤Y) (fy : f≤Y) (hq : 0<Q) (hr : 0<R)
    (good : ¬ Resonant Q R ((d:ℝ)/f)) (r : ℕ) :
    |cov v N h d f r - cov v N h d f 0| ≤ price N h Y Q R := by
  obtain ⟨j,hj,close⟩ := close_phase fp hq hr good r
  let F (i : ℕ) := ramp d h (v+i) * ramp f h (v+i)
  have sup (i : ℕ) : |F i|≤(h:ℝ)^2 := by
    unfold F
    rw [abs_mul,sq]
    exact mul_le_mul (ramp_bound dp _ _) (ramp_bound fp _ _) (abs_nonneg _) (by positivity)
  have ends := remove_ends (U:=N) F sup (Nat.mul_le_mul hj dy)
  rw [Nat.cast_mul] at ends
  apply (abs_sub_le _ (∑ i ∈ range N, F (j*d+i)) _).trans
  unfold price
  refine add_le_add ?_ (by simpa only [cov,F,add_zero] using ends)
  rw [cov,← sum_sub_distrib]
  apply (abs_sum_bound _ _ (C:=(h:ℝ)*(4*Y/Q)) ?_).trans_eq (by rw [card_range])
  intro i _
  unfold F
  rw [Nat.add_comm (j*d),← Nat.add_assoc,ramp_period dp,← mul_sub,abs_mul]
  exact mul_le_mul (ramp_bound dp h _) ((close h _).trans (by gcongr))
    (abs_nonneg _) (by positivity)

/-- Average over the full second period. The first ramp is unchanged along
translates by multiples of its own period, up to loss at the interval ends. -/
theorem cov_good (v N h : ℕ) {Y Q R d f : ℕ} (dp : 0<d) (fp : 0<f)
    (dy : d≤Y) (fy : f≤Y) (hq : 0<Q) (hr : 0<R)
    (good : ¬ Resonant Q R ((d:ℝ)/f)) :
    |cov v N h d f 0| ≤ price N h Y Q R := by
  have zero : ∑ r ∈ range f, cov v N h d f r = 0 := by
    unfold cov
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum,ramp_zero fp,mul_zero]
  have z := abs_sum_bound (range f) (fun r => cov v N h d f r - cov v N h d f 0)
    (fun r _ => cov_difference v N h dp fp dy fy hq hr good r)
  rw [sum_sub_distrib,zero,zero_sub,abs_neg,sum_const,card_range,nsmul_eq_mul,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)] at z
  exact le_of_mul_le_mul_left z (by positivity)

end Local470.Linear
#print axioms Local470.Linear.cov_good

/-! ## Exceptional slopes with the smaller divisor in the numerator -/

namespace Local470.Linear
open Finset Rotation Block
open scoped Classical

lemma resonant_band {d f Y Q R : ℕ} (fp : 0<f) (df : d≤f) (fy : f≤Y) (rp : 0<R)
    (bad : Resonant Q R ((d:ℝ)/f)) :
    ∃ z ∈ Icc 1 Q ×ˢ range (Q+2),
      (d:ℤ) ∈ near ((z.2:ℝ)*f/z.1) ((Y:ℝ)/R) := by
  obtain ⟨q,hq,lq,a,err⟩ := bad
  have pp : 0<(f:ℝ) := by positivity
  have one : (1:ℝ)≤q := by exact_mod_cast hq
  have qp : 0<(q:ℝ) := by positivity
  have qr : (q:ℝ) ≤ Q := by exact_mod_cast lq
  have norm : (q:ℝ)*(d/f:ℝ) ≤ q :=
    mul_le_of_le_one_right qp.le ((div_le_one pp).mpr (by exact_mod_cast df))
  have small : 1/((R:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
  have amax : (a:ℝ) < Q+2 := by linarith only [(abs_le.mp err).1,norm,small,qr]
  refine ⟨(q,a),mem_product.mpr ⟨mem_Icc.mpr ⟨hq,lq⟩,mem_range.mpr (by exact_mod_cast amax)⟩,?_⟩
  have near' : |(d:ℝ)-a*f/q| ≤ (Y:ℝ)/R := by
    have e : (d:ℝ)-a*f/q = ((q:ℝ)*(d/f:ℝ)-a)*((f:ℝ)/q) := by field_simp
    rw [e,abs_mul,abs_of_pos (by positivity : 0<(f:ℝ)/q)]
    have r : 1/((R:ℝ)+1) ≤ 1/(R:ℝ) := by gcongr; simp
    have l : (f:ℝ)/q ≤ Y := (div_le_self (by positivity) one).trans (by exact_mod_cast fy)
    exact (mul_le_mul (err.trans r) l (by positivity) (by positivity)).trans_eq (by ring)
  have p : 0≤(Y:ℝ)/R := by positivity
  simp only [near,mem_Icc]
  constructor
  · apply (Int.cast_le (R:=ℝ)).mp
    rw [Int.cast_natCast]
    linarith only [Int.floor_le ((a:ℝ)*f/q-2*((Y:ℝ)/R)),(abs_le.mp near').1,p]
  apply Int.le_floor.mpr
  rw [Int.cast_natCast]
  linarith only [(abs_le.mp near').2,p]

theorem bad_count {Y Q R f : ℕ} (fp : 0<f) (fy : f≤Y)
    (rp : 0<R) (ry : R≤Y) (qp : 0<Q) :
    (((Icc 1 f).filter fun d : ℕ => Resonant Q R ((d:ℝ)/f)).card:ℝ) ≤
      18*(Q:ℝ)^2*((Y:ℝ)/R) := by
  let T := Icc 1 Q ×ˢ range (Q+2)
  let J (z : ℕ × ℕ) := near ((z.2:ℝ)*f/z.1) ((Y:ℝ)/R)
  let B := (Icc 1 f).filter fun d : ℕ => Resonant Q R ((d:ℝ)/f)
  have num : B.card ≤ (T.biUnion J).card := by
    apply card_le_card_of_injOn (fun d : ℕ => (d:ℤ)) _ Int.ofNat_injective.injOn
    intro d hd
    obtain ⟨l,r⟩ := mem_filter.mp hd
    exact mem_biUnion.mpr (resonant_band fp (mem_Icc.mp l).2 fy rp r)
  have u : 1≤(Y:ℝ)/R := (one_le_div (by positivity)).mpr (by exact_mod_cast ry)
  have large : (T.card:ℝ) ≤ 3*(Q:ℝ)^2 := by
    unfold T
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range]
    push_cast
    have a : (1:ℝ) ≤ Q := by exact_mod_cast qp
    nlinarith
  apply le_trans (b:=∑ z ∈ T, ((J z).card:ℝ))
  · exact_mod_cast num.trans card_biUnion_le
  apply (sum_le_card_nsmul _ _ _ (fun z _ => near_card ((z.2:ℝ)*f/z.1) u)).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right large (by positivity : 0≤6*((Y:ℝ)/R))).trans_eq (by ring)

end Local470.Linear
#print axioms Local470.Linear.bad_count

/-! ## The mean square over an arbitrary interval -/

namespace Local470.Linear
open Finset Rotation
open scoped Classical

noncomputable def varianceCost (N h Y Q R : ℕ) :=
  2*(Y:ℝ)*(Y*price N h Y Q R + 18*(Q:ℝ)^2*((Y:ℝ)/R)*(N*(h:ℝ)^2))

lemma half_cov (v N h : ℕ) {Y Q R f : ℕ} (fp : 0<f) (fy : f≤Y)
    (rp : 0<R) (ry : R≤Y) (qp : 0<Q) :
    ∑ d ∈ Icc 1 f, |cov v N h d f 0| ≤
      Y*price N h Y Q R + 18*(Q:ℝ)^2*((Y:ℝ)/R)*(N*(h:ℝ)^2) := by
  let bad (d : ℕ) := Resonant Q R ((d:ℝ)/f)
  have nn : 0≤price N h Y Q R := by unfold price; positivity
  apply le_trans (b:=∑ d ∈ Icc 1 f, (price N h Y Q R + if bad d then N*(h:ℝ)^2 else 0))
  · apply sum_le_sum
    intro d hd
    obtain ⟨p,l⟩ := mem_Icc.mp hd
    by_cases b : bad d
    · rw [if_pos b]
      exact (cov_bound v N h p fp).trans (le_add_of_nonneg_left nn)
    rw [if_neg b,add_zero]
    exact cov_good v N h p fp (l.trans fy) fy qp rp b
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast fy) nn)
    (mul_le_mul_of_nonneg_right (bad_count fp fy rp ry qp) (by positivity))

lemma all_cov (v N h : ℕ) {Y Q R : ℕ} (rp : 0<R) (ry : R≤Y) (qp : 0<Q) :
    ∑ f ∈ Icc 1 Y, ∑ d ∈ Icc 1 Y, |cov v N h d f 0| ≤ varianceCost N h Y Q R := by
  let A (f d : ℕ) := if d≤f then |cov v N h d f 0| else 0
  have b (f d : ℕ) : |cov v N h d f 0| ≤ A f d + A d f := by
    have e : cov v N h f d 0 = cov v N h d f 0 := by
      unfold cov
      apply sum_congr rfl
      intro i _
      simp [mul_comm]
    unfold A
    rw [e]
    split_ifs <;> first | omega | linarith only [abs_nonneg (cov v N h d f 0)]
  have l (f : ℕ) (hf : f∈Icc 1 Y) : ∑ d ∈ Icc 1 Y, A f d ≤
      Y*price N h Y Q R + 18*(Q:ℝ)^2*((Y:ℝ)/R)*(N*(h:ℝ)^2) := by
    obtain ⟨p,r⟩ := mem_Icc.mp hf
    have e : (Icc 1 Y).filter (fun d => d≤f) = Icc 1 f := by
      ext i
      simp only [mem_filter,mem_Icc]
      omega
    unfold A
    rw [← sum_filter,e]
    exact half_cov v N h p r rp ry qp
  apply (sum_le_sum (fun f _ => sum_le_sum (fun d _ => b f d))).trans
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun f d => A d f),← two_mul,varianceCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using
    sum_le_card_nsmul _ _ _ l

noncomputable def bundle (h Y : ℕ) (a : ℕ → ℝ) (t : ℕ) :=
  ∑ d ∈ Icc 1 Y, a d * ramp d h t

/-- Finite dual estimate for the weighted sum of divisor fluctuations.
The interval can begin anywhere, with no averaging over its origin. -/
theorem variance (v N h : ℕ) {Y Q R : ℕ} (rp : 0<R) (ry : R≤Y) (qp : 0<Q)
    {a : ℕ → ℝ} (ha : ∀ d ∈ Icc 1 Y, |a d|≤1) :
    ∑ i ∈ range N, bundle h Y a (v+i)^2 ≤ varianceCost N h Y Q R := by
  have eq : ∑ i ∈ range N, bundle h Y a (v+i)^2 =
      ∑ f ∈ Icc 1 Y, ∑ d ∈ Icc 1 Y, (a f * a d)*cov v N h d f 0 := by
    simp only [bundle,sq,sum_mul,mul_sum,cov,add_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro i _
    ring
  rw [eq]
  apply le_trans _ (all_cov v N h rp ry qp)
  apply sum_le_sum
  intro f hf
  apply sum_le_sum
  intro d hd
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (mul_le_one₀ (ha _ hf) (abs_nonneg _) (ha _ hd))

end Local470.Linear
#print axioms Local470.Linear.variance

/-! ## Choice of the approximation parameters -/

namespace Local470.Linear
open Finset

lemma cost_scale {N h Z : ℕ} (p : 0<Z) (sz : h*Z^19 ≤ N) :
    varianceCost N h (h*Z) (Z^5) (Z^14) ≤ 48*(N:ℝ)*h^4/Z^2 := by
  have sm : (h:ℝ)*Z^19 ≤ N := by exact_mod_cast sz
  unfold varianceCost price
  push_cast
  field_simp
  nlinarith only [sm, mul_le_mul_of_nonneg_right sm (by positivity : 0≤(h:ℝ)^4)]

lemma cs {v N : ℕ} {a b : ℕ → ℝ} {S : ℝ} (ha : ∀ i∈range N, |a (v+i)|≤S) :
    (∑ i ∈ range N, a (v+i)*b (v+i))^2 ≤
      ((N:ℝ)*S^2)*(∑ i ∈ range N, b (v+i)^2) := by
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  have small (i : ℕ) (hi : i ∈ range N) : a (v+i)^2 ≤ S^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul _ _ _ small

theorem dual {N h Z : ℕ} (v : ℕ) (p : 0<Z) (hp : 0<h)
    (wide : Z^13 ≤ h) (sz : h*Z^19 ≤ N)
    {a b : ℕ → ℝ} {S : ℝ} (sp : 0≤S)
    (ha : ∀ d ∈ Icc 1 (h*Z), |a d|≤1) (hb : ∀ i ∈ range N, |b (v+i)|≤S) :
    |(∑ i ∈ range N, b (v+i)*bundle h (h*Z) a (v+i))/(h:ℝ)^2| ≤
      7*N*S/(Z:ℝ) := by
  have ry : Z^14 ≤ h*Z := by rw [pow_succ]; exact Nat.mul_le_mul_right _ wide
  have bound := (variance v N h (by positivity : 0<Z^14) ry (by positivity : 0<Z^5) ha).trans
    (cost_scale p sz)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [sq_abs,div_pow]
  apply (div_le_div_of_nonneg_right
    ((cs hb).trans (mul_le_mul_of_nonneg_left bound (by positivity))) (by positivity)).trans
  field_simp
  nlinarith only [sq_nonneg ((N:ℝ)*S),sq_nonneg S,sq_nonneg (N:ℝ)]

end Local470.Linear
#print axioms Local470.Linear.dual

/-! ## Exact transposition of the smoothing operator -/

namespace Local470.Linear
open Finset Wide470 Smooth

noncomputable def test (X D h : ℕ) (g : ℕ → ℝ) :=
  ∑ t ∈ range (X+D+h), W X D h t * g t
noncomputable def innerBox (h : ℕ) (g : ℕ → ℝ) (n : ℕ) :=
  ∑ t ∈ box n h, g t

lemma test_raw (X D h : ℕ) (g : ℕ → ℝ) :
    test X D h g =
      (∑ n ∈ range (X+D), error X D h n * innerBox h g n)/(h:ℝ)^2 := by
  simp only [test,W_nat,tent,div_mul_eq_mul_div,← sum_div,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [← sum_filter,innerBox,mul_sum]
  have sub : box n h ⊆ range (X+D+h) := by
    intro i hi
    have := (mem_Ico.mp hi).2
    exact mem_range.mpr (by have := mem_range.mp hn; omega)
  rw [filter_mem_eq_inter,inter_eq_right.mpr sub]

lemma transpose_error (X D h : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range (X+D), error X D h n * f n =
      ∑ i ∈ region X D, centered X D i *
        ∑ n ∈ (range (X+D)).filter (fun n => i∈box n h), f n := by
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=region X D)]
  apply sum_congr rfl
  intro n _
  rw [error,sum_mul,← sum_filter]
  symm
  apply sum_subset (fun i hi => (mem_filter.mp hi).2)
  intro i hi miss
  have bad : i∉region X D := fun he => miss (mem_filter.mpr ⟨he,hi⟩)
  simp [centered,bad]

/-- Transpose the two moving sums with the same endpoints used in corr.
The off-by-one in the inner start is needed for the floor identity. -/
theorem adjoint_test {X D h : ℕ} (away : D+h≤X) (g : ℕ → ℝ) :
    test X D h g =
      (∑ i ∈ region X D, centered X D i *
        ∑ j ∈ range h, innerBox h g (i-h+j+1))/(h:ℝ)^2 := by
  rw [test_raw,transpose_error]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [region,mem_Ico] at hi
  have e : (range (X+D)).filter (fun n => i ∈ box n h) = Ico (i-h+1) (i+1) := by
    ext n
    simp only [mem_filter,mem_range,box,mem_Ico]
    omega
  rw [e,sum_Ico_eq_sum_range,show i+1-(i-h+1)=h by omega]
  simp only [Nat.add_right_comm (i-h) 1]

lemma test_one {X D h : ℕ} (away : D+h≤X) (hp : 0<h) :
    test X D h (fun _ => 1) = ∑ i ∈ region X D, centered X D i := by
  rw [adjoint_test away,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [innerBox,box,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,card_range,nsmul_eq_mul]
  field_simp

noncomputable def multiple (X D h d : ℕ) := test X D h (spike d)
noncomputable def deviation (X D h d : ℕ) :=
  multiple X D h d - test X D h (fun _ => 1)/d

lemma inner_dvd (d h t : ℕ) :
    innerBox h (spike d) (t+1) = drift d h t + (h:ℝ)/d := by
  rw [innerBox,box,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,drift,sub_add_cancel]
  simp only [Nat.add_right_comm t 1]

lemma evaluate {X D h : ℕ} (away : D+h≤X) (hp : 0<h) (d : ℕ) :
    deviation X D h d = (∑ i ∈ region X D, centered X D i * ramp d h (i-h))/(h:ℝ)^2 := by
  rw [deviation,multiple,adjoint_test away,test_one away hp,sum_div,sum_div,sum_div,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [inner_dvd]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,ramp]
  field_simp
  ring

end Local470.Linear
#print axioms Local470.Linear.evaluate

/-! ## A bound for the sum of absolute deviations -/

namespace Local470.Linear
open Finset Wide470 Smooth

lemma signed_deviation {X D h Y : ℕ} (away : D+h≤X) (hp : 0<h) (a : ℕ → ℝ) :
    ∑ d ∈ Icc 1 Y, a d * deviation X D h d =
      (∑ i ∈ range (2*D), centered X D (X-D-h+i+h) *
        bundle h Y a (X-D-h+i))/(h:ℝ)^2 := by
  simp_rw [evaluate away hp,← mul_div_assoc, mul_sum]
  rw [← sum_div,sum_comm]
  unfold region
  rw [sum_Ico_eq_sum_range,show X+D-(X-D)=2*D by omega]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show X-D-h+i+h=X-D+i by omega,show X-D+i-h=X-D-h+i by omega,bundle,mul_sum]
  apply sum_congr rfl
  intro d _
  ring

/-- Average absolute deviation from the mean divided by the modulus.
This estimate uses the pointwise bound on the centered function only. -/
theorem deviations {X D h Z : ℕ} {S : ℝ} (away : D+h≤X)
    (hp : 0<h) (p : 0<Z) (wide : Z^13≤h) (sz : h*Z^19 ≤ 2*D)
    (sp : 0≤S) (sup : ∀ i, |centered X D i|≤S) :
    ∑ d ∈ Icc 1 (h*Z), |deviation X D h d| ≤ 14*D*S/(Z:ℝ) := by
  let a (d : ℕ) : ℝ := if 0 ≤ deviation X D h d then 1 else -1
  have ha (d : ℕ) (_ : d∈Icc 1 (h*Z)) : |a d|≤1 := by unfold a; split_ifs <;> norm_num
  have e (d : ℕ) : |deviation X D h d|=a d * deviation X D h d := by
    unfold a
    split_ifs with b
    · rw [abs_of_nonneg b,one_mul]
    rw [abs_of_neg (lt_of_not_ge b),neg_one_mul]
  simp_rw [e]
  rw [signed_deviation away hp]
  exact ((le_abs_self _).trans (dual (X-D-h) p hp wide sz sp ha
    (b:=fun j => centered X D (j+h)) (fun _ _ => sup _))).trans_eq (by push_cast; ring)

lemma support_band {n : ℕ} (a : 5≤n) :
    D n+side n ≤ X n ∧ Mean.band n =
      ((Ico (X n-D n-side n) (X n+D n+side n)).image (fun i : ℕ => (i:ℤ))) := by
  obtain ⟨hp,hd,e,_⟩ := dyadic a
  have high : 2*D n ≤ X n := by
    have d := Nat.cast_nonneg (α:=ℝ) (D n)
    exact_mod_cast (show 2*(D n:ℝ) ≤ X n by nlinarith only [e,mul_le_mul_of_nonneg_left hp.le d])
  refine ⟨by omega,?_⟩
  ext i
  simp only [Mean.band,mem_Ico,mem_image]
  constructor
  · intro l
    exact ⟨i.toNat,by omega,by omega⟩
  rintro ⟨x,h,rfl⟩
  omega

lemma total_eq {n : ℕ} (a : 5≤n) :
    test (X n) (D n) (side n) (fun _ => 1) = Mean.total n := by
  have e := (support_band a).2
  rw [Mean.total,e,sum_image (by intro i _ j _ eq; exact Int.ofNat_injective eq)]
  simp only [test,mul_one,Int.cast_natCast,weight]
  symm
  apply sum_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
  intro i hi h
  by_contra nz
  have g : weight n (↑(i:ℤ):ℝ) ≠ 0 := by rw [Int.cast_natCast]; exact nz
  have z := Mean.inside n _ g
  rw [e] at z
  obtain ⟨j,hj,ej⟩ := mem_image.mp z
  exact h ((show j=i from Int.ofNat_injective ej) ▸ hj)

end Local470.Linear
#print axioms Local470.Linear.deviations

/-! ## Type I estimate on the dyadic sequence -/

namespace Local470.Linear
open Finset Wide470 Smooth Bilinear

/-- An admissible gain growing as a fixed power of X. -/
def gain (n : ℕ) := 2^(n^10/32)
noncomputable def level (n : ℕ) := side n * gain n
noncomputable def L (n : ℕ) := (k n:ℝ)+4

lemma admissible {n : ℕ} (a : 5≤n) :
    0<gain n ∧ gain n^13≤side n ∧ side n*gain n^19 ≤ D n ∧ level n ≤ 2^(k n+2) := by
  have bounds := third_bounds n
  have large : 25*n ≤ n^10 := by
    have q : n^3 ≤ n^10 := Nat.pow_le_pow_right (by omega) (by decide)
    apply le_trans _ q
    rw [pow_succ n 2]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left a 2)
  refine ⟨by unfold gain; positivity,?_,?_,?_⟩
  · unfold gain side Fold470.H m
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold D X side Fold470.H gain m
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold level side Fold470.H gain m
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma prime_bound (n i : ℕ) : |centered (X n) (D n) i| ≤ L n := by
  have enough : X n+D n ≤ 2^(k n+3) := by
    have d : D n ≤ X n := Nat.div_le_self _ _
    rw [show k n+3=k n+2+1 by omega,pow_succ]
    unfold X at *
    omega
  apply (centered_bound enough i).trans_eq
  unfold L
  push_cast
  ring

theorem distribution {n : ℕ} (a : 5≤n) :
    ∑ d ∈ Icc 1 (level n),
      |multiple (X n) (D n) (side n) d - Mean.total n/d| ≤
        14*(D n:ℝ)*L n/gain n := by
  obtain ⟨gp,wide,sz,_⟩ := admissible a
  rw [← total_eq a]
  exact deviations (support_band a).1 (by unfold side Fold470.H; positivity) gp wide
    (by omega) (by unfold L; positivity) (prime_bound n)

lemma mean_saving {n : ℕ} {P Q : ℝ} (a : 5≤n) (p : 0<P) (q : 0<Q)
    (budget : Q^8 ≤ P^5) (input : ThirdEnergy n P) :
    |Mean.total n| ≤ 9*(D n:ℝ)/Q := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (by positivity)
  apply (Mean.total_bound a input p).trans
  rw [div_pow,← mul_div_assoc]
  apply div_le_div₀ (by positivity) _ (by positivity) budget
  rw [mul_pow,mul_pow, mul_assoc,← pow_add]
  gcongr <;> norm_num

lemma sum_recip {n : ℕ} (a : 5≤n) :
    ∑ d ∈ Icc 1 (level n), (1:ℝ)/d ≤ L n := by
  apply le_trans _ ((dyadic_harmonic (k n+2)).trans (show ((k n+2:ℕ):ℝ)+1 ≤ L n by
    unfold L; push_cast; linarith))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (admissible a).2.2.2)
    (fun _ _ _ => by positivity)

/-- Type I bound for all moduli up to level n with an absolute value for each modulus. Only the
zero frequency uses the energy hypothesis. The other term is unconditional. -/
theorem typeI {n : ℕ} {P Q : ℝ} (a : 5≤n) (p : 0<P) (q : 0<Q)
    (budget : Q^8 ≤ P^5) (input : ThirdEnergy n P) :
    ∑ d ∈ Icc 1 (level n), |multiple (X n) (D n) (side n) d| ≤
      (D n:ℝ)*L n*(14/gain n + 9/Q) := by
  have m := mean_saving a p q budget input
  have h := distribution a
  have l := sum_recip a
  apply le_trans (b:=∑ d ∈ Icc 1 (level n),
    (|multiple (X n) (D n) (side n) d - Mean.total n/d| + |Mean.total n| * (1/d)))
  · apply sum_le_sum
    intro d _
    have t := abs_sub_le (multiple (X n) (D n) (side n) d) (Mean.total n/d) 0
    rw [sub_zero,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at t
    rw [mul_one_div]
    exact t
  rw [sum_add_distrib,← mul_sum]
  exact (add_le_add h (mul_le_mul m l (by positivity) (by positivity))).trans_eq (by ring)

end Local470.Linear
#print axioms Local470.Linear.distribution
#print axioms Local470.Linear.typeI
