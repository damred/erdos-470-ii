/-
Erdős 470(ii). Averaging the multiplicative rectangles.
Lean and Mathlib v4.33.1. SPDX-License-Identifier: Apache-2.0

Window.rectangle_saving bounds the error in replacing a rectangle sum by
integrals with shifts dX/m and em. The proof uses rational approximation,
translation of finite sums, and the resonance count from Erdos470Local.
It covers both the change of variables preceding (5) and the averaging in (5).
It does not assume or establish LocalMeanSquare.
-/
import Erdos470Local
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! ## Nonexceptional rotations -/

namespace Local470.Rotation
open Finset

/-- A slope is exceptional if a small positive integer multiple nearly hits ℤ. -/
def Resonant (Q R : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℕ, |(q:ℝ)*x - a| ≤ 1/((R:ℝ)+1)

/-- For nonnegative slopes the numerator can be taken in ℕ. -/
lemma approx {R : ℕ} (p : 0 < R) {x : ℝ} (hx : 0 ≤ x) :
    ∃ a q : ℕ, 0 < q ∧ q ≤ R ∧ a.Coprime q ∧
      |(q:ℝ)*x - a| ≤ 1/((R:ℝ)+1) := by
  obtain ⟨z,err,le⟩ := Real.exists_rat_abs_sub_le_and_den_le x p
  have q := z.den_pos
  have qr : 0 < (z.den:ℝ) := by exact_mod_cast q
  rw [Rat.cast_def, ← div_div, le_div_iff₀ qr] at err
  conv_lhs at err => rhs; rw [← abs_of_pos qr]
  rw [← abs_mul,
    sub_mul,div_mul_cancel₀ _ qr.ne',mul_comm x] at err
  refine ⟨z.num.natAbs,z.den,q,le,z.reduced,?_⟩
  have e : (z.num.natAbs:ℝ) = |(z.num:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [e, ← abs_of_nonneg (show 0≤(z.den:ℝ)*x by positivity)]
  exact (abs_abs_sub_abs_le _ _).trans err

lemma residues {a q : ℕ} (cop : a.Coprime q) (i : ℕ) (hi : i < q) :
    ∃ d : ℕ, d < q ∧ (a*d)%q = i := by
  let f := fun j => (a*j)%q
  have inj : Set.InjOn f (range q : Set ℕ) := by
    intro j hj k hk he
    have e : j ≡ k [MOD q] := Nat.ModEq.cancel_left_of_coprime cop.symm he
    change j%q=k%q at e
    rwa [Nat.mod_eq_of_lt (mem_range.mp hj),Nat.mod_eq_of_lt (mem_range.mp hk)] at e
  have sub : (range q).image f ⊆ range q := by
    intro j hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have same := eq_of_subset_of_card_le sub (card_image_iff.mpr inj).ge
  have h : i ∈ (range q).image f := same.symm ▸ mem_range.mpr hi
  obtain ⟨d,hd,e⟩ := mem_image.mp h
  exact ⟨d,mem_range.mp hd,e⟩

/-- A nonexceptional rotation comes within 2/Q of every target in at most R steps. -/
theorem hit {Q R : ℕ} {x : ℝ} (hq : 0 < Q) (hr : 0 < R) (hx : 0 ≤ x)
    (good : ¬ Resonant Q R x) (t : ℝ) :
    ∃ d : ℕ, d ≤ R ∧ ∃ k : ℤ, |(d:ℝ)*x - t - k| ≤ 2/(Q:ℝ) := by
  obtain ⟨a,q,p,r,c,e⟩ := approx hr hx
  have large : Q < q := lt_of_not_ge (fun l => good ⟨q,p,l,a,e⟩)
  have pq : 0 < (q:ℝ) := by exact_mod_cast p
  have pQ : 0 < (Q:ℝ) := by exact_mod_cast hq
  let y := (q:ℝ)*Int.fract t
  have yp : 0 ≤ y := mul_nonneg pq.le (Int.fract_nonneg _)
  have yu : y < q := mul_lt_of_lt_one_right pq (Int.fract_lt_one t)
  let i := ⌊y⌋₊
  obtain ⟨d,hd,m⟩ := residues c i (by exact_mod_cast (Nat.floor_le yp).trans_lt yu)
  let j := a*d/q
  have de : (i:ℝ) + (q:ℝ)*j = (a:ℝ)*d := by
    exact_mod_cast (show i + q*j = a*d from m ▸ Nat.mod_add_div (a*d) q)
  have v : (d:ℝ) * |(q:ℝ)*x-a| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show d ≤ R+1 by omega)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),← abs_mul] at v
  have diff : |(i:ℝ) - q*Int.fract t| ≤ 1 := by
    change |(⌊y⌋₊:ℝ)-y|≤1
    rw [abs_le]
    constructor <;> linarith only [Nat.floor_le yp,Nat.lt_floor_add_one y]
  refine ⟨d,hd.le.trans r, (j:ℤ)-⌊t⌋,?_⟩
  push_cast
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
    pQ (by exact_mod_cast large.le : (Q:ℝ)≤q))
  rw [le_div_iff₀ pq]
  conv_lhs => rhs; rw [← abs_of_pos pq]
  rw [← abs_mul]
  have z := congrArg (fun u : ℝ => (q:ℝ)*u) (Int.floor_add_fract t)
  rw [abs_le]
  constructor <;> nlinarith only [de,z,(abs_le.mp v).1,(abs_le.mp v).2,
    (abs_le.mp diff).1,(abs_le.mp diff).2]
end Local470.Rotation

/-! ## Counting exceptional block origins -/

namespace Local470.Rotation
open Finset
open scoped Classical

private lemma one_count {p M U δ v : ℝ} (m : 0 < M) (u : 0 < U)
    (pp : 0 < p) (den : M^2 ≤ 4*p) (d : 0 ≤ δ) (ds : δ ≤ 1) (T : Finset ℕ)
    (all : ∀ i ∈ T, let y := v+(i:ℝ)*U
      M ≤ y ∧ y ≤ 2*M ∧ ∃ a : ℕ, |p/y^2-a| ≤ δ) :
    (T.card:ℝ) ≤ 144*δ*M/U + 9*p/M^2 := by
  let C := ⌊p/M^2⌋₊+2
  let H := ⌊16*δ*M^3/(p*U)⌋₊+1
  let label := fun i => if hi : i ∈ T then Classical.choose (all i hi).2.2 else 0
  have above : 16*δ*M^3 < p*U*H := by
    rw [mul_comm (p*U),← div_lt_iff₀ (by positivity)]
    unfold H
    push_cast
    exact Nat.lt_floor_add_one _
  have estimate : T.card ≤ C*H := by
    apply resonance_count (start:=v) T label m u pp above
    intro i hi
    let y := v+(i:ℝ)*U
    have low : M ≤ y := (all i hi).1
    have near : |p/y^2 - label i| ≤ δ := by
      rw [show label i = Classical.choose (all i hi).2.2 by simp [label,hi]]
      exact Classical.choose_spec (all i hi).2.2
    refine ⟨low,(all i hi).2.1,?_,near⟩
    have high := div_le_div_of_nonneg_left pp.le (by positivity)
      (pow_le_pow_left₀ m.le low 2)
    have z : (label i:ℝ)<(C:ℝ) := by
      unfold C
      push_cast
      linarith only [high,(abs_le.mp near).1,ds,Nat.lt_floor_add_one (p/M^2)]
    exact_mod_cast z
  have small : (C:ℝ) ≤ 9 * (p/M^2) := by
    have h : 1 ≤ 4*(p/M^2) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      exact den
    unfold C
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ p/M^2),h]
  have short : (H:ℝ) ≤ 16*δ*M^3/(p*U)+1 := by
    unfold H
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  calc
    _ ≤ (C:ℝ)*H := by exact_mod_cast estimate
    _ ≤ 9*(p/M^2)*(16*δ*M^3/(p*U)+1) := mul_le_mul small short (by positivity) (by positivity)
    _ = _ := by field_simp; ring

noncomputable def exceptional (T : Finset ℕ) (X M₀ U : ℝ) (Q R : ℕ) :=
  T.filter (fun i : ℕ => Resonant Q R (X/(M₀+(i:ℝ)*U)^2))

/-- The union over denominators is bounded before any block function is chosen. -/
theorem count {M X U v : ℝ} (m : 0<M) (u : 0<U) (xp : 0<X) (mx : M^2 ≤ 4*X)
    (T : Finset ℕ) (in_band : ∀ i ∈ T, M ≤ v+(i:ℝ)*U ∧ v+(i:ℝ)*U ≤ 2*M)
    (Q R : ℕ) :
    ((exceptional T X v U Q R).card:ℝ) ≤
      Q*(144*(1/((R:ℝ)+1))*M/U + 9*(Q*X)/M^2) := by
  let δ : ℝ := 1/((R:ℝ)+1)
  have d : 0 ≤ δ := by unfold δ; positivity
  have ds : δ ≤ 1 := by unfold δ; rw [div_le_one (by positivity)]; simp
  let bad (q : ℕ) := T.filter (fun i : ℕ => ∃ a : ℕ, |(q:ℝ)*X/(v+i*U)^2-a| ≤ δ)
  have sub : exceptional T X v U Q R ⊆ (Icc 1 Q).biUnion bad := by
    intro i hi
    obtain ⟨ht,q,lo,up,a,near⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨lo,up⟩,
      mem_filter.mpr ⟨ht,a,by rw [mul_div_assoc]; exact near⟩⟩
  have bound (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ((bad q).card:ℝ) ≤ 144*δ*M/U + 9*(Q*X)/M^2 := by
    have l : (1:ℝ)≤q := by exact_mod_cast (mem_Icc.mp hq).1
    have r : (q:ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).2
    have p : X ≤ q*X := le_mul_of_one_le_left xp.le l
    apply (one_count (v:=v) m u (xp.trans_le p)
      (mx.trans (mul_le_mul_of_nonneg_left p (by norm_num))) d ds (bad q) ?_).trans
    · gcongr
    intro i hi
    obtain ⟨ht,near⟩ := mem_filter.mp hi
    exact ⟨(in_band _ ht).1,(in_band _ ht).2,near⟩
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ((bad q).card:ℝ) := by
      exact_mod_cast ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _q ∈ Icc 1 Q, (144*δ*M/U + 9*(Q*X)/M^2) := sum_le_sum bound
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

end Local470.Rotation
#print axioms Local470.Rotation.count

/-! ## Averaging by translation -/

namespace Local470.Rotation
open Finset MeasureTheory

lemma abs_sum_bound {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    {C : ℝ} (h : ∀ i ∈ T, |f i| ≤ C) :
    |∑ i ∈ T, f i| ≤ (T.card:ℝ)*C := by
  rw [← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h)

lemma abs_sub_bound {x y C : ℝ} (a : |x| ≤ C) (b : |y| ≤ C) :
    |x - y| ≤ 2*C := by
  apply (abs_sub _ _).trans
  linarith

lemma remove_ends {B : ℝ} {d U R : ℕ} (f : ℕ → ℝ)
    (bound : ∀ i, |f i| ≤ B) (step : d ≤ R) :
    |(∑ j ∈ range U, f (d+j)) - ∑ j ∈ range U, f j| ≤ 2*(R:ℝ)*B := by
  have eq := sum_range_add f d U
  rw [Nat.add_comm, sum_range_add] at eq
  have a := abs_sum_bound (range d) (fun i => f (U+i)) (fun _ _ => bound _)
  have b := abs_sum_bound (range d) f (fun _ _ => bound _)
  rw [card_range] at a b
  rw [show (∑ j ∈ range U, f (d+j)) - ∑ j ∈ range U, f j =
    (∑ j ∈ range d, f (U+j)) - ∑ j ∈ range d, f j by linarith only [eq]]
  apply (abs_sub_bound a b).trans
  have w := (abs_nonneg _).trans (bound 0)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast step : (d:ℝ)≤R) w) (by norm_num)

noncomputable def orbit (G : ℝ → ℝ) (U : ℕ) (x t : ℝ) :=
  ∑ j ∈ range U, G ((j:ℝ)*x + t)

lemma translate {Q R : ℕ} {x B C : ℝ} (U : ℕ)
    (hq : 0 < Q) (hr : 0 < R) (hx : 0 ≤ x) (good : ¬ Resonant Q R x)
    {G : ℝ → ℝ} (per : Function.Periodic G 1) (bound : ∀ t, |G t| ≤ B)
    (cp : 0 ≤ C) (lip : ∀ y z, |G y-G z| ≤ C*|y-z|) (t : ℝ) :
    |orbit G U x t - orbit G U x 0| ≤ U*(C*(2/(Q:ℝ))) + 2*R*B := by
  obtain ⟨d,hd,k,hk⟩ := hit hq hr hx good t
  let f := fun j : ℕ => G ((j:ℝ)*x)
  have hper : Function.Periodic G (k:ℝ) := by simpa using per.int_mul k
  apply (abs_sub_le _ (∑ j ∈ range U, f (d+j)) _).trans
  apply add_le_add
  · rw [orbit,← sum_sub_distrib]
    apply (abs_sum_bound _ _ (C:=C*(2/(Q:ℝ))) ?_).trans_eq (by rw [card_range])
    intro j _
    unfold f
    rw [← hper.sub_eq (((d+j:ℕ):ℝ)*x)]
    refine (lip _ _).trans (mul_le_mul_of_nonneg_left ?_ cp)
    rw [abs_sub_comm]
    push_cast
    rw [show ((d:ℝ)+j)*x - k - (j*x+t) = d*x-t-k by ring]
    exact hk
  simpa only [orbit,f,add_zero] using remove_ends (U:=U) f (fun _ => bound _) hd

lemma abs_unit_integral (g : ℝ → ℝ) {C : ℝ} (h : ∀ t, |g t|≤C) :
    |∫ t in (0:ℝ)..1, g t| ≤ C := by
  simpa only [Real.norm_eq_abs, sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f:=g) (a:=0) (b:=1)
      (C:=C) (fun t _ => by rw [Real.norm_eq_abs]; exact h t))

/-- Average a good rotation by comparing its initial sum with every translate.
The two end intervals have at most R terms apiece. -/
theorem orbit_bound {Q R : ℕ} {x B C : ℝ} (U : ℕ)
    (hq : 0 < Q) (hr : 0 < R) (hx : 0 ≤ x) (good : ¬ Resonant Q R x)
    {G : ℝ → ℝ} (per : Function.Periodic G 1) (bound : ∀ t, |G t| ≤ B)
    (cp : 0 ≤ C) (lip : ∀ y z, |G y-G z| ≤ C*|y-z|) :
    |orbit G U x 0 - (U:ℝ)*(∫ t in (0:ℝ)..1, G t)| ≤
      U*(C*(2/(Q:ℝ))) + 2*R*B := by
  have cg : Continuous G := (show LipschitzWith ⟨C,cp⟩ G from
    lipschitzWith_iff_dist_le_mul.mpr (by
      intro y z
      rw [Real.dist_eq,Real.dist_eq]
      exact lip y z)).continuous
  have integ (j : ℕ) : IntervalIntegrable (fun t => G (j*x+t)) volume 0 1 :=
    (cg.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have eq : (∫ t in (0:ℝ)..1, orbit G U x t) = U*(∫ t in (0:ℝ)..1, G t) := by
    unfold orbit
    rw [intervalIntegral.integral_finsetSum (fun j _ => integ j)]
    conv_rhs => rw [← card_range U,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_comp_add_left,add_zero,per.intervalIntegral_add_eq _ 0,
        zero_add]
  have z := abs_unit_integral _ (translate U hq hr hx good per bound cp lip)
  have co : Continuous (orbit G U x) := by
    unfold orbit
    exact continuous_finsetSum _ (fun j _ => cg.comp (continuous_const.add continuous_id))
  rw [intervalIntegral.integral_sub (co.intervalIntegrable _ _)
        (intervalIntegrable_const),eq,intervalIntegral.integral_const,sub_zero,
        one_smul,abs_sub_comm] at z
  exact z

end Local470.Rotation
#print axioms Local470.Rotation.orbit_bound

/-! ## The averaged rotation bound -/

namespace Local470.Rotation
open Finset
open scoped Classical

noncomputable def discrepancy (M X : ℝ) (U Q R : ℕ) :=
  (R:ℝ)/U + Q * (144 / ((R:ℝ)+1) + 9 * Q * X * U / M^3)

lemma any_orbit {B : ℝ} (U : ℕ) (x : ℝ) {G : ℝ → ℝ} (b : ∀ t, |G t| ≤ B) :
    |orbit G U x 0 - (U:ℝ)*(∫ t in (0:ℝ)..1, G t)| ≤ 2*(U*B) := by
  apply abs_sub_bound
  · simpa only [orbit,card_range] using
      abs_sum_bound (range U) (fun j => G (j*x+0)) (fun _ _ => b _)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_unit_integral G b) (by positivity)

/-- Explicit averaged quadrature error. Every origin may use a different periodic
function. Only the sup norm and the Lipschitz bound have to be uniform. -/
theorem average {M X v B C : ℝ} {U Q R : ℕ} (T : Finset ℕ) (G : ℕ → ℝ → ℝ)
    (m : 0<M) (xp : 0<X) (mx : M^2 ≤ 4*X)
    (up : 0<U) (hq : 0<Q) (hr : 0<R) (bp : 0≤B) (cp : 0≤C)
    (size : (T.card:ℝ)*U ≤ M)
    (in_band : ∀ i ∈ T, M ≤ v+(i:ℝ)*U ∧ v+(i:ℝ)*U ≤ 2*M)
    (per : ∀ i ∈ T, Function.Periodic (G i) 1)
    (bound : ∀ i ∈ T, ∀ t, |G i t| ≤ B)
    (lip : ∀ i ∈ T, ∀ y z, |G i y-G i z| ≤ C*|y-z|) :
    (∑ i ∈ T, |orbit (G i) U (X/(v+i*U)^2) 0 -
      (U:ℝ)*(∫ t in (0:ℝ)..1, G i t)|) ≤
      M*(C*(2/(Q:ℝ)) + 2*B*discrepancy M X U Q R) := by
  have u : 0<(U:ℝ) := by exact_mod_cast up
  let price : ℝ := U*(C*(2/(Q:ℝ)))+2*R*B
  have p : 0≤price := by unfold price; positivity
  have idx : 0≤2*((U:ℝ)*B) := by positivity
  let bad (i : ℕ) := Resonant Q R (X/(v+i*U)^2)
  apply le_trans (b:=∑ i ∈ T, (price + if bad i then 2*((U:ℝ)*B) else 0))
  · apply sum_le_sum
    intro i hi
    by_cases small : bad i
    · rw [if_pos small]
      exact (any_orbit U _ (bound i hi)).trans (le_add_of_nonneg_left p)
    rw [if_neg small,add_zero]
    exact orbit_bound U hq hr (div_nonneg xp.le (sq_nonneg _)) small
      (per i hi) (bound i hi) cp (lip i hi)
  have exceptional_size := count m u xp mx T in_band Q R
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  have first : (T.card:ℝ) ≤ M / U := (le_div_iff₀ u).mpr size
  refine (add_le_add (mul_le_mul_of_nonneg_right first p)
    (mul_le_mul_of_nonneg_right exceptional_size idx)).trans_eq ?_
  unfold price discrepancy
  field_simp
  ring

end Local470.Rotation
#print axioms Local470.Rotation.average

/-! ## Periodization of compactly supported rows -/

namespace Local470.Block
open Finset Rotation

/-- Sums over integer translates of a compactly supported row. -/
noncomputable def sample (f : ℝ → ℝ) (v t : ℝ) :=
  ∑ᶠ i : ℤ, f (v*((i:ℝ)+t))

def Supported (f : ℝ → ℝ) (X D : ℝ) : Prop :=
  ∀ z, f z ≠ 0 → |z-X| ≤ 2*D

noncomputable def near (c B : ℝ) := Icc ⌊c-2*B⌋ ⌊c+2*B⌋

lemma near_card (c : ℝ) {B : ℝ} (b : 1≤B) : ((near c B).card:ℝ) ≤ 6*B := by
  have monot : ⌊c-2*B⌋ ≤ ⌊c+2*B⌋ := Int.floor_mono (by linarith)
  rw [near,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [Int.floor_le (c+2*B),Int.lt_floor_add_one (c-2*B),b]

lemma near_both (c d : ℝ) {B : ℝ} (b : 1≤B) :
    ((near c B ∪ near d B).card:ℝ) ≤ 12*B := by
  have h : ((near c B ∪ near d B).card:ℝ) ≤
      (near c B).card+(near d B).card := by exact_mod_cast card_union_le _ _
  linarith only [h,near_card c b,near_card d b]

lemma support_close {f : ℝ → ℝ} {M X D v t : ℝ} (m : 0<M) (d : 0≤D)
    (mv : M≤v) (hf : Supported f X D) {i : ℤ} (hi : f (v*((i:ℝ)+t))≠0) :
    |(i:ℝ)-(X/v-t)| ≤ 2*(D/M) := by
  have vp := m.trans_le mv
  have eq : (i:ℝ)-(X/v-t) = (v*((i:ℝ)+t)-X)/v := by field_simp; ring
  rw [eq,abs_div,abs_of_pos vp,← mul_div_assoc]
  exact div_le_div₀ (by positivity) (hf _ hi) m mv

lemma sample_eq {f : ℝ → ℝ} {M X D v : ℝ} (m : 0<M) (d : 0≤D)
    (mv : M≤v) (hf : Supported f X D) (t : ℝ) (T : Finset ℤ)
    (sub : near (X/v-t) (D/M) ⊆ T) :
    sample f v t = ∑ i ∈ T, f (v*((i:ℝ)+t)) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  have h := abs_le.mp (support_close m d mv hf (t:=t) (i:=i) hi)
  apply sub
  apply mem_Icc.mpr
  refine ⟨?_,Int.le_floor.mpr (by linarith only [h.2])⟩
  apply Int.cast_le (R:=ℝ) |>.mp
  linarith only [Int.floor_le (X/v-t-2*(D/M)),h.1]

lemma sample_periodic (f : ℝ → ℝ) (v : ℝ) : Function.Periodic (sample f v) 1 := by
  intro t
  let F : ℤ → ℝ := fun i => f (v*((i:ℝ)+t))
  have e (i : ℤ) : f (v*((i:ℝ)+(t+1))) = F ((Equiv.addRight (1:ℤ)) i) := by
    change _ = f (v*(((i+1:ℤ):ℝ)+t))
    push_cast
    ring_nf
  unfold sample
  simp_rw [e]
  exact finsum_comp_equiv (Equiv.addRight (1:ℤ)) (f:=F)

lemma sample_bound {f : ℝ → ℝ} {M X D v S : ℝ} (m : 0<M) (d : 0≤D)
    (b : 1≤D/M) (mv : M≤v) (hf : Supported f X D)
    (sp : 0≤S) (sup : ∀ z, |f z|≤S) (t : ℝ) :
    |sample f v t| ≤ 6*(D/M)*S := by
  rw [sample_eq m d mv hf t _ (Subset.refl _)]
  exact (abs_sum_bound _ _ (fun _ _ => sup _)).trans
    (mul_le_mul_of_nonneg_right (near_card _ b) sp)

lemma sample_lip {f : ℝ → ℝ} {M X D v L : ℝ} (m : 0<M) (d : 0≤D)
    (b : 1≤D/M) (mv : M≤v) (vm : v≤2*M) (hf : Supported f X D)
    (lp : 0≤L) (lip : ∀ x y, |f x-f y| ≤ L*|x-y|) (s t : ℝ) :
    |sample f v s - sample f v t| ≤ 24*D*L*|s-t| := by
  let T := near (X/v-s) (D/M) ∪ near (X/v-t) (D/M)
  have vp := m.trans_le mv
  rw [sample_eq m d mv hf s T subset_union_left,
    sample_eq m d mv hf t T subset_union_right,← sum_sub_distrib]
  apply le_trans (b:=(T.card:ℝ)*(L*(2*M*|s-t|)))
  · apply abs_sum_bound
    intro i _
    apply (lip _ _).trans
    rw [← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos vp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vm (abs_nonneg _)) lp
  apply (mul_le_mul_of_nonneg_right (near_both _ _ b) (by positivity :
    0 ≤ L*(2*M*|s-t|))).trans_eq
  field_simp
  ring

end Local470.Block

/-! ## Identifying the mean with a row integral -/

namespace Local470.Block
open Finset MeasureTheory intervalIntegral

lemma sample_unit {v X D : ℝ} {K : ℕ} {f : ℝ → ℝ}
    (vp : 0 < v) (low : 2*D < X) (up : X+2*D < v*K) (hf : Supported f X D)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    sample f v t = ∑ n ∈ range K, f (v*((n:ℝ)+t)) := by
  let T := (range K).image (fun n : ℕ => (n:ℤ))
  have sub : Function.support (fun i : ℤ => f (v*((i:ℝ)+t))) ⊆ (T:Set ℤ) := by
    intro i hi
    have a := abs_le.mp (hf _ (show f (v*((i:ℝ)+t)) ≠ 0 from hi))
    have l : 0 ≤ i := by
      by_contra! h
      have z : (i:ℝ) ≤ -1 := by exact_mod_cast (show i≤ -1 by omega)
      have := mul_nonpos_of_nonneg_of_nonpos vp.le (show (i:ℝ)+t≤0 by linarith [ht.2])
      linarith only [this,a.1,low]
    have r : i < K := by
      by_contra! h
      have z : (K:ℝ) ≤ i := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left (show (K:ℝ)≤ i+t by linarith [ht.1]) vp.le
      linarith only [this,a.2,up]
    exact mem_image.mpr ⟨i.toNat, mem_range.mpr (by omega),Int.toNat_of_nonneg l⟩
  rw [sample, finsum_eq_sum_of_support_subset _ sub]
  unfold T
  rw [sum_image (by intro i _ j _ e; exact Int.ofNat_injective e)]
  simp only [Int.cast_natCast]

noncomputable def mass (X D : ℝ) (f : ℝ → ℝ) :=
  ∫ z in (X-2*D)..(X+2*D), f z

lemma mass_expand {X D endpt : ℝ} {f : ℝ → ℝ} (low : 2*D < X)
    (up : X+2*D < endpt) (hf : Supported f X D) (cf : Continuous f) :
    (∫ z in (0:ℝ)..endpt, f z) = mass X D f := by
  have one : (∫ z in (0:ℝ)..X-2*D, f z) = 0 := by
    conv_rhs => rw [← integral_zero (a:=(0:ℝ)) (b:=X-2*D) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ z : ℝ ∂volume, z ≠ X-2*D by simp [ae_iff]] with z hz h
    rw [Set.uIoc_of_le (by linarith)] at h
    by_contra ne
    have q := (abs_le.mp (hf z ne)).1
    exact hz (by linarith [h.2])
  have two : (∫ z in (X+2*D)..endpt, f z) = 0 := by
    rw [← integral_zero (a:=X+2*D) (b:=endpt) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with z h
    rw [Set.uIoc_of_le up.le] at h
    by_contra ne
    linarith [(abs_le.mp (hf z ne)).2,h.1]
  rw [← integral_add_adjacent_intervals (cf.intervalIntegrable _ _)
        (cf.intervalIntegrable (X+2*D) endpt),two,add_zero,
      ← integral_add_adjacent_intervals (cf.intervalIntegrable 0 (X-2*D))
        (cf.intervalIntegrable _ _),one,zero_add]
  rfl

/-- The mean over the orbit's phase is the row mass divided by its spacing. -/
theorem sample_mean {v X D : ℝ} {f : ℝ → ℝ}
    (vp : 0 < v) (low : 2*D < X) (hf : Supported f X D) (cf : Continuous f) :
    (∫ t in (0:ℝ)..1, sample f v t) = v⁻¹ * mass X D f := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((X+2*D)/v)
  rw [div_lt_iff₀ vp,mul_comm (K:ℝ)] at hK
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ n ∈ range K, f (v*((n:ℝ)+t)) := by
      apply integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      exact fun _ ht => sample_unit vp low hK hf ht
    _ = ∑ n ∈ range K, ∫ t in (0:ℝ)..1, f (v*((n:ℝ)+t)) := by
      apply intervalIntegral.integral_finsetSum
      intro i _
      exact (cf.comp (continuous_const.mul (continuous_const.add continuous_id))).intervalIntegrable _ _
    _ = ∑ n ∈ range K, ∫ t in (n:ℝ)..((n+1:ℕ):ℝ), f (v*t) := by
      apply sum_congr rfl
      intro n _
      rw [integral_comp_add_left (fun t => f (v*t)) (n:ℝ),add_zero]
      push_cast
      rfl
    _ = ∫ t in (0:ℝ)..(K:ℝ), f (v*t) := by
      have c : Continuous (fun t : ℝ => f (v*t)) := cf.comp (continuous_const.mul continuous_id)
      simpa only [Nat.cast_zero] using sum_integral_adjacent_intervals
        (a:=fun n : ℕ => (n:ℝ)) (n:=K) (μ:=volume) (fun _ _ => c.intervalIntegrable _ _)
    _ = _ := by
      rw [integral_comp_mul_left f vp.ne',mul_zero,mass_expand low hK hf cf,smul_eq_mul]

end Local470.Block
#print axioms Local470.Block.sample_mean

/-! ## Uniform estimates for moving rows -/

namespace Local470.Block
open Finset Rotation

/-- A row has support of radius 2D and Lipschitz constants L in its argument
and L D/M in the row index. Only the half-line m ≥ M is used. -/
structure Rows (X D M S L : ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  mp : 0 < M
  wide : M ≤ D
  away : 2*D < X
  scale : M^2 ≤ 4*X
  sp : 0 ≤ S
  lp : 0 ≤ L
  supp : ∀ m, M ≤ m → Supported (H m) X D
  bound : ∀ m, M ≤ m → ∀ z, |H m z| ≤ S
  vary : ∀ m v, M ≤ m → M ≤ v → ∀ z w,
    |H m z - H v w| ≤ L*(|z-w| + D/M*|m-v|)

noncomputable def target (X D : ℝ) (H : ℝ → ℝ → ℝ) (m : ℝ) :=
  m⁻¹ * mass X D (H m)

lemma near_dist {c B : ℝ} (b : 1≤B) {i : ℤ} (hi : i ∈ near c B) :
    |(i:ℝ)-c| ≤ 3*B := by
  obtain ⟨l,r⟩ := mem_Icc.mp hi
  rw [abs_le]
  constructor <;> linarith only [b,Int.cast_le (R:=ℝ) |>.mpr l,
    Int.cast_le (R:=ℝ) |>.mpr r,Int.lt_floor_add_one (c-2*B),Int.floor_le (c+2*B)]

lemma reciprocal_gap {M m v U : ℝ} (p : 0<M) (a : M≤m) (b : M≤v)
    (u : |m-v|≤U) : |m⁻¹-v⁻¹| ≤ U/M^2 := by
  have pm := p.trans_le a
  have pv := p.trans_le b
  rw [show m⁻¹-v⁻¹ = (v-m)/(m*v) by field_simp,abs_div,abs_of_pos (mul_pos pm pv),
    abs_sub_comm]
  exact div_le_div₀ ((abs_nonneg _).trans u) u (by positivity)
    (by rw [sq]; exact mul_le_mul a b p.le pm.le)

namespace Rows
variable {X D M S L : ℝ} {H : ℝ → ℝ → ℝ} (g : Rows X D M S L H)
include g

lemma dp : 0<D := g.mp.trans_le g.wide
lemma xp : 0<X := lt_trans (mul_pos (by norm_num) g.dp) g.away
lemma aspect : 1≤D/M := (one_le_div g.mp).mpr g.wide

lemma regular {m : ℝ} (a : M≤m) (z w : ℝ) :
    |H m z-H m w| ≤ L*|z-w| := by
  simpa only [sub_self,abs_zero,mul_zero,add_zero] using g.vary m m a a z w

lemma cont {m : ℝ} (a : M≤m) : Continuous (H m) := by
  refine (show LipschitzWith ⟨L,g.lp⟩ (H m) from ?_).continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z w
  rw [Real.dist_eq,Real.dist_eq]
  exact g.regular a z w

lemma target_eq {m : ℝ} (a : M≤m) :
    (∫ t in (0:ℝ)..1, sample (H m) m t) = target X D H m :=
  sample_mean (g.mp.trans_le a) g.away (g.supp _ a) (g.cont a)

lemma bounded {m : ℝ} (a : M≤m) (t : ℝ) :
    |sample (H m) m t| ≤ 6*(D/M)*S :=
  sample_bound g.mp g.dp.le g.aspect a (g.supp _ a) g.sp (g.bound _ a) t

lemma boundary {m : ℝ} (a : M≤m) :
    |sample (H m) m 0 - target X D H m| ≤ 12*(D/M)*S := by
  rw [← g.target_eq a]
  exact (abs_sub_bound (g.bounded a 0) (abs_unit_integral _ (g.bounded a))).trans_eq (by ring)

lemma mass_bound {m : ℝ} (a : M≤m) :
    |mass X D (H m)| ≤ S*(4*D) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=H m) (a:=X-2*D) (b:=X+2*D) (C:=S)
    (fun z _ => by rw [Real.norm_eq_abs]; exact g.bound _ a z)
  rwa [Real.norm_eq_abs, show X+2*D-(X-2*D)=4*D by ring,
    abs_of_pos (mul_pos (by norm_num) g.dp)] at h

lemma target_gap {m v U : ℝ} (a : M≤m) (b : M≤v) (small : |m-v|≤U) :
    |target X D H m-target X D H v| ≤
      M⁻¹*(L*(D/M*U)*(4*D)) + U/M^2*(S*(4*D)) := by
  have mp := g.mp.trans_le a
  have r := g.dp
  have gap : |mass X D (H m) - mass X D (H v)| ≤ L*(D/M*U)*(4*D) := by
    have z := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t => H m t-H v t) (a:=X-2*D) (b:=X+2*D) (C:=L*(D/M*U)) (by
        intro t _
        rw [Real.norm_eq_abs]
        apply (g.vary m v a b t t).trans
        rw [sub_self,abs_zero,zero_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small
          (div_nonneg r.le g.mp.le)) g.lp)
    rw [intervalIntegral.integral_sub ((g.cont a).intervalIntegrable _ _)
        ((g.cont b).intervalIntegrable _ _),Real.norm_eq_abs,
        show X+2*D-(X-2*D)=4*D by ring,abs_of_pos (by positivity : 0<4*D)] at z
    exact z
  apply (abs_sub_le _ (m⁻¹*mass X D (H v)) _).trans
  unfold target
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr mp)]
  have l := g.lp
  have p := g.mp
  have u := (abs_nonneg _).trans small
  have iq : m⁻¹ ≤ M⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le p a
  exact add_le_add (mul_le_mul iq
    gap (abs_nonneg _) (by positivity)) (mul_le_mul (reciprocal_gap p a b small)
      (g.mass_bound b) (abs_nonneg _) (by positivity))

end Rows
end Local470.Block

/-! ## Linearization in a single row -/

namespace Local470.Block
open Finset Rotation

noncomputable def rowError (X D : ℝ) (H : ℝ → ℝ → ℝ) (m : ℝ) :=
  sample (H m) m 0 - target X D H m

noncomputable def freezeCost (X D M S L U : ℝ) :=
  12*(D/M)*(L*(U*(4*(D/M)+U*X/M^2))) +
  (M⁻¹*(L*(D/M*U)*(4*D)) + U/M^2*(S*(4*D)))

namespace Rows
variable {X D M S L : ℝ} {H : ℝ → ℝ → ℝ} (g : Rows X D M S L H)
include g

lemma freeze_sample {v j U : ℝ} (b : M≤v) (jp : 0≤j) (ju : j≤U) :
    |sample (H (v+j)) (v+j) 0 - sample (H v) v (j*(X/v^2))| ≤
      12*(D/M)*(L*(U*(4*(D/M)+U*X/M^2))) := by
  have p := g.mp
  have x := g.xp
  have d := g.dp
  have l := g.lp
  have vp := p.trans_le b
  have up := jp.trans ju
  have a : M≤v+j := b.trans (le_add_of_nonneg_right jp)
  have gap := reciprocal_gap p a b (U:=U) (by simpa [abs_of_nonneg jp] using ju)
  have left : |X/(v+j)-0-X/v| ≤ U*X/M^2 := by
    rw [sub_zero,div_eq_mul_inv,div_eq_mul_inv,← mul_sub,abs_mul,abs_of_pos x]
    exact (mul_le_mul_of_nonneg_left gap x.le).trans_eq (by ring)
  have right : |X/v-j*(X/v^2)-X/v| ≤ U*X/M^2 := by
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity),
      ← mul_div_assoc]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ju x.le)
      (by positivity) (by gcongr)
  let T := near (X/(v+j)-0) (D/M) ∪ near (X/v-j*(X/v^2)) (D/M)
  rw [sample_eq p d.le a (g.supp _ a) 0 T subset_union_left,
    sample_eq p d.le b (g.supp _ b) _ T subset_union_right,← sum_sub_distrib]
  refine (abs_sum_bound T _ (C:=L*(U*(4*(D/M)+U*X/M^2))) ?_).trans
    (mul_le_mul_of_nonneg_right (near_both _ _ g.aspect) (by positivity))
  intro i hi
  have dist : |(i:ℝ)-X/v| ≤ 3*(D/M)+U*X/M^2 := by
    rcases mem_union.mp hi with h|h
    · exact (abs_sub_le _ _ _).trans (add_le_add (near_dist g.aspect h) left)
    · exact (abs_sub_le _ _ _).trans (add_le_add (near_dist g.aspect h) right)
  apply (g.vary _ _ a b _ _).trans
  apply mul_le_mul_of_nonneg_left _ l
  rw [show (v+j)*((i:ℝ)+0)-v*((i:ℝ)+j*(X/v^2)) = j*((i:ℝ)-X/v) by
        field_simp; ring, abs_mul,add_sub_cancel_left,abs_of_nonneg jp]
  exact (add_le_add (mul_le_mul ju dist (abs_nonneg _) up)
    (mul_le_mul_of_nonneg_left ju (by positivity : 0≤D/M))).trans_eq (by ring)

lemma freeze {v j U : ℝ} (b : M≤v) (jp : 0≤j) (ju : j≤U) :
    |rowError X D H (v+j) - (sample (H v) v (j*(X/v^2)) - target X D H v)| ≤
      freezeCost X D M S L U := by
  have a := b.trans (le_add_of_nonneg_right jp)
  have gap : |v+j-v|≤U := by simpa [abs_of_nonneg jp] using ju
  rw [rowError,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (g.freeze_sample b jp ju) (g.target_gap a b gap))

end Rows
end Local470.Block

/-! ## Summing full blocks and the remainder -/

namespace Local470.Block
open Finset Rotation

lemma by_blocks (n u : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (n*u), f j = ∑ i ∈ range n, ∑ j ∈ range u, f (i*u+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

noncomputable def quadratureCost (X D M S L : ℝ) (U Q R : ℕ) :=
  M * freezeCost X D M S L U +
  M * (24*D*L*(2/Q) + 2*(6*(D/M)*S)*discrepancy M X U Q R) +
  U*(12*(D/M)*S)

namespace Rows
variable {X D M S L : ℝ} {H : ℝ → ℝ → ℝ} (g : Rows X D M S L H)
include g

lemma full_block {v : ℝ} (b : M≤v) (U : ℕ) :
    |∑ j ∈ range U, rowError X D H (v+j)| ≤
      U * freezeCost X D M S L U +
      |orbit (sample (H v) v) U (X/v^2) 0 -
        (U:ℝ)*(∫ t in (0:ℝ)..1, sample (H v) v t)| := by
  let f (j : ℕ) := sample (H v) v (j*(X/v^2)) - target X D H v
  have eq : ∑ j ∈ range U, f j = orbit (sample (H v) v) U (X/v^2) 0 -
      (U:ℝ)*(∫ t in (0:ℝ)..1, sample (H v) v t) := by
    unfold f
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,g.target_eq b]
    simp only [orbit,add_zero]
  rw [← eq]
  have h := abs_sum_bound (range U) (fun j => rowError X D H (v+j) - f j)
    (C:=freezeCost X D M S L U) (fun j hj => g.freeze b (Nat.cast_nonneg _)
      (by exact_mod_cast (mem_range.mp hj).le))
  rw [card_range,sum_sub_distrib] at h
  have tr := abs_sub_le (∑ j ∈ range U, rowError X D H (v+j)) (∑ j ∈ range U, f j) 0
  rw [sub_zero,sub_zero] at tr
  exact tr.trans (add_le_add h le_rfl)

lemma full_blocks {v : ℝ} {U Q R : ℕ} (T : Finset ℕ)
    (up : 0<U) (hq : 0<Q) (hr : 0<R)
    (size : (T.card:ℝ)*U ≤ M)
    (band : ∀ i ∈ T, M ≤ v+(i:ℝ)*U ∧ v+(i:ℝ)*U ≤ 2*M) :
    |∑ i ∈ T, ∑ j ∈ range U, rowError X D H (v+i*U+j)| ≤
      M * freezeCost X D M S L U +
      M * (24*D*L*(2/Q) + 2*(6*(D/M)*S)*discrepancy M X U Q R) := by
  have p := g.mp
  have x := g.xp
  have d := g.dp
  have l := g.lp
  have s := g.sp
  let G (i : ℕ) := sample (H (v+i*U)) (v+i*U)
  have avg := average T G p x g.scale up hq hr (B:=6*(D/M)*S) (C:=24*D*L)
    (by positivity) (by positivity) size band (fun _ _ => sample_periodic _ _)
    (fun i hi => g.bounded (band i hi).1)
    (fun i hi => sample_lip p d.le g.aspect (band i hi).1 (band i hi).2
      (g.supp _ (band i hi).1) l (g.regular (band i hi).1))
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i hi => g.full_block (band i hi).1 U)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right size (by unfold freezeCost; positivity)) avg

/-- An interval may be empty, shorter than a block, or include both endpoints.
Reserve up to U rows for the final piece so that all full blocks fit in length M. -/
theorem quadrature {v : ℝ} {N U Q R : ℕ}
    (b : M≤v) (start : v≤2*M) (endpt : v+N≤2*M+1) (up : 0<U) (hq : 0<Q) (hr : 0<R) :
    |∑ j ∈ range N, rowError X D H (v+j)| ≤ quadratureCost X D M S L U Q R := by
  let n := (N-1)/U
  have bound : n*U ≤ N-1 := Nat.div_mul_le_self _ _
  have fit : n*U ≤ N := by omega
  have rest : N-n*U ≤ U := by
    have e : N-1 = n*U+(N-1)%U := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have z := Nat.mod_lt (N-1) up
    omega
  have ub : v+(n:ℝ)*U ≤ 2*M := by
    by_cases hn : N=0
    · have h : n*U=0 := by omega
      rw [← Nat.cast_mul,h,Nat.cast_zero,add_zero]
      exact start
    have h : n*U+1 ≤ N := by omega
    have hr' : (n:ℝ)*U+1 ≤ N := by exact_mod_cast h
    linarith
  have sz : ((range n).card:ℝ)*U ≤ M := by rw [card_range]; linarith
  have band (i : ℕ) (hi : i∈range n) : M ≤ v+(i:ℝ)*U ∧ v+(i:ℝ)*U ≤ 2*M := by
    refine ⟨b.trans (le_add_of_nonneg_right (by positivity)), le_trans ?_ ub⟩
    have h := (mem_range.mp hi).le
    gcongr
  have blocks := g.full_blocks _ up hq hr sz band
  let f (j : ℕ) := rowError X D H (v+j)
  change |∑ j ∈ range N, f j| ≤ _
  rw [← Nat.add_sub_of_le fit, sum_range_add,by_blocks]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · simpa only [f,Nat.cast_add,Nat.cast_mul,← add_assoc] using blocks
  have tail := abs_sum_bound (range (N-n*U)) (fun j => f (n*U+j))
    (C:=12*(D/M)*S) (fun _ _ => g.boundary (b.trans (le_add_of_nonneg_right (by positivity))))
  have p := g.mp
  have d := g.dp
  have s := g.sp
  rw [card_range] at tail
  exact tail.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast rest) (by positivity))

end Rows
end Local470.Block
#print axioms Local470.Block.Rows.quadrature

/-! ## Four translates of a common window -/

namespace Local470.Block
open Finset Rotation

def Window (W : ℝ → ℝ) (X D S L : ℝ) : Prop :=
  Supported W X D ∧ (∀ z, |W z| ≤ S) ∧ (∀ z w, |W z-W w| ≤ L*|z-w|)

noncomputable def corner (W : ℝ → ℝ) (a b c d : ℝ) :=
  W a * W b * (W c * W d)

noncomputable def moving (W : ℝ → ℝ) (X d e m z : ℝ) :=
  corner W z (z+d*X/m) (z+e*m) (z+d*X/m+e*m)

lemma prod_diff {a b c d S L : ℝ} (s : 0≤S) (x : |b|≤S) (y : |c|≤S)
    (dx : |a-c|≤L) (dy : |b-d|≤L) : |a*b-c*d| ≤ 2*S*L := by
  have p := (abs_nonneg _).trans dx
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul dx x (abs_nonneg _) p)
    (mul_le_mul y dy (abs_nonneg _) s)).trans_eq (by ring)

namespace Window
variable {W : ℝ → ℝ} {X D S L : ℝ} (w : Window W X D S L)
include w

lemma sp : 0≤S := (abs_nonneg _).trans (w.2.1 0)

lemma lp : 0≤L := by
  simpa using (abs_nonneg _).trans (w.2.2 1 0)

lemma pair (a b : ℝ) : |W a*W b| ≤ S^2 := by
  rw [abs_mul,sq]
  exact mul_le_mul (w.2.1 _) (w.2.1 _) (abs_nonneg _) w.sp

lemma four (a b c d : ℝ) : |corner W a b c d| ≤ S^4 := by
  rw [corner,abs_mul]
  exact (mul_le_mul (w.pair a b) (w.pair c d) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

lemma diff {a b c d a' b' c' d' δ : ℝ}
    (da : |a-a'|≤δ) (db : |b-b'|≤δ) (dc : |c-c'|≤δ) (dd : |d-d'|≤δ) :
    |corner W a b c d - corner W a' b' c' d'| ≤ 4*S^3*L*δ := by
  have gap {z v : ℝ} (h : |z-v|≤δ) := (w.2.2 z v).trans (mul_le_mul_of_nonneg_left h w.lp)
  exact (prod_diff (sq_nonneg _) (w.pair c d) (w.pair a' b')
    (prod_diff w.sp (w.2.1 _) (w.2.1 _) (gap da) (gap db))
    (prod_diff w.sp (w.2.1 _) (w.2.1 _) (gap dc) (gap dd))).trans_eq (by ring)

lemma rows {M d e : ℝ} (p : 0<M) (width : M≤D) (away : 2*D<X) (scale : M^2≤4*X)
    (hd : |d| * X≤D*M) (he : |e|≤4*(D/M)) :
    Rows X D M (S^4) (20*S^3*L) (moving W X d e) := by
  have sp := w.sp
  have lp := w.lp
  have dp := p.trans_le width
  have xp : 0<X := by linarith
  refine ⟨p,width,away,scale,by positivity,by positivity,?_,?_,?_⟩
  · intro m _ z hz
    exact w.1 z (fun h => hz (by simp [moving,corner,h]))
  · exact fun _ _ _ => w.four _ _ _ _
  intro m v a b z y
  have s : |d*X/m-d*X/v| ≤ D/M*|m-v| := by
    rw [div_eq_mul_inv,div_eq_mul_inv,← mul_sub,abs_mul,abs_mul,abs_of_pos xp]
    apply (mul_le_mul hd (reciprocal_gap p a b (le_refl _)) (abs_nonneg _)
      (by positivity)).trans_eq
    field_simp
  have t : |e*m-e*v| ≤ 4*(D/M)*|m-v| := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
  let δ := 5*(|z-y|+D/M*|m-v|)
  have z0 := abs_nonneg (z-y)
  have nn : 0≤D/M*|m-v| := by positivity
  have d1 : |z+d*X/m-(y+d*X/v)| ≤ |z-y|+D/M*|m-v| := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add le_rfl s)
  have d2 : |z+e*m-(y+e*v)| ≤ δ := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by unfold δ; linarith only [t,nn,z0])
  have d3 : |z+d*X/m+e*m-(y+d*X/v+e*v)| ≤ δ := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by unfold δ; linarith only [t,d1,z0])
  apply (w.diff (δ:=δ) (by unfold δ; linarith only [nn,z0] : |z-y|≤δ)
    (d1.trans (by unfold δ; linarith only [nn,z0])) d2 d3).trans_eq
  unfold δ
  ring

/-- Finite form of (5). The shifts dX/m and em vary on both sides. -/
theorem moving_quadrature {M d e v : ℝ} {N U Q R : ℕ}
    (p : 0<M) (width : M≤D) (away : 2*D<X) (scale : M^2≤4*X)
    (hd : |d| * X≤D*M) (he : |e|≤4*(D/M))
    (b : M≤v) (start : v≤2*M) (endpt : v+N≤2*M+1)
    (up : 0<U) (hq : 0<Q) (hr : 0<R) :
    |(∑ j ∈ range N, ∑ᶠ i : ℤ, moving W X d e (v+j) ((v+j)*i)) -
      ∑ j ∈ range N, target X D (moving W X d e) (v+j)| ≤
        quadratureCost X D M (S^4) (20*S^3*L) U Q R := by
  simpa only [rowError,sample,add_zero,sum_sub_distrib] using
    (w.rows p width away scale hd he).quadrature b start endpt up hq hr

end Window
end Local470.Block
#print axioms Local470.Block.Window.moving_quadrature

/-! ## Replacing the original products -/

namespace Local470.Block
open Finset Rotation

noncomputable def rectangle (W : ℝ → ℝ) (d e m n : ℝ) :=
  corner W (m*n) ((m+d)*n) (m*(n+e)) ((m+d)*(n+e))

noncomputable def rawCost (D M S L d : ℝ) :=
  6*(D/M)*(4*S^3*L*(6*(D/M)*|d|))

namespace Window
variable {W : ℝ → ℝ} {X D S L : ℝ} (w : Window W X D S L)
include w

lemma replace_corner {M d e m : ℝ} (p : 0<M) (width : M≤D) (he : |e|≤4*(D/M))
    (a : M≤m) (n : ℝ) :
    |rectangle W d e m n - moving W X d e m (m*n)| ≤ 4*S^3*L*(6*(D/M)*|d|) := by
  have sp := w.sp
  have lp := w.lp
  have dp := p.trans_le width
  have mp := p.trans_le a
  by_cases hn : W (m*n) = 0
  · simp only [rectangle,moving,corner,hn,zero_mul,sub_self,abs_zero]
    positivity
  have gap : |n-X/m|≤2*(D/M) := by
    rw [show n-X/m = (m*n-X)/m by field_simp,abs_div,abs_of_pos mp,← mul_div_assoc]
    exact div_le_div₀ (by positivity) (w.1 _ hn) p a
  have δ : 0 ≤ 6*(D/M)*|d| := by positivity
  apply w.diff
  · simpa only [sub_self,abs_zero] using δ
  · rw [show (m+d)*n-(m*n+d*X/m)=(n-X/m)*d by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (gap.trans (by gcongr; norm_num)) (abs_nonneg _)
  · rw [mul_add,mul_comm m e,sub_self,abs_zero]
    exact δ
  rw [show (m+d)*(n+e)-(m*n+d*X/m+e*m)=(n-X/m+e)*d by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    ((add_le_add gap he).trans_eq (by ring))) (abs_nonneg _)

lemma replace_row {M d e m : ℝ} (p : 0<M) (width : M≤D) (he : |e|≤4*(D/M))
    (a : M≤m) :
    |(∑ᶠ i : ℤ, rectangle W d e m i) - ∑ᶠ i : ℤ, moving W X d e m (m*i)| ≤
      rawCost D M S L d := by
  have sp := w.sp
  have lp := w.lp
  have dp := p.trans_le width
  have aspect := (one_le_div p).mpr width
  let T := near (X/m-0) (D/M)
  have reduce (F : ℝ → ℝ) (zero : ∀ i, W (m*i)=0 → F i=0) :
      ∑ᶠ i : ℤ, F i = ∑ i ∈ T, F i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    have ne : W (m*((i:ℝ)+0))≠0 := by
      rw [add_zero]
      exact fun h => hi (zero i h)
    have h := abs_le.mp (support_close p dp.le a w.1 ne)
    apply mem_Icc.mpr
    refine ⟨?_,Int.le_floor.mpr (by linarith only [h.2])⟩
    apply Int.cast_le (R:=ℝ) |>.mp
    linarith only [Int.floor_le (X/m-0-2*(D/M)),h.1]
  rw [reduce (rectangle W d e m) (by intro i h; simp [rectangle,corner,h]),
    reduce (fun i => moving W X d e m (m*i)) (by intro i h; simp [moving,corner,h]),
    ← sum_sub_distrib]
  exact (abs_sum_bound T _ (fun i _ => w.replace_corner (d:=d) p width he a i)).trans
    (mul_le_mul_of_nonneg_right (near_card _ aspect) (by positivity))

/-- The error for the original multiplicative rectangles, before summing in d and e. -/
theorem rectangles {M d e v : ℝ} {N U Q R : ℕ}
    (p : 0<M) (width : M≤D) (away : 2*D<X) (scale : M^2≤4*X)
    (hd : |d| * X≤D*M) (he : |e|≤4*(D/M))
    (b : M≤v) (start : v≤2*M) (endpt : v+N≤2*M+1)
    (up : 0<U) (hq : 0<Q) (hr : 0<R) :
    |(∑ j ∈ range N, ∑ᶠ i : ℤ, rectangle W d e (v+j) i) -
      ∑ j ∈ range N, target X D (moving W X d e) (v+j)| ≤
        (M+1)*rawCost D M S L d + quadratureCost X D M (S^4) (20*S^3*L) U Q R := by
  apply (abs_sub_le _ (∑ j ∈ range N, ∑ᶠ i : ℤ, moving W X d e (v+j) ((v+j)*i)) _).trans
  refine add_le_add ?_ (w.moving_quadrature p width away scale hd he b start endpt up hq hr)
  rw [← sum_sub_distrib]
  have sp := w.sp
  have lp := w.lp
  have dp := p.trans_le width
  have h := abs_sum_bound (range N) _ (C:=rawCost D M S L d)
    (fun j _ => w.replace_row (d:=d) p width he (m:=v+j)
      (b.trans (le_add_of_nonneg_right (by positivity))))
  rw [card_range] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith : (N:ℝ) ≤ M+1)
    (by unfold rawCost; positivity))

end Window
end Local470.Block
#print axioms Local470.Block.Window.rectangles

/-! ## Choice of parameters and the quantitative saving -/

namespace Local470.Block
open Rotation

/-- All lengths in this expression are rescaled by M/h. The extra h/M
in the denominator comes from the R+1 in Dirichlet approximation. -/
noncomputable def relativeCost (τ η d u q r c : ℝ) :=
  288*d*τ + 1040*u*τ + 240*u^2*τ + 16*u*η + 960/q +
    12*(r/u + 144*q/(r+c) + 9*q^2*u*τ)

set_option maxHeartbeats 800000 in
lemma normalize_cost {D M S h d : ℝ} (p : 0<M) (hp : 0<h) (sm : 1≤M)
    {U Q R : ℕ} (up : 0<U) (hq : 0<Q) :
    (M+1)*rawCost D M S (S/h) d +
      quadratureCost (D*h) D M (S^4) (20*S^3*(S/h)) U Q R ≤
    D*S^4*relativeCost (D/h^2) (1/h) (|d| * h/M) (U*h/M) (Q*h/M) (R*h/M) (h/M) := by
  have eq : 2*M*rawCost D M S (S/h) d +
      quadratureCost (D*h) D M (S^4) (20*S^3*(S/h)) U Q R =
    D*S^4*relativeCost (D/h^2) (1/h) (|d| * h/M) (U*h/M) (Q*h/M) (R*h/M) (h/M) := by
    unfold rawCost quadratureCost freezeCost discrepancy relativeCost
    rw [show (R:ℝ)*h/M+h/M = (R+1)*h/M by ring]
    field_simp
    ring
  rw [← eq]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right (by linarith)
  unfold rawCost
  rw [show 6*(D/M)*(4*S^3*(S/h)*(6*(D/M)*|d|)) =
      144*(D/M)^2*S^4*|d|/h by ring]
  positivity

lemma scaled_round {h M Z : ℝ} (hp : 0<h) (hb : h≤M) (hz : 1≤Z) (k : ℕ) :
    let n := ⌈M/h*Z^k⌉₊
    0<n ∧ Z^k ≤ n*h/M ∧ n*h/M ≤ 2*Z^k := by
  have p := hp.trans_le hb
  have z : 0<Z := by linarith
  have ya : 1≤M/h*Z^k := one_le_mul_of_one_le_of_one_le ((one_le_div hp).mpr hb)
    (one_le_pow₀ hz)
  let n := ⌈M/h*Z^k⌉₊
  have low : M/h*Z^k ≤ (n:ℝ) := Nat.le_ceil _
  have high : (n:ℝ) ≤ 2*(M/h*Z^k) := by
    unfold n
    linarith only [Nat.ceil_lt_add_one (by positivity : 0≤M/h*Z^k),ya]
  have np : 0<(n:ℝ) := lt_of_lt_of_le (by positivity) low
  refine ⟨by exact_mod_cast np,?_,?_⟩
  · exact le_trans (le_of_eq (show Z^k = M/h*Z^k*h/M by field_simp))
      (by gcongr)
  · apply le_trans (b:=2*(M/h*Z^k)*h/M)
    · gcongr
    field_simp
    exact le_rfl

lemma relative_bound {τ η d u q r c Z : ℝ} (hz : 1≤Z)
    (ep : 0≤η) (et : η≤τ) (tiny : Z^6*τ ≤ 1/Z) (hd : d≤1) (cp : 0≤c)
    (uq : Z≤q) (vq : q≤2*Z) (ur : Z^2≤r) (vr : r≤2*Z^2)
    (uu : Z^3≤u) (vu : u≤2*Z^3) :
    relativeCost τ η d u q r c ≤ 8664/Z := by
  have z : 0<Z := by linarith
  have tp := ep.trans et
  have qp := z.trans_le uq
  have rp : 0<r := lt_of_lt_of_le (by positivity) ur
  have up : 0<u := lt_of_lt_of_le (by positivity) uu
  have small (k : ℕ) (hk : k≤6) : Z^k*τ ≤ 1/Z :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hk) tp) tiny
  have a : d*τ ≤ 1/Z := (mul_le_mul_of_nonneg_right hd tp).trans (by simpa using small 0 (by decide))
  have b : u*τ ≤ 2/Z := by
    apply (mul_le_mul_of_nonneg_right vu tp).trans
    have c3 := small 3 (by decide)
    simp only [div_eq_mul_inv] at c3 ⊢
    linarith only [c3]
  have b' : u*η ≤ 2/Z := (mul_le_mul_of_nonneg_left et up.le).trans b
  have f : u^2*τ ≤ 4/Z := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ up.le vu 2) tp).trans
    simp only [div_eq_mul_inv] at tiny ⊢
    linarith only [tiny]
  have g : 960/q ≤ 960/Z := by gcongr
  have j : r/u ≤ 2/Z := by
    apply (div_le_div₀ (by positivity) vr (by positivity) uu).trans_eq
    field_simp
  have k : 144*q/(r+c) ≤ 288/Z := by
    apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left vq
      (by norm_num : (0:ℝ)≤144)) (by positivity) (ur.trans (le_add_of_nonneg_right cp))).trans_eq
    field_simp
    ring
  have t : q^2*u*τ ≤ 8/Z := by
    apply le_trans (b:=(2*Z)^2*(2*Z^3)*τ)
    · gcongr
    have c5 := small 5 (by decide)
    simp only [div_eq_mul_inv] at c5 ⊢
    linarith only [c5]
  unfold relativeCost
  simp only [div_eq_mul_inv] at a b b' f g j k t ⊢
  linarith only [a,b,b',f,g,j,k,t]

/-- A quantitative saving for (5) with the original products on the left.
Z can be chosen freely subject to D Z^7 ≤ h². Block length and both
Dirichlet cutoffs are chosen inside the proof. -/
theorem Window.rectangle_saving {W : ℝ → ℝ} {D M S h d e v Z : ℝ} {N : ℕ}
    (w : Window W (D*h) D S (S/h)) (hp : 2<h) (hb : h≤M) (width : M≤D)
    (scale : M^2≤4*(D*h)) (hz : 1≤Z) (tiny : D*Z^7 ≤ h^2)
    (hd : |d| ≤ M/h) (he : |e| ≤ 4*(D/M))
    (b : M≤v) (start : v≤2*M) (endpt : v+N≤2*M+1) :
    |(∑ j ∈ Finset.range N, ∑ᶠ i : ℤ, rectangle W d e (v+j) i) -
      ∑ j ∈ Finset.range N, target (D*h) D (moving W (D*h) d e) (v+j)| ≤
        D*S^4*(8664/Z) := by
  have h0 : 0<h := by linarith
  have p := h0.trans_le hb
  have dp := p.trans_le width
  have z : 0<Z := by linarith
  obtain ⟨q,ql,qr⟩ := scaled_round h0 hb hz 1
  obtain ⟨r,rl,rr⟩ := scaled_round h0 hb hz 2
  obtain ⟨u,ul,ur⟩ := scaled_round h0 hb hz 3
  simp only [pow_one] at q ql qr
  have sh : |d| * h ≤ M := (le_div_iff₀ h0).mp hd
  have sx : |d| * (D*h) ≤ D*M := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left sh dp.le
  have away : 2*D<D*h := by rw [mul_comm]; gcongr
  apply (w.rectangles p width away scale sx he b start endpt u q r).trans
  apply (normalize_cost p h0 (by linarith : 1≤M) u q).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have et : 1/h ≤ D/h^2 := by field_simp; exact hb.trans width
  have small : Z^6*(D/h^2) ≤ 1/Z := by field_simp; linarith only [tiny]
  exact relative_bound hz (by positivity) et small ((div_le_one p).mpr sh) (by positivity)
    ql qr rl rr ul ur

end Local470.Block
#print axioms Local470.Block.Window.rectangle_saving
