/-
Erdős 470(ii). Shift concentration and the rectangle estimate.
Lean and Mathlib v4.33.1. SPDX-License-Identifier: Apache-2.0

Smooth.rectangle_bound reduces (4) to a sum-of-squares bound for signed
four-point correlations of the interpolated prime weights (Smooth.Uniform).
The parameter P in the theorem is the cutoff for the divisor count.
The Gowers uniformity input and the final bound for the weighted prime
sum remain to be proved.
-/
import Erdos470Smooth

/-! ## Multiplicity of overlapping squares -/

namespace Local470.Triple
open Finset

/-- Average over a square beginning at the two rounded shifts. Overlaps are
allowed. This avoids choosing a common grid or a random grid origin. -/
def cells (X ρ : ℕ) (v : Triple) : Finset (ℕ × ℕ) :=
  Ico (v.d*X/v.m) (v.d*X/v.m+ρ) ×ˢ Ico (v.e*v.m) (v.e*v.m+ρ)

lemma cells_card (X ρ : ℕ) (v : Triple) : (cells X ρ v).card = ρ^2 := by
  simp [cells,card_product,Nat.card_Ico,sq]

def regionPairs (X ρ : ℕ) (T : Finset Triple) := T.biUnion (cells X ρ)
def fiber (X ρ : ℕ) (T : Finset Triple) (i : ℕ × ℕ) :=
  T.filter fun v => i ∈ cells X ρ v

structure Retained (X D E R : ℕ) (v : Triple) : Prop where
  mp : 0<v.m
  dp : 0<v.d
  ep : E≤v.e
  cap : (v.d*v.e).divisors.card ≤ R
  first : v.d*X ≤ D*v.m
  second : v.e*v.m ≤ 8*D

lemma tile_of_cell {X ρ : ℕ} {v : Triple} {i : ℕ × ℕ}
    (p : 0<v.m) (hi : i ∈ cells X ρ v) :
    v.InTile X (i.1+1-ρ) (i.2+1-ρ) ρ := by
  rw [cells,mem_product,mem_Ico,mem_Ico] at hi
  have z := Nat.zero_le (v.d*X/v.m)
  unfold InTile
  refine ⟨(Nat.le_div_iff_mul_le p).mp ?_,(Nat.div_lt_iff_lt_mul p).mp ?_,?_,?_⟩ <;> omega

/-- Local multiplicity bound. For a fixed integer pair the contributing
triples all lie in a single tile, with its lower corner truncated at zero. -/
theorem fiber_bound {X D E R ρ : ℕ} (T : Finset Triple)
    (thin : 10*D*ρ ≤ X) (side : ρ≤D) (p : 0<E)
    (keep : ∀ v ∈ T, Retained X D E R v) (i : ℕ × ℕ) :
    (fiber X ρ T i).card ≤ R*(ρ/E+2) := by
  rcases (fiber X ρ T i).eq_empty_or_nonempty with nil|⟨w,hw⟩
  · simp [nil]
  obtain ⟨hw',hit⟩ := mem_filter.mp hw
  have g := keep w hw'
  have r := tile_of_cell g.mp hit
  have a : i.1+1-ρ ≤ D := Nat.le_of_mul_le_mul_right (r.1.trans g.first) g.mp
  have b : i.2+1-ρ ≤ 8*D := r.2.2.1.trans g.second
  apply tile_count (X:=X) (a:=i.1+1-ρ) (b:=i.2+1-ρ) _ _ p
  · intro v hv
    obtain ⟨h,hh⟩ := mem_filter.mp hv
    have q := keep v h
    exact ⟨q.mp,q.dp,q.ep,tile_of_cell q.mp hh,q.cap⟩
  nlinarith only [thin,Nat.mul_le_mul_right ρ a,Nat.mul_le_mul_right ρ b,
    Nat.mul_le_mul_right ρ side]

lemma double_count (X ρ : ℕ) (T : Finset Triple) (f : ℕ × ℕ → ℝ) :
    ∑ i ∈ regionPairs X ρ T, ((fiber X ρ T i).card:ℝ)*f i =
      ∑ v ∈ T, ∑ i ∈ cells X ρ v, f i := by
  simp_rw [← nsmul_eq_mul,← sum_const,fiber,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [← sum_filter]
  have sub : cells X ρ v ⊆ regionPairs X ρ T := subset_biUnion_of_mem (cells X ρ) hv
  rw [filter_mem_eq_inter,inter_eq_right.mpr sub]

lemma total (X ρ : ℕ) (T : Finset Triple) :
    ∑ i ∈ regionPairs X ρ T, ((fiber X ρ T i).card:ℝ) = (T.card:ℝ)*(ρ:ℝ)^2 := by
  simpa only [mul_one,sum_const,nsmul_eq_mul,cells_card,Nat.cast_pow] using
    double_count X ρ T (fun _ => 1)

end Local470.Triple
#print axioms Local470.Triple.fiber_bound

/-! ## From a continuous integral to an integer correlation -/

namespace Local470.Block
open Finset Rotation

noncomputable def shifted (W : ℝ → ℝ) (s t z : ℝ) :=
  corner W z (z+s) (z+t) (z+s+t)

noncomputable def correlation (W : ℝ → ℝ) (s t : ℝ) :=
  ∑ᶠ n : ℤ, shifted W s t n

noncomputable def meshCost (D S L ρ : ℝ) := 48*D*S^3*L*(1+2*ρ)

namespace Window
variable {W : ℝ → ℝ} {X D S L : ℝ} (w : Window W X D S L)
include w

lemma shifted_support (s t : ℝ) : Supported (shifted W s t) X D := by
  intro z nz
  exact w.1 z (fun h => nz (by simp [shifted,corner,h]))

lemma shifted_cont (s t : ℝ) : Continuous (shifted W s t) := by
  have cw : Continuous W := (show LipschitzWith ⟨L,w.lp⟩ W from
    lipschitzWith_iff_dist_le_mul.mpr (by
      intro x y
      rw [Real.dist_eq,Real.dist_eq]
      exact w.2.2 x y)).continuous
  unfold shifted corner
  fun_prop

lemma mesh_point {s t a b ρ : ℝ} (dp : 1≤D) (ds : |s-a|≤ρ) (dt : |t-b|≤ρ)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |sample (shifted W s t) 1 x - correlation W a b| ≤ meshCost D S L ρ := by
  have rp := (abs_nonneg _).trans ds
  have l := w.lp
  have p := w.sp
  have d : 0≤D := by linarith
  have asp : 1≤D/1 := by simpa
  have eq : correlation W a b = sample (shifted W a b) 1 0 := by
    simp [correlation,sample]
  let T := near (X/1-x) (D/1) ∪ near (X/1-0) (D/1)
  rw [eq,sample_eq zero_lt_one d le_rfl (w.shifted_support s t) x T subset_union_left,
    sample_eq zero_lt_one d le_rfl (w.shifted_support a b) 0 T subset_union_right,
    ← sum_sub_distrib]
  apply le_trans (b:=(T.card:ℝ)*(4*S^3*L*(1+2*ρ)))
  · apply abs_sum_bound
    intro i _
    apply w.diff
    all_goals
      rw [abs_le]
      constructor <;> linarith only [hx.1,hx.2,(abs_le.mp ds).1,(abs_le.mp ds).2,
        (abs_le.mp dt).1,(abs_le.mp dt).2,rp]
  unfold meshCost
  exact (mul_le_mul_of_nonneg_right (near_both _ _ asp)
    (by positivity : 0≤4*S^3*L*(1+2*ρ))).trans_eq (by ring)

/-- Compare the integral at two real shifts directly with the signed
correlation at nearby integer shifts, averaging over a unit translation. -/
theorem mesh {s t a b ρ : ℝ} (dp : 1≤D) (away : 2*D<X)
    (ds : |s-a|≤ρ) (dt : |t-b|≤ρ) :
    |mass X D (shifted W s t) - correlation W a b| ≤ meshCost D S L ρ := by
  let G := sample (shifted W s t) 1
  have cw := w.shifted_cont s t
  have eq := sample_mean zero_lt_one away (w.shifted_support s t) cw
  rw [inv_one,one_mul] at eq
  have cs : IntervalIntegrable G MeasureTheory.volume 0 1 := by
    obtain ⟨K,hK⟩ := exists_nat_gt (X+2*D)
    have hK' : X+2*D < 1*(K:ℝ) := by simpa using hK
    have e : Set.EqOn G (fun x => ∑ n ∈ range K, shifted W s t (1*((n:ℝ)+x)))
        (Set.Icc (0:ℝ) 1) := fun _ h => sample_unit zero_lt_one away hK' (w.shifted_support s t) h
    have c : Continuous (fun x : ℝ => ∑ n ∈ range K, shifted W s t (1*((n:ℝ)+x))) :=
      continuous_finsetSum _ (fun n _ => cw.comp (continuous_const.mul
        (continuous_const.add continuous_id)))
    exact (c.intervalIntegrable _ _).congr (by
      rw [Set.uIoc_of_le zero_le_one]
      exact e.symm.mono Set.Ioc_subset_Icc_self)
  have val := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x => G x - correlation W a b) (a:=0) (b:=1) (C:=meshCost D S L ρ) (by
      intro x hx
      rw [Real.norm_eq_abs]
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact w.mesh_point dp ds dt x ⟨hx.1.le,hx.2⟩)
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub cs
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,one_smul,abs_one,mul_one] at val
  rw [← eq]
  exact val

end Window
end Local470.Block
#print axioms Local470.Block.Window.mesh

/-! ## Counting the use of each correlation -/

namespace Local470.Triple
open Finset Block

lemma close_cell {X ρ : ℕ} {v : Triple} {i : ℕ × ℕ}
    (p : 0<v.m) (hi : i ∈ cells X ρ v) :
    |(v.d:ℝ)*X/v.m - i.1| ≤ ρ ∧ |(v.e:ℝ)*v.m - i.2| ≤ ρ := by
  rw [cells,mem_product,mem_Ico,mem_Ico] at hi
  have pm : 0<(v.m:ℝ) := by exact_mod_cast p
  have le : ((v.d*X/v.m:ℕ):ℝ) ≤ (v.d:ℝ)*X/v.m := by
    rw [le_div_iff₀ pm]
    exact_mod_cast Nat.div_mul_le_self (v.d*X) v.m
  have lt : (v.d:ℝ)*X/v.m < ((v.d*X/v.m:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ pm]
    exact_mod_cast (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have l : ((v.d*X/v.m:ℕ):ℝ) ≤ i.1 := by exact_mod_cast hi.1.1
  have h : (i.1:ℝ)+1 ≤ ((v.d*X/v.m:ℕ):ℝ)+ρ := by exact_mod_cast hi.1.2
  have n : (0:ℝ) ≤ ρ := Nat.cast_nonneg _
  have j : (v.e:ℝ)*v.m ≤ i.2 := by exact_mod_cast hi.2.1
  have k : (i.2:ℝ)< (v.e:ℝ)*v.m + ρ := by exact_mod_cast hi.2.2
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

noncomputable def signed (W : ℝ → ℝ) (σ τ : ℝ) (i : ℕ × ℕ) :=
  correlation W (σ*i.1) (τ*i.2)

noncomputable def rowMass (W : ℝ → ℝ) (X D : ℕ) (σ τ : ℝ) (v : Triple) :=
  mass X D (moving W X (σ*v.d) (τ*v.e) v.m)

lemma cell_error {W : ℝ → ℝ} {S L σ τ : ℝ} {X D ρ : ℕ}
    (w : Window W X D S L) (dp : 1≤(D:ℝ)) (away : 2*(D:ℝ)<X)
    (sg : |σ|=1) (tg : |τ|=1)
    {v : Triple} {i : ℕ × ℕ} (p : 0<v.m) (hi : i ∈ cells X ρ v) :
    |rowMass W X D σ τ v| ≤ |signed W σ τ i| + meshCost D S L ρ := by
  obtain ⟨ds,dt⟩ := close_cell p hi
  have a : |σ*v.d*X/v.m - σ*i.1|≤ρ := by
    rw [mul_assoc,mul_div_assoc,← mul_sub,abs_mul,sg,one_mul]
    exact ds
  have b : |τ*v.e*v.m - τ*i.2|≤ρ := by
    rw [mul_assoc,← mul_sub,abs_mul,tg,one_mul]
    exact dt
  have e : |rowMass W X D σ τ v - signed W σ τ i| ≤ meshCost D S L ρ := w.mesh dp away a b
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans e))

lemma energy_bound (T : Finset Triple) {X D E R ρ : ℕ}
    (thin : 10*D*ρ ≤ X) (side : ρ≤D) (p : 0<E)
    (keep : ∀ v ∈ T, Retained X D E R v) (f : ℕ × ℕ → ℝ) :
    ∑ v ∈ T, ∑ i ∈ cells X ρ v, |f i| ≤
      Real.sqrt (((R*(ρ/E+2):ℕ):ℝ)*((T.card:ℝ)*(ρ:ℝ)^2) *
        ∑ i ∈ regionPairs X ρ T, f i ^ 2) := by
  rw [← double_count X ρ T (fun i => |f i|),← total X ρ T]
  apply Real.le_sqrt_of_sq_le
  apply shift_energy
  intro i _
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast fiber_bound T thin side p keep i⟩

/-- After spreading over nearby shifts, each integer correlation is charged
with a multiplicity bounded by the divisor cap and the length of one tile. -/
theorem sum_mass (T : Finset Triple) {X D E R ρ : ℕ} {W : ℝ → ℝ} {S L σ τ : ℝ}
    (w : Window W X D S L) (dp : 1≤(D:ℝ)) (away : 2*(D:ℝ)<X)
    (sg : |σ|=1) (tg : |τ|=1) (thin : 10*D*ρ ≤ X) (side : ρ≤D) (p : 0<E)
    (keep : ∀ v ∈ T, Retained X D E R v) :
    (ρ:ℝ)^2 * (∑ v ∈ T, |rowMass W X D σ τ v|) ≤
      Real.sqrt (((R*(ρ/E+2):ℕ):ℝ)*((T.card:ℝ)*(ρ:ℝ)^2) *
        ∑ i ∈ regionPairs X ρ T, signed W σ τ i ^ 2) +
      (T.card:ℝ) * ((ρ:ℝ)^2 * meshCost D S L ρ) := by
  apply le_trans _ (add_le_add (energy_bound T thin side p keep (signed W σ τ)) le_rfl)
  rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have h := sum_le_sum (s:=cells X ρ v)
    (fun i hi => cell_error w dp away sg tg (keep v hv).mp hi)
  rw [sum_add_distrib,sum_const,sum_const,cells_card,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow] at h
  exact h

end Local470.Triple
#print axioms Local470.Triple.sum_mass

/-! ## Size of a retained set and the integer cutoffs -/

namespace Local470.Triple
open Finset Block

structure Good (D h M P : ℝ) (v : Triple) : Prop where
  lo : M ≤ v.m
  hi : (v.m:ℝ) ≤ 2*M
  dp : 0 < v.d
  small : (v.d:ℝ) ≤ M/h
  big : D/M/P ≤ v.e
  short : (v.e:ℝ) ≤ 4*(D/M)
  divisors : ((v.d*v.e).divisors.card:ℝ) ≤ P

lemma Good.keep {X D : ℕ} {h M P : ℝ} (eq : (X:ℝ)=D*h) (dp : 0<(D:ℝ))
    (hp : 0<h) (mp : 0<M) {v : Triple} (g : Good D h M P v) :
    Retained X D ⌈(D:ℝ)/M/P⌉₊ ⌊P⌋₊ v := by
  refine ⟨by exact_mod_cast mp.trans_le g.lo,g.dp,Nat.ceil_le.mpr g.big,
    Nat.le_floor g.divisors,?_,?_⟩
  · have t : (v.d:ℝ)*X ≤ D*(v.m:ℝ) := by
      rw [eq,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (((le_div_iff₀ hp).mp g.small).trans g.lo) dp.le
    exact_mod_cast t
  have t : (v.e:ℝ)*v.m ≤ 8*(D:ℝ) := by
    apply (mul_le_mul g.short g.hi (by positivity) (by positivity)).trans_eq
    field_simp
    ring
  exact_mod_cast t

lemma good_size {D h M P : ℝ} (T : Finset Triple) (dp : 0<D) (hp : 0<h)
    (mp : 0<M) (pp : 0<P) (g : ∀ v ∈ T, Good D h M P v) :
    (T.card:ℝ) ≤ 9*M*(D/h) := by
  let code := fun v : Triple => (v.m,v.d,v.e)
  let box := (Icc 1 ⌊2*M⌋₊) ×ˢ ((Icc 1 ⌊M/h⌋₊) ×ˢ (Icc 1 ⌊4*(D/M)⌋₊))
  have sub : T.image code ⊆ box := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have a := g v hv
    have pm : 0<v.m := by exact_mod_cast mp.trans_le a.lo
    have pe : 0<v.e := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<D/M/P) a.big)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨pm,Nat.le_floor a.hi⟩,mem_product.mpr
      ⟨mem_Icc.mpr ⟨a.dp,Nat.le_floor a.small⟩,mem_Icc.mpr ⟨pe,Nat.le_floor a.short⟩⟩⟩
  have inj : Set.InjOn code (T:Set Triple) := by
    intro v _ w _ e
    cases v; cases w
    simp [code] at e
    exact by congr <;> tauto
  have sz := card_le_card sub
  rw [card_image_iff.mpr inj] at sz
  simp only [box,card_product,Nat.card_Icc,Nat.add_sub_cancel] at sz
  have sz' : (T.card:ℝ) ≤ (⌊2*M⌋₊:ℝ)*((⌊M/h⌋₊:ℝ)*⌊4*(D/M)⌋₊) := by exact_mod_cast sz
  apply sz'.trans
  apply le_trans (b:=2*M*(M/h*(4*(D/M))))
  · gcongr <;> apply Nat.floor_le <;> positivity
  field_simp
  linarith

lemma parameters {X D : ℕ} {h M P : ℝ} (eq : (X:ℝ)=D*h) (p : 20≤P)
    (ph : P≤h) (hd : h≤D) (hm : (D:ℝ)/h≤M) :
    let ρ := ⌈h/P⌉₊
    let E := ⌈(D:ℝ)/M/P⌉₊
    10*D*ρ ≤ X ∧ ρ ≤ D ∧ 0 < E ∧ h/P ≤ ρ ∧ (ρ:ℝ) ≤ 2*(h/P) ∧
      ((⌊P⌋₊*(ρ/E+2):ℕ):ℝ) ≤ 4*P*M/((D:ℝ)/h) := by
  have pp : 0<P := by linarith
  have hp := pp.trans_le ph
  have dp := hp.trans_le hd
  have mp : 0<M := lt_of_lt_of_le (by positivity) hm
  let ρ := ⌈h/P⌉₊
  let E := ⌈(D:ℝ)/M/P⌉₊
  have c : 1≤h/P := (one_le_div pp).mpr ph
  have lo : h/P ≤ (ρ:ℝ) := Nat.le_ceil _
  have hi : (ρ:ℝ) ≤ 2*(h/P) := by
    unfold ρ
    linarith only [c,Nat.ceil_lt_add_one (by positivity : 0≤h/P)]
  have he : (D:ℝ)/M/P ≤ (E:ℝ) := Nat.le_ceil _
  have thin : 10*(ρ:ℝ)≤h := by
    have q : 10*(2*(h/P)) ≤ h := by field_simp; linarith
    linarith
  refine ⟨?_,?_,by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<(D:ℝ)/M/P) he),lo,hi,?_⟩
  · have a : 10*(D:ℝ)*ρ ≤ X := by
      rw [eq,mul_right_comm,mul_comm (D:ℝ)]
      exact mul_le_mul_of_nonneg_right thin dp.le
    exact_mod_cast a
  · exact_mod_cast (show (ρ:ℝ)≤D by linarith)
  have ratio : ((ρ/E:ℕ):ℝ) ≤ 2*M/((D:ℝ)/h) := by
    apply (Nat.cast_div_le).trans
    apply (div_le_div₀ (by positivity) hi (by positivity) he).trans_eq
    field_simp
  have q : 2≤2*M/((D:ℝ)/h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  change ((⌊P⌋₊*(ρ/E+2):ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  apply (mul_le_mul (Nat.floor_le pp.le) (add_le_add ratio q) (by positivity) pp.le).trans_eq
  ring

end Local470.Triple

/-! ## The integral estimate for one sign pattern -/

namespace Local470.Triple
open Finset Block

lemma energy_term {D h M P ρ A B C : ℝ} (dp : 0<D) (hp : 0<h) (mp : 0<M) (pp : 0<P)
    (lo : h/P≤ρ) (bp : 0≤B) (cp : 0≤C)
    (a : A≤4*P*M/(D/h)) (b : B≤9*M*(D/h)) (c : C≤D^4/P^5) :
    Real.sqrt (A*(B*ρ^2)*C) ≤ ρ^2*(M*(6*D*(D/h)/P)) := by
  have rp : 0<ρ := lt_of_lt_of_le (by positivity) lo
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  apply le_trans (b:=(4*P*M/(D/h))*(9*M*(D/h)*ρ^2)*(D^4/P^5))
  · gcongr
  calc
    _ = ρ^2 * ((h/P)^2 * (M*(6*D*(D/h)/P))^2) := by field_simp; ring
    _ ≤ ρ^2 * (ρ^2 * (M*(6*D*(D/h)/P))^2) := by gcongr
    _ = _ := by ring

lemma mesh_term {D h M P ρ B S : ℝ} (dp : 0<D) (hp : 0<h) (mp : 0<M) (pp : 0<P)
    (ph : P≤h) (sp : 0≤S) (rp : 0≤ρ) (hi : ρ≤2*(h/P)) (b : B≤9*M*(D/h)) :
    B*(ρ^2*meshCost D S (S/h) ρ) ≤ ρ^2*(M*(2160*S^4*D*(D/h)/P)) := by
  have t : 1+2*ρ≤5*(h/P) := by linarith only [hi,(one_le_div pp).mpr ph]
  unfold meshCost
  apply le_trans (b:=9*M*(D/h)*(ρ^2*(48*D*S^3*(S/h)*(5*(h/P)))))
  · gcongr
  apply le_of_eq
  field_simp
  ring

/-- The energy hypothesis is the sum of squares of signed four-point
correlations, restricted to one quadrant. -/
def EnergyBound (W : ℝ → ℝ) (D P σ τ : ℝ) : Prop :=
  ∀ I : Finset (ℕ × ℕ), ∑ i ∈ I, signed W σ τ i ^ 2 ≤ D^4/P^5

/-- Quantitative Section 6 estimate for retained triples of one sign pattern.
There is no uniformity assumption on any individual four-point correlation. -/
theorem sum_targets (T : Finset Triple) {X D : ℕ} {W : ℝ → ℝ} {S h M P σ τ : ℝ}
    (w : Window W X D S (S/h)) (eq : (X:ℝ)=D*h)
    (sg : |σ|=1) (tg : |τ|=1) (p : 20≤P) (ph : P≤h)
    (hd : h≤D) (hm : (D:ℝ)/h≤M)
    (good : ∀ v ∈ T, Good D h M P v)
    (energy : EnergyBound W D P σ τ) :
    ∑ v ∈ T, |target X D (moving W X (σ*v.d) (τ*v.e)) v.m| ≤
      (6+2160*S^4)*(D:ℝ)*(D/h)/P := by
  have pp : 0<P := by linarith
  have hp := pp.trans_le ph
  have dp := hp.trans_le hd
  have mp : 0<M := lt_of_lt_of_le (by positivity) hm
  have away : 2*(D:ℝ)<X := by rw [eq,mul_comm]; exact mul_lt_mul_of_pos_left (by linarith) dp
  let ρ := ⌈h/P⌉₊
  obtain ⟨thin,side,ep,lo,hi,cap⟩ := parameters eq p ph hd hm
  have rp : 0<(ρ:ℝ) := lt_of_lt_of_le (by positivity : 0<h/P) lo
  have keep (v : Triple) (hv : v∈T) := (good v hv).keep eq dp hp mp
  have mass := sum_mass T w (by linarith) away sg tg thin side ep keep
  have sz := good_size T dp hp mp pp good
  have et := energy_term dp hp mp pp lo (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)) cap sz
    (energy (regionPairs X ρ T))
  have mt := mesh_term dp hp mp pp ph w.sp rp.le hi sz
  apply le_of_mul_le_mul_left _ mp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos rp)
  apply le_trans _ ((mass.trans (add_le_add et mt)).trans_eq (by ring :
    (ρ:ℝ)^2*(M*(6*D*(D/h)/P)) + (ρ:ℝ)^2*(M*(2160*S^4*D*(D/h)/P)) =
      (ρ:ℝ)^2*(M*((6+2160*S^4)*D*(D/h)/P))))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  have vm := (good v hv).lo
  have vp := mp.trans_le vm
  rw [target,abs_mul,abs_of_pos (inv_pos.mpr vp),← mul_assoc,← div_eq_mul_inv]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one vp).mpr vm)

end Local470.Triple
#print axioms Local470.Triple.sum_targets

/-! ## Representing a quadrant of the shift sum by triples -/

namespace Local470.Smooth
open Finset Block Triple
open scoped Classical

def tag (t : ℤ × ℤ) := (decide (0 ≤ t.1), decide (0 ≤ t.2))
noncomputable def orient (b : Bool) : ℝ := if b then 1 else -1

lemma orient_abs (b : Bool) : |orient b| = 1 := by cases b <;> simp [orient]

lemma mag (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

lemma orient_id (i : ℤ) : orient (decide (0 ≤ i)) * i.natAbs = (i:ℝ) := by
  rw [mag]
  by_cases h : 0 ≤ i
  · simp [orient,h,abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ i)]
  simp [orient,h,abs_of_neg (by exact_mod_cast lt_of_not_ge h : (i:ℝ)<0)]

def Eligible (n : ℕ) (M P : ℝ) (t : ℤ × ℤ) : Prop :=
  0<t.1.natAbs ∧ (D n:ℝ)/M/P ≤ |(t.2:ℝ)| ∧
  ((t.1.natAbs*t.2.natAbs).divisors.card:ℝ) ≤ P

def tripleAt (v : ℤ → ℕ) (x : Σ _t : ℤ × ℤ, ℕ) : Triple :=
  ⟨v x.1.1 + x.2, x.1.1.natAbs, x.1.2.natAbs⟩

lemma triple_inj (v : ℤ → ℕ) {x y : Σ _t : ℤ × ℤ, ℕ}
    (sg : tag x.1 = tag y.1) (eq : tripleAt v x=tripleAt v y) : x=y := by
  obtain ⟨⟨a,b⟩,j⟩ := x
  obtain ⟨⟨c,d⟩,k⟩ := y
  simp only [tripleAt,Triple.mk.injEq] at eq
  simp only [tag,Prod.mk.injEq] at sg
  have one : a=c := by
    apply Int.cast_injective (α:=ℝ)
    rw [← orient_id a,← orient_id c,sg.1,eq.2.1]
  have two : b=d := by
    apply Int.cast_injective (α:=ℝ)
    rw [← orient_id b,← orient_id d,sg.2,eq.2.2]
  subst c d
  rw [Nat.add_left_cancel eq.1]

def Uniform (n : ℕ) (P : ℝ) : Prop :=
  ∀ σ τ : ℝ, |σ|=1 → |τ|=1 → EnergyBound (weight n) (D n) P σ τ

theorem quadrant {n : ℕ} (a : 5≤n) (M P : ℝ) (T : Finset (ℤ × ℤ))
    (v N : ℤ → ℕ) (c : Bool × Bool) (p : 20≤P) (ph : P≤side n)
    (hm : (D n:ℝ)/side n ≤ M)
    (shifts : ∀ t ∈ T, |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M))
    (ranges : ∀ t ∈ T, M≤v t.1 ∧ (v t.1:ℝ)+N t.1≤2*M+1)
    (keep : ∀ t ∈ T, Eligible n M P t)
    (sgn : ∀ t ∈ T, tag t=c) (energy : Uniform n P) :
    ∑ t ∈ T, |integrals n (v t.1) (N t.1) t| ≤
      (6+2160*amplitude n^4)*(D n:ℝ)*((D n:ℝ)/side n)/P := by
  let I := T.sigma (fun t => range (N t.1))
  have fromI (x : Σ _t : ℤ × ℤ, ℕ) (hx : x∈I) : x.1∈T := (mem_sigma.mp hx).1
  have inj : Set.InjOn (tripleAt v) (I:Set (Σ _t : ℤ × ℤ, ℕ)) := by
    intro x hx y hy eq
    exact triple_inj v ((sgn _ (fromI _ hx)).trans (sgn _ (fromI _ hy)).symm) eq
  have good : ∀ u ∈ I.image (tripleAt v), Good (D n) (side n) M P u := by
    intro u hu
    obtain ⟨⟨t,j⟩,hit,rfl⟩ := mem_image.mp hu
    obtain ⟨ht,hj⟩ := mem_sigma.mp hit
    obtain ⟨l,r⟩ := ranges t ht
    obtain ⟨d,e⟩ := shifts t ht
    obtain ⟨pd,be,cap⟩ := keep t ht
    have q : (j:ℝ)+1 ≤ N t.1 := by exact_mod_cast mem_range.mp hj
    refine ⟨?_,?_,pd,?_,?_,?_,cap⟩ <;> simp only [tripleAt,Nat.cast_add,mag]
    · exact l.trans (le_add_of_nonneg_right (by positivity))
    · linarith
    · exact d
    · exact be
    · exact e
  obtain ⟨_,hd,eq,_⟩ := dyadic a
  have bound := sum_targets _ (weight_window a) eq (orient_abs c.1) (orient_abs c.2)
    p ph (by exact_mod_cast hd) hm good
    (energy _ _ (orient_abs _) (orient_abs _))
  rw [sum_image inj] at bound
  unfold I at bound
  rw [sum_sigma] at bound
  apply le_trans _ bound
  apply sum_le_sum
  intro t ht
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [← sgn t ht]
  simp only [tripleAt,tag,orient_id,Nat.cast_add,le_refl]

end Local470.Smooth
#print axioms Local470.Smooth.quadrant

/-! ## Combining the four quadrants with the averaging estimate -/

namespace Local470.Smooth
open Finset Block Triple Filter
open scoped Classical

lemma raw_bound {W : ℝ → ℝ} {M D X S L : ℝ} (w : Window W X D S L)
    (mp : 0<M) (width : M≤D) {m : ℝ} (mm : M≤m) (d e : ℝ) :
    |∑ᶠ i : ℤ, rectangle W d e m i| ≤ 6*(D/M)*S^4 := by
  let f (z : ℝ) := rectangle W d e m (z/m)
  have p := mp.trans_le mm
  have supp : Supported f X D := by
    intro z nz
    apply w.1
    intro zero
    exact nz (by simp [f,rectangle,corner,mul_div_cancel₀ _ p.ne',zero])
  have sm := sample_bound mp (mp.trans_le width).le ((one_le_div mp).mpr width)
    mm supp (by positivity : 0≤S^4) (fun _ => w.four _ _ _ _) 0
  simpa only [sample,f,add_zero,mul_div_cancel_left₀ _ p.ne'] using sm

lemma short_bound {n : ℕ} (a : 5≤n) {M : ℝ} (one : 1≤M) (width : M≤D n)
    (t : ℤ × ℤ) (v N : ℕ) (b : M≤v) (up : (v:ℝ)+N≤2*M+1) :
    |products n v N t| ≤ 12*(D n:ℝ)*amplitude n^4 := by
  have mp : 0<M := by linarith
  have q : (N:ℝ)≤2*M := by linarith
  have g := weight_window a
  unfold products
  apply le_trans (b:=((range N).card:ℝ)*(6*((D n:ℝ)/M)*amplitude n^4))
  · apply Rotation.abs_sum_bound
    intro j _
    exact raw_bound g mp width (b.trans (le_add_of_nonneg_right (by positivity))) _ _
  rw [card_range]
  apply (mul_le_mul_of_nonneg_right q (by positivity : 0≤6*((D n:ℝ)/M)*amplitude n^4)).trans_eq
  field_simp
  ring

noncomputable def discarded (n : ℕ) (M P : ℝ) (T : Finset (ℤ × ℤ)) :=
  T.filter (fun t => ¬ Eligible n M P t)

lemma all_integrals {n : ℕ} (a : 5≤n) (M P : ℝ) (T : Finset (ℤ × ℤ))
    (v N : ℤ → ℕ) (p : 20≤P) (ph : P≤side n)
    (hm : (D n:ℝ)/side n ≤ M)
    (shifts : ∀ t ∈ T, |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M))
    (ranges : ∀ t ∈ T, M≤v t.1 ∧ (v t.1:ℝ)+N t.1≤2*M+1)
    (keep : ∀ t ∈ T, Eligible n M P t) (energy : Uniform n P) :
    ∑ t ∈ T, |integrals n (v t.1) (N t.1) t| ≤
      4*((6+2160*amplitude n^4)*(D n:ℝ)*((D n:ℝ)/side n)/P) := by
  rw [← sum_fiberwise T tag]
  have z (c : Bool × Bool) :=
    quadrant a M P (T.filter fun t => tag t=c) v N c p ph hm
      (fun t ht => shifts t (mem_filter.mp ht).1) (fun t ht => ranges t (mem_filter.mp ht).1)
      (fun t ht => keep t (mem_filter.mp ht).1) (fun t ht => (mem_filter.mp ht).2) energy
  apply (sum_le_card_nsmul _ _ _ (fun c _ => z c)).trans_eq
  rw [nsmul_eq_mul]
  norm_num

/-- An explicit bound for (4) on the dyadic sequence. It accounts separately
for discarded pairs, the averaging error, and the retained correlations. -/
theorem rectangle_reduction :
    ∀ᶠ n in atTop, ∀ (M P : ℝ) (T : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → ℝ)
      (v N : ℤ → ℕ),
      (side n:ℝ)≤M → M≤D n → M^2≤4*(X n:ℝ) → 20≤P → P≤side n →
      (∀ t ∈ T, |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M)) →
      (∀ t ∈ T, |ω t|≤1) →
      (∀ t ∈ T, M≤v t.1 ∧ (v t.1:ℝ)≤2*M ∧ (v t.1:ℝ)+N t.1≤2*M+1) →
      Uniform n P →
      |∑ t ∈ T, ω t * products n (v t.1) (N t.1) t| ≤
        ((discarded n M P T).card:ℝ)*(12*(D n:ℝ)*amplitude n^4) +
        ((D n:ℝ)*((D n:ℝ)/side n) * (1/(11/10:ℝ)^n) +
        4*((6+2160*amplitude n^4)*(D n:ℝ)*((D n:ℝ)/side n)/P)) := by
  filter_upwards [eventually_ge_atTop 5,sum_rectangles] with n a approx
  intro M P T ω v N hb width scale p ph shifts wt ranges energy
  obtain ⟨hp,_,_,tiny⟩ := dyadic a
  have hm : (D n:ℝ)/side n ≤ M := by
    apply le_trans _ hb
    rw [div_le_iff₀ (by linarith : 0<(side n:ℝ)),← sq]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (one_le_pow₀
      (by norm_num : (1:ℝ)≤6/5)))).trans tiny
  let A := T.filter (Eligible n M P)
  have sub : A ⊆ T := filter_subset _ _
  have g := approx M A ω (fun d => v d) N hb width scale
    (fun t h => shifts t (sub h)) (fun t h => wt t (sub h)) (fun t h => ranges t (sub h))
  have s := all_integrals a M P A v N p ph hm (fun t h => shifts t (sub h))
    (fun t h => ⟨(ranges t (sub h)).1,(ranges t (sub h)).2.2⟩)
    (fun _ h => (mem_filter.mp h).2) energy
  rw [← sum_filter_add_sum_filter_not T (Eligible n M P),add_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply Rotation.abs_sum_bound
    intro t ht
    have mem := (mem_filter.mp ht).1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt t mem)).trans
      (short_bound a (by linarith : 1≤M) width t _ _ (ranges t mem).1 (ranges t mem).2.2)
  apply sub_le_iff_le_add.mp
  apply le_trans _ g
  apply le_trans _ (abs_abs_sub_abs_le _ _)
  apply le_trans _ (le_abs_self _)
  apply sub_le_sub_left
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ s
  apply sum_le_sum
  intro t ht
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (wt _ (sub ht))

end Local470.Smooth
#print axioms Local470.Smooth.rectangle_reduction

/-! ## A first moment bound for the divisor function -/

namespace Local470.Smooth
open Finset

lemma divisor_product (m n : ℕ) :
    (m*n).divisors.card ≤ m.divisors.card*n.divisors.card := by
  let f (z : ℕ × ℕ) := z.1*z.2
  have sub : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image f := by
    intro x hx
    obtain ⟨le,ne⟩ := Nat.mem_divisors.mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul le
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨ha,left_ne_zero_of_mul ne⟩,Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul ne⟩⟩,rfl⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq (card_product _ _)

lemma dyadic_harmonic (k : ℕ) :
    ∑ d ∈ Icc 1 (2^k : ℕ), (1:ℝ)/d ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let N := (2:ℕ)^k
    have p : 0<N := by unfold N; positivity
    have eq : Icc 1 (2^(k+1):ℕ) = Icc 1 N ∪ Ioc N (N*2) := by
      rw [pow_succ]
      change Icc 1 (N*2) = _
      ext i
      rw [mem_union,mem_Icc,mem_Icc,mem_Ioc]
      omega
    rw [eq,sum_union (by
      apply disjoint_left.mpr
      intro i l r
      exact (mem_Ioc.mp r).1.not_ge (mem_Icc.mp l).2)]
    have tail : ∑ d ∈ Ioc N (N*2), (1:ℝ)/d ≤ 1 := by
      apply le_trans (b:=∑ _ ∈ Ioc N (N*2), (1:ℝ)/N)
      · exact sum_le_sum (fun d hd => one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (mem_Ioc.mp hd).1.le))
      rw [sum_const,Nat.card_Ioc,show N*2-N=N by omega,nsmul_eq_mul]
      field_simp
      exact le_rfl
    push_cast
    exact add_le_add ih tail

lemma tau_sum {N k : ℕ} (limit : N≤2^k) :
    ∑ n ∈ Icc 0 N, (n.divisors.card:ℝ) ≤ (N:ℝ)*((k:ℝ)+1) := by
  have expand (n : ℕ) (hn : n ∈ Icc 0 N) :
      (n.divisors.card:ℝ) = ∑ d ∈ Icc 1 (2^k:ℕ), if d ∈ n.divisors then (1:ℝ) else 0 := by
    have sub : n.divisors ⊆ Icc 1 (2^k:ℕ) := by
      intro i hi
      obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hi
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero nz),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv).trans ((mem_Icc.mp hn).2.trans limit)⟩
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    simp
  rw [sum_congr rfl expand,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (dyadic_harmonic k) (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have dp : 0<d := (mem_Icc.mp hd).1
  let T := (Icc 0 N).filter (fun n => d ∈ n.divisors)
  have size : T.card ≤ N/d := by
    have sub : T ⊆ (Icc 1 (N/d)).image (fun j => j*d) := by
      intro n hn
      obtain ⟨a,b⟩ := mem_filter.mp hn
      obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp b
      have e := Nat.div_mul_cancel dv
      exact mem_image.mpr ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv) dp,
        (Nat.le_div_iff_mul_le dp).mpr (e.le.trans (mem_Icc.mp a).2)⟩,e⟩
    simpa [Nat.card_Icc] using ((card_le_card sub).trans card_image_le)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc,mul_one]
  exact (Nat.cast_le.mpr size).trans Nat.cast_div_le

end Local470.Smooth
#print axioms Local470.Smooth.tau_sum

/-! ## Counting small and highly composite shifts -/

namespace Local470.Smooth
open Finset
open scoped Classical

noncomputable def penalty (B P : ℝ) (x : ℕ × ℕ) :=
  (if x.1=0 then (1:ℝ) else 0) + (if (x.2:ℝ)≤B/P then (1:ℝ) else 0) +
    (x.1.divisors.card:ℝ)*x.2.divisors.card/P

lemma penalty_pos {P : ℝ} (p : 0<P) (B : ℝ) (x : ℕ × ℕ) : 0≤penalty B P x := by
  unfold penalty
  split_ifs <;> positivity

lemma penalty_large {n : ℕ} {M P : ℝ} (p : 0<P) (t : ℤ × ℤ) (bad : ¬ Eligible n M P t) :
    1 ≤ penalty ((D n:ℝ)/M) P (t.1.natAbs,t.2.natAbs) := by
  unfold penalty
  simp only
  by_cases z : t.1.natAbs=0
  · rw [if_pos z]
    apply le_add_of_le_of_nonneg _ (by positivity)
    split_ifs <;> norm_num
  by_cases e : (t.2.natAbs:ℝ)≤ (D n:ℝ)/M/P
  · rw [if_neg z,if_pos e,zero_add]
    exact le_add_of_nonneg_right (by positivity)
  have cap : P < ((t.1.natAbs*t.2.natAbs).divisors.card:ℝ) := by
    apply lt_of_not_ge
    intro low
    exact bad ⟨Nat.pos_of_ne_zero z,by rw [← mag]; exact (lt_of_not_ge e).le,low⟩
  rw [if_neg z,if_neg e,zero_add,zero_add,le_div_iff₀ p,one_mul]
  exact cap.le.trans (by exact_mod_cast divisor_product _ _)

lemma prefix_size {A : ℝ} (p : 1≤A) :
    ((Icc 0 ⌊A⌋₊).card:ℝ) ≤ 2*A := by
  rw [Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
  linarith only [p,Nat.floor_le (by linarith : 0≤A)]

lemma small_e {B P : ℝ} (p : 0<P) (b : P≤B) (J : Finset ℕ) :
    ∑ j ∈ J, (if (j:ℝ)≤B/P then (1:ℝ) else 0) ≤ 2*(B/P) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ (prefix_size ((one_le_div p).mpr b))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor (mem_filter.mp hi).2⟩

lemma penalty_box {A B P : ℝ} {k : ℕ} (p : 1≤P) (pa : P≤A) (pb : P≤B)
    (la : ⌊A⌋₊≤2^k) (lb : ⌊4*B⌋₊≤2^k) :
    ∑ x ∈ Icc 0 ⌊A⌋₊ ×ˢ Icc 0 ⌊4*B⌋₊, penalty B P x ≤
      (12+4*((k:ℝ)+1)^2)*(A*B)/P := by
  have pp : 0<P := by linarith
  have ap := pp.trans_le pa
  have bp := pp.trans_le pb
  let I := Icc 0 ⌊A⌋₊
  let J := Icc 0 ⌊4*B⌋₊
  have i : (I.card:ℝ)≤2*A := prefix_size (p.trans pa)
  have j : (J.card:ℝ)≤8*B := (prefix_size (show 1≤4*B by linarith)).trans_eq (by ring)
  have first : ∑ x ∈ I ×ˢ J, (if x.1=0 then (1:ℝ) else 0) ≤ 8*(A*B)/P := by
    rw [sum_product_right]
    simp only [sum_ite_eq',show 0 ∈ I by simp [I],if_true,sum_const,nsmul_eq_mul,mul_one]
    apply j.trans
    rw [le_div_iff₀ pp]
    nlinarith only [mul_le_mul_of_nonneg_right pa bp.le]
  have second : ∑ x ∈ I ×ˢ J, (if (x.2:ℝ)≤B/P then (1:ℝ) else 0) ≤ 4*(A*B)/P := by
    rw [sum_product]
    apply (sum_le_card_nsmul I _ (2*(B/P)) (fun _ _ => small_e pp pb J)).trans
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right i (by positivity : 0≤2*(B/P))).trans_eq (by ring)
  have third : ∑ x ∈ I ×ˢ J, (x.1.divisors.card:ℝ)*x.2.divisors.card/P ≤
      4*((k:ℝ)+1)^2*(A*B)/P := by
    rw [← sum_div,sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    apply div_le_div_of_nonneg_right _ pp.le
    apply (mul_le_mul (tau_sum la) (tau_sum lb) (sum_nonneg (fun _ _ => by positivity))
      (by positivity)).trans
    have na := Nat.floor_le ap.le
    have nb := Nat.floor_le (by positivity : 0≤4*B)
    apply le_trans (b:=A*((k:ℝ)+1)*(4*B*((k:ℝ)+1)))
    · gcongr
    exact le_of_eq (by ring)
  unfold penalty
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add first second) third).trans_eq (by ring)

end Local470.Smooth
#print axioms Local470.Smooth.penalty_box

/-! ## The complete conditional rectangle bound -/

namespace Local470.Smooth
open Finset Filter
open scoped Classical

noncomputable def loss (n : ℕ) := 4*(12+4*((((k n+4:ℕ):ℝ)+1)^2))

theorem discarded_bound {n : ℕ} (a : 5≤n) {M P : ℝ} (T : Finset (ℤ × ℤ))
    (hb : (side n:ℝ)≤M) (width : M≤D n) (p : 1≤P)
    (pa : P≤M/side n) (pb : P≤(D n:ℝ)/M)
    (shifts : ∀ t ∈ T, |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M)) :
    ((discarded n M P T).card:ℝ) ≤ loss n*((D n:ℝ)/side n)/P := by
  let A := M/(side n:ℝ)
  let B := (D n:ℝ)/M
  let U := discarded n M P T
  have hp := (dyadic a).1
  have pp : 0<P := by linarith
  have mp : 0<M := by linarith
  have maxD : 4*D n ≤ 2^(k n+4) := by
    have d : D n≤X n := Nat.div_le_self _ _
    rw [show k n+4=2+(k n+2) by omega,pow_add]
    exact Nat.mul_le_mul_left 4 d
  have lA : ⌊A⌋₊≤2^(k n+4) := by
    have le : A ≤ M := div_le_self mp.le (by linarith)
    apply le_trans _ maxD
    have g := Nat.floor_le (pp.trans_le pa).le
    exact_mod_cast (show (⌊A⌋₊:ℝ) ≤ 4*D n by linarith only [g.trans (le.trans width),Nat.cast_nonneg (α:=ℝ) (D n)])
  have lB : ⌊4*B⌋₊≤2^(k n+4) := by
    have le : B ≤ D n := div_le_self (Nat.cast_nonneg _) (by linarith)
    apply le_trans _ maxD
    have g := Nat.floor_le (by unfold B; positivity : 0≤4*B)
    exact_mod_cast (show (⌊4*B⌋₊:ℝ) ≤ 4*D n by linarith)
  let f (z : ℤ × ℤ) := (z.1.natAbs,z.2.natAbs)
  let box := Icc 0 ⌊A⌋₊ ×ˢ Icc 0 ⌊4*B⌋₊
  have part (c : Bool × Bool) :
      ∑ _t ∈ U.filter (fun t => tag t=c), (1:ℝ) ≤
        (12+4*((((k n+4:ℕ):ℝ)+1)^2))*(A*B)/P := by
    let V := U.filter (fun t => tag t=c)
    have sub : V.image f ⊆ box := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨l,r⟩ := shifts t (mem_filter.mp (mem_filter.mp ht).1).1
      rw [← mag] at l r
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor l⟩,
        mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor r⟩⟩
    have inj : Set.InjOn f (V:Set (ℤ × ℤ)) := by
      intro x hx y hy eq
      have tagEq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have e : tripleAt (fun _ => 0) ⟨x,0⟩ = tripleAt (fun _ => 0) ⟨y,0⟩ := by
        simp only [f,Prod.mk.injEq] at eq
        simp [tripleAt,eq]
      exact congrArg Sigma.fst (triple_inj _ tagEq e)
    apply le_trans _ (penalty_box p pa pb lA lB)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=penalty B P)
      (fun x _ _ => penalty_pos pp B x))
    rw [sum_image inj]
    apply sum_le_sum
    intro t ht
    exact penalty_large pp t (mem_filter.mp (mem_filter.mp ht).1).2
  have full := sum_le_card_nsmul univ _ _ (fun c _ => part c)
  rw [sum_fiberwise,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_one] at full
  have count : (univ : Finset (Bool × Bool)).card = 4 := by simp
  rw [count,Nat.cast_ofNat] at full
  have eq : A*B=(D n:ℝ)/side n := by unfold A B; field_simp
  rw [eq] at full
  exact full.trans_eq (by unfold loss; ring)

noncomputable def rectangleLoss (n : ℕ) (P : ℝ) :=
  (12*loss n*amplitude n^4 + 4*(6+2160*amplitude n^4))/P + 1/(11/10:ℝ)^n

/-- Finite form of (4), for arbitrary subsets of the shift box, assuming
only the correlation energy estimate in addition to the size hypotheses.
The divisor loss is polynomial in n. -/
theorem rectangle_bound :
    ∀ᶠ n in atTop, ∀ (M P : ℝ) (T : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → ℝ)
      (v N : ℤ → ℕ),
      (side n:ℝ)≤M → M≤D n → M^2≤4*(X n:ℝ) → 20≤P → P≤side n →
      P≤M/side n → P≤(D n:ℝ)/M →
      (∀ t ∈ T, |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M)) →
      (∀ t ∈ T, |ω t|≤1) →
      (∀ t ∈ T, M≤v t.1 ∧ (v t.1:ℝ)≤2*M ∧ (v t.1:ℝ)+N t.1≤2*M+1) →
      Uniform n P →
      |∑ t ∈ T, ω t * products n (v t.1) (N t.1) t| ≤
        (D n:ℝ)*((D n:ℝ)/side n)*rectangleLoss n P := by
  filter_upwards [eventually_ge_atTop 5,rectangle_reduction] with n a red
  intro M P T ω v N hb width scale p ph pa pb shifts wt ranges energy
  have small := discarded_bound a T hb width (by linarith : 1≤P) pa pb shifts
  apply (red M P T ω v N hb width scale p ph shifts wt ranges energy).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right small
    (by positivity : 0≤12*(D n:ℝ)*amplitude n^4)) le_rfl).trans_eq
  unfold rectangleLoss
  ring

end Local470.Smooth
#print axioms Local470.Smooth.discarded_bound
#print axioms Local470.Smooth.rectangle_bound
