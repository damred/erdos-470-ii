/-
Erdős 470(ii). Passing an unaveraged energy estimate through the tent.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

Cube.transfer handles convolution, extension by zero, and perturbation
by a model error with small box averages. Cube.infinite still assumes
Cube.RawInput along a cofinal subsequence.
-/
import Erdos470Energy

/-! ## Exchanging the displacement and the shift -/

namespace Local470.Cube
open Finset

def On (U : Finset ℤ) (f : ℤ → ℝ) : Prop := ∀ i, f i≠0 → i∈U
def diffs (U : Finset ℤ) : Finset ℤ := (U ×ˢ U).image (fun z => z.2-z.1)

lemma mem_diffs {i j : ℤ} {U : Finset ℤ} (hi : i∈U) (hj : j∈U) : j-i∈diffs U :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

noncomputable def cross (U : Finset ℤ) (f g : ℤ → ℝ) (s : ℤ) :=
  ∑ i ∈ U, f i * g (i+s)

/-- Expand the square and exchange the displacement of two base points
with the correlation shift. All boundary terms vanish by support. -/
theorem exchange (U T : Finset ℤ) (cover : diffs U ⊆ T)
    {f g : ℤ → ℝ} (hf : On U f) (hg : On U g) :
    ∑ t ∈ T, (cross U f g t)^2 =
      ∑ r ∈ T, cross U f f r * cross U g g r := by
  let A (z : ℤ × ℤ × ℤ) := f z.2.1*g (z.2.1+z.1)*(f z.2.2*g (z.2.2+z.1))
  let B (z : ℤ × ℤ × ℤ) := f z.2.1*f (z.2.1+z.1)*(g z.2.2*g (z.2.2+z.1))
  let swap (z : ℤ × ℤ × ℤ) := (z.2.2-z.2.1,z.2.1,z.2.1+z.1)
  let J := T ×ˢ (U ×ˢ U)
  have sw (z) : swap (swap z)=z := by simp [swap]
  have e (z) : A z=B (swap z) := by
    obtain ⟨t,i,j⟩ := z
    simp only [A,B,swap,add_sub_cancel]
    rw [show i+t+(j-i)=j+t by ring]
    ring
  have move (z : ℤ × ℤ × ℤ) (hz : z∈J) (x : z.2.1+z.1∈U) : swap z∈J := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_product.mp hz).2
    exact mem_product.mpr ⟨cover (mem_diffs hi hj),mem_product.mpr ⟨hi,x⟩⟩
  have eq : ∑ z∈J, A z = ∑ z∈J, B z := by
    apply sum_bij_ne_zero (fun z _ _ => swap z)
    · intro z hz hn
      apply move z hz
      exact hg _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    · intro z _ _ w _ _ a
      exact (sw z).symm.trans ((congrArg swap a).trans (sw w))
    · intro z hz hn
      have u := hf _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
      refine ⟨swap z,move z hz u,?_,sw z⟩
      rw [e,sw]
      exact hn
    exact fun z _ _ => e z
  simp_rw [cross,sq,sum_mul,mul_sum]
  simpa only [J,A,B,sum_product] using eq

theorem energy_cross (U T : Finset ℤ) {f g : ℤ → ℝ} (hf : On U f) (hg : On U g) :
    2*(∑ t ∈ T, (cross U f g t)^2) ≤
      (∑ r ∈ T ∪ diffs U, (cross U f f r)^2) +
      (∑ r ∈ T ∪ diffs U, (cross U g g r)^2) := by
  have sub : T ⊆ T ∪ diffs U := subset_union_left
  apply (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (f:=fun t => (cross U f g t)^2) (fun _ _ _ => sq_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans
  rw [exchange U _ subset_union_right hf hg,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (cross U f f i-cross U g g i)]

end Local470.Cube
#print axioms Local470.Cube.exchange

/-! ## Mixed four-point correlations -/

namespace Local470.Cube
open Finset

abbrev Seq := ℤ → ℝ
noncomputable def row (f g : Seq) (s : ℤ) : Seq := fun i => f i*g (i+s)

noncomputable def face (U : Finset ℤ) (f g a b : Seq) (s t : ℤ) :=
  cross U (row f g s) (row a b s) t

def Mixed (U : Finset ℤ) (f g a b : Seq) (B : ℝ) : Prop :=
  ∀ S T : Finset ℤ, ∑ s ∈ S, ∑ t ∈ T, (face U f g a b s t)^2 ≤ B

def Bound (U : Finset ℤ) (f : Seq) (B : ℝ) : Prop := On U f ∧ Mixed U f f f f B

variable {U : Finset ℤ} {B : ℝ} {f g a b : Seq}

lemma On.row_left (h : On U f) (g : Seq) (s : ℤ) : On U (row f g s) :=
  fun i hi => h i (left_ne_zero_of_mul hi)

lemma Mixed.flip (h : Mixed U f g a b B) : Mixed U f a g b B := by
  intro S T
  have e (i j : ℤ) : face U f a g b i j = face U f g a b j i := by
    apply sum_congr rfl
    intro x _
    unfold row
    rw [add_right_comm x j i]
    ring
  simp_rw [e]
  rw [sum_comm]
  exact h T S

lemma combine (hf : On U f) (ha : On U a)
    (fg : Mixed U f g f g B) (ab : Mixed U a b a b B) : Mixed U f g a b B := by
  intro S T
  have z := sum_le_sum (s:=S) (fun s _ =>
    energy_cross U T (hf.row_left g s) (ha.row_left b s))
  rw [← mul_sum,sum_add_distrib] at z
  have r := z.trans (add_le_add (fg S (T ∪ diffs U)) (ab S (T ∪ diffs U)))
  rw [← two_mul] at r
  exact le_of_mul_le_mul_left r (by norm_num)

/-- A bound for the four individual energies controls all mixed faces.
The two applications of the exchange identity do not lose any constants. -/
theorem mixed (hf : Bound U f B) (hg : Bound U g B)
    (ha : Bound U a B) (hb : Bound U b B) : Mixed U f g a b B :=
  combine hf.1 ha.1 (combine hf.1 hg.1 hf.2 hg.2).flip
    (combine ha.1 hb.1 ha.2 hb.2).flip

noncomputable def avg {α : Type} (V : Finset α) (F : α → Seq) : Seq :=
  fun x => (∑ i ∈ V, F i x)/(V.card:ℝ)

lemma average_face {α : Type} {V : Finset α} (pos : V.Nonempty)
    {F : α → ℤ → ℤ → ℝ} (S T : Finset ℤ)
    (all : ∀ i∈V, ∑ s ∈ S, ∑ t ∈ T, (F i s t)^2 ≤ B) :
    ∑ s ∈ S, ∑ t ∈ T, ((∑ i ∈ V, F i s t)/(V.card:ℝ))^2 ≤ B := by
  have p : 0<(V.card:ℝ) := by exact_mod_cast card_pos.mpr pos
  have e (s t : ℤ) : ((∑ i ∈ V, F i s t)/(V.card:ℝ))^2 ≤
      (∑ i ∈ V, (F i s t)^2)/(V.card:ℝ) := by
    have cs := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (fun i => F i s t)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
    rw [div_pow,sq (V.card:ℝ),← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ p).mpr
      (by rw [mul_comm]; exact cs)) p.le
  apply (sum_le_sum (fun s _ => sum_le_sum (fun t _ => e s t))).trans
  simp_rw [← sum_div]
  rw [div_le_iff₀ p,mul_comm,← nsmul_eq_mul,← sum_const]
  conv_lhs =>
    arg 2
    ext s
    rw [sum_comm]
  rw [sum_comm]
  exact sum_le_sum all

lemma avg_first {α : Type} {V : Finset α} (pos : V.Nonempty)
    {F : α → Seq} (all : ∀ i∈V, Mixed U (F i) g a b B) :
    Mixed U (avg V F) g a b B := by
  intro S T
  have e (s t : ℤ) : face U (avg V F) g a b s t =
      (∑ i ∈ V, face U (F i) g a b s t)/(V.card:ℝ) := by
    unfold face cross row avg
    rw [sum_comm (s:=V)]
    simp_rw [div_mul_eq_mul_div,sum_mul,← sum_div]
  simp_rw [e]
  exact average_face pos (F:=fun i => face U (F i) g a b) S T (fun i h => all i h S T)

end Local470.Cube
#print axioms Local470.Cube.mixed

/-! ## Contraction under averaging and translation -/

namespace Local470.Cube
open Finset

variable {U : Finset ℤ} {B : ℝ} {f g a b : Seq}

lemma avg_second {α : Type} {V : Finset α} (pos : V.Nonempty)
    {F : α → Seq} (all : ∀ i∈V, Mixed U f (F i) a b B) :
    Mixed U f (avg V F) a b B := by
  intro S T
  have e (s t : ℤ) : face U f (avg V F) a b s t =
      (∑ i ∈ V, face U f (F i) a b s t)/(V.card:ℝ) := by
    unfold face cross row avg
    rw [sum_comm (s:=V)]
    simp_rw [← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul,← sum_div]
  simp_rw [e]
  exact average_face pos (F:=fun i => face U f (F i) a b) S T (fun i h => all i h S T)

lemma avg_third {α : Type} {V : Finset α} (pos : V.Nonempty)
    {F : α → Seq} (all : ∀ i∈V, Mixed U f g (F i) b B) :
    Mixed U f g (avg V F) b B := by
  intro S T
  have e (s t : ℤ) : face U f g (avg V F) b s t =
      (∑ i ∈ V, face U f g (F i) b s t)/(V.card:ℝ) := by
    unfold face cross row avg
    rw [sum_comm (s:=V)]
    simp_rw [div_mul_eq_mul_div,← mul_div_assoc,sum_mul,mul_sum,← sum_div]
  simp_rw [e]
  exact average_face pos (F:=fun i => face U f g (F i) b) S T (fun i h => all i h S T)

lemma avg_fourth {α : Type} {V : Finset α} (pos : V.Nonempty)
    {F : α → Seq} (all : ∀ i∈V, Mixed U f g a (F i) B) :
    Mixed U f g a (avg V F) B := by
  intro S T
  have e (s t : ℤ) : face U f g a (avg V F) s t =
      (∑ i ∈ V, face U f g a (F i) s t)/(V.card:ℝ) := by
    unfold face cross row avg
    rw [sum_comm (s:=V)]
    simp_rw [← mul_div_assoc,mul_sum,← sum_div]
  simp_rw [e]
  exact average_face pos (F:=fun i => face U f g a (F i)) S T (fun i h => all i h S T)

/-- Convolution with a finite probability average of translates contracts
the eighth power of the third Gowers norm. -/
theorem avg_bound {α : Type} {V : Finset α} (pos : V.Nonempty)
    {F : α → Seq} (all : ∀ i∈V, Bound U (F i) B) :
    Bound U (avg V F) B := by
  constructor
  · intro j nz
    by_contra miss
    have e (i : α) (hi : i∈V) : F i j=0 := by
      by_contra ne
      exact miss ((all i hi).1 j ne)
    exact nz (by rw [avg,sum_eq_zero e,zero_div])
  apply avg_first pos
  intro i hi
  apply avg_second pos
  intro j hj
  apply avg_third pos
  intro k hk
  apply avg_fourth pos
  intro l hl
  exact mixed (all i hi) (all j hj) (all k hk) (all l hl)

noncomputable def corr (f : Seq) (s t : ℤ) :=
  ∑ᶠ i : ℤ, f i*f (i+s)*(f (i+t)*f (i+t+s))

def Energy (f : Seq) (B : ℝ) :=
  ∀ S T : Finset ℤ, ∑ s ∈ S, ∑ t ∈ T, (corr f s t)^2 ≤ B

lemma identify (hf : On U f) (s t : ℤ) : corr f s t = face U f f f f s t := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact hf i (left_ne_zero_of_mul (left_ne_zero_of_mul hi))

lemma to_bound (hf : On U f) (h : Energy f B) : Bound U f B := by
  refine ⟨hf,fun S T => ?_⟩
  simpa only [identify hf] using h S T

lemma to_energy (h : Bound U f B) : Energy f B := by
  intro S T
  simp_rw [identify h.1]
  exact h.2 S T

noncomputable def shift (f : Seq) (d : ℤ) : Seq := fun i => f (i+d)

lemma shift_energy (h : Energy f B) (d : ℤ) : Energy (shift f d) B := by
  have e (s t : ℤ) : corr (shift f d) s t = corr f s t := by
    unfold corr shift
    have z := finsum_comp_equiv (Equiv.addRight d)
      (f:=fun i => f i*f (i+s)*(f (i+t)*f (i+t+s)))
    simp only [Equiv.coe_addRight] at z
    apply Eq.trans _ z
    apply finsum_congr
    intro i
    rw [add_right_comm i s d,add_right_comm i t d,
        show i+t+s+d=i+d+t+s by omega]
  intro S T
  simp_rw [e]
  exact h S T

end Local470.Cube
#print axioms Local470.Cube.avg_bound

/-! ## Perturbation and conversion to ThirdEnergy -/

namespace Local470.Cube
open Finset Smooth Bilinear

variable {U : Finset ℤ} {B : ℝ} {f g : Seq}

lemma add (hf : Bound U f B) (hg : Bound U g B) :
    Bound U (fun x => f x+g x) (256*B) := by
  let G (i : ℕ) := if i=0 then f else g
  have yes (i : ℕ) (_ : i∈range 2) : Bound U (G i) B := by unfold G; split_ifs <;> assumption
  have a := avg_bound (show (range 2).Nonempty from ⟨0,by simp⟩) yes
  let H := avg (range 2) G
  have e (i : ℤ) : f i+g i=2*H i := by
    simp [H,avg,G,sum_range_succ]
    ring
  refine ⟨?_,?_⟩
  · intro i ne
    apply a.1
    intro z
    exact ne ((e i).trans (by rw [show H i=0 from z,mul_zero]))
  have z (s t : ℤ) :
      face U (fun x => f x+g x) (fun x => f x+g x) (fun x => f x+g x) (fun x => f x+g x)
        s t = 16*face U H H H H s t := by
    unfold face cross row
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [e]
    ring
  intro S T
  simp_rw [z,mul_pow,← mul_sum]
  rw [show (16:ℝ)^2=256 by norm_num]
  exact mul_le_mul_of_nonneg_left (a.2 S T) (by norm_num : (0:ℝ)≤256)

lemma no_face {s t : ℤ} (hf : On U f) (ne : face U f f f f s t ≠ 0) :
    s∈diffs U ∧ t∈diffs U := by
  obtain ⟨i,hi,nn⟩ := exists_ne_zero_of_sum_ne_zero ne
  have a := hf _ (right_ne_zero_of_mul (left_ne_zero_of_mul nn))
  have b := hf _ (left_ne_zero_of_mul (right_ne_zero_of_mul nn))
  simpa using And.intro (mem_diffs hi a) (mem_diffs hi b)

/-- A perturbation is estimated by its total absolute mass and its
pointwise bound. The factor |diffs U|² counts the possible shifts. -/
lemma perturb {S L : ℝ} (hf : On U f) (sp : 0≤S) (sup : ∀ i, |f i|≤S)
    (l : ∑ i ∈ U, |f i| ≤ L) :
    Bound U f (((diffs U).card:ℝ)^2 * (L*S^3)^2) := by
  refine ⟨hf,fun I J => ?_⟩
  have square (s t : ℤ) : face U f f f f s t ^2 ≤ (L*S^3)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right l (by positivity : 0≤S^3))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    unfold row
    rw [abs_mul,abs_mul,abs_mul,show S^3=S*(S*S) by ring,← mul_assoc |f i|]
    gcongr <;> apply sup
  rw [← sum_product']
  let T := diffs U ×ˢ diffs U
  let A := (I ×ˢ J) ∩ T
  have e : ∑ z∈A, (face U f f f f z.1 z.2)^2 =
      ∑ z∈I ×ˢ J, (face U f f f f z.1 z.2)^2 := by
    apply sum_subset inter_subset_left
    intro z hz h
    have a : face U f f f f z.1 z.2=0 := by
      by_contra ne
      exact h (mem_inter.mpr ⟨hz,mem_product.mpr (no_face hf ne)⟩)
    rw [a,zero_pow (by decide : 2≠0)]
  rw [← e]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (show A⊆T from inter_subset_right)
    (fun _ _ _ => sq_nonneg _))
  apply (sum_le_card_nsmul _ _ _ (fun z _ => square z.1 z.2)).trans_eq
  rw [nsmul_eq_mul,show T=diffs U ×ˢ diffs U from rfl,card_product,Nat.cast_mul,← sq]

lemma to_prime {n : ℕ} {P : ℝ} (h : Energy (fun i => weight n i) ((D n:ℝ)^4/P^5)) :
    ThirdEnergy n P := by
  intro I
  have e (s t : ℤ) : Block.correlation (weight n) s t = corr (fun i => weight n i) s t := by
    unfold Block.correlation Block.shifted Block.corner corr
    apply finsum_congr
    intro i
    push_cast
    rw [add_right_comm (i:ℝ) (t:ℝ) (s:ℝ)]
  simp_rw [e]
  have sub : I ⊆ I.image Prod.fst ×ˢ I.image Prod.snd :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_product]
  exact h _ _

end Local470.Cube
#print axioms Local470.Cube.perturb

/-! ## The exact triangular convolution on the integers -/

namespace Local470.Cube
open Finset Wide470 Smooth Bilinear

noncomputable def interval (n : ℕ) := Ico ((X n:ℤ)-D n) ((X n:ℤ)+D n)
noncomputable def base (n : ℕ) (i : ℤ) := centered (X n) (D n) i.toNat
noncomputable def boxsum (h : ℕ) (f : Seq) (i : ℤ) :=
  ∑ r ∈ range h, f (i+r)
noncomputable def smooth (h : ℕ) (f : Seq) :=
  avg (range h ×ˢ range h) (fun z => shift f ((z.2:ℤ)-z.1))

lemma smooth_eq (f : Seq) (h : ℕ) (i : ℤ) :
    smooth h f i = (∑ j ∈ range h, boxsum h f (i-j))/(h:ℝ)^2 := by
  simp only [smooth,avg,shift,boxsum,sum_product,card_product,card_range,Nat.cast_mul,sq]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [show i+((k:ℤ)-j)=i-j+k by omega]

lemma base_on {n : ℕ} (a : 5≤n) : On (interval n) (base n) := by
  intro i hi
  have pos := Cut.high a
  have h : i.toNat ∈ region (X n) (D n) := by
    by_contra miss
    exact hi (by simp [base,centered,miss])
  rw [region,mem_Ico] at h
  rw [interval,mem_Ico]
  omega

lemma base_box (n j : ℕ) :
    boxsum (side n) (base n) j = error (X n) (D n) (side n) j := by
  rw [error,box,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp only [boxsum,base,← Int.natCast_add,Int.toNat_natCast]

/-- At every integer, including both ends of the interval, the interpolated
adjoint weight equals convolution by the normalized triangular kernel. -/
theorem weight_eq {n : ℕ} (a : 5≤n) (i : ℤ) :
    weight n i = smooth (side n) (base n) i := by
  rw [weight,W,at_int,weights,smooth_eq]
  congr 1
  have h := (Linear.support_band a).1
  apply sum_bij_ne_zero (fun (j : ℕ) _ _ => (i-j).toNat)
  · intro j hj _
    have g := (mem_filter.mp hj).2
    exact mem_range.mpr (by omega)
  · intro j hj _ k hk _ e
    have l := (mem_filter.mp hj).2
    have r := (mem_filter.mp hk).2
    omega
  · intro k hk ne
    obtain ⟨r,hr,nz⟩ := exists_ne_zero_of_sum_ne_zero ne
    have d := base_on a _ nz
    rw [interval,mem_Ico] at d
    rw [mem_range] at hk hr
    have pos : 0 ≤ i-k := by omega
    refine ⟨(i-k).toNat,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,?_,by omega⟩
    rw [← base_box,Int.toNat_of_nonneg pos]
    exact ne
  intro j hj _
  have g := (mem_filter.mp hj).2
  rw [show i-((i-j).toNat:ℤ)=j by omega,base_box]

theorem smooth_bound {n : ℕ} {f : Seq} {B : ℝ}
    (supp : On (interval n) f) (energy : Energy f B) :
    Bound (Mean.band n) (smooth (side n) f) B := by
  have p : 0<side n := by unfold side Fold470.H; positivity
  have h : (range (side n) ×ˢ range (side n)).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr p,mem_range.mpr p⟩⟩
  apply avg_bound h
  intro z hz
  obtain ⟨l,r⟩ := mem_product.mp hz
  rw [mem_range] at l r
  apply to_bound _ (shift_energy energy _)
  intro i hi
  have hit := supp _ hi
  rw [interval,mem_Ico] at hit
  rw [Mean.band,mem_Ico]
  omega

end Local470.Cube
#print axioms Local470.Cube.weight_eq
#print axioms Local470.Cube.smooth_bound

/-! ## Interior box errors and the two boundary strips -/

namespace Local470.Cube
open Finset Smooth Bilinear Filter

noncomputable def core (n : ℕ) := Ico ((X n:ℤ)-D n+side n) ((X n:ℤ)+D n-side n)

def Calibrated (n : ℕ) (g : Seq) : Prop :=
  (∀ i, |g i| ≤ (n:ℝ)^8200) ∧
  ∀ i : ℤ, (∀ j ∈ range (side n), i+j∈interval n) →
    |boxsum (side n) g i| ≤ (side n:ℝ)/(n:ℝ)^30000

lemma smoothed_point {h : ℕ} (p : 0<h) {g : Seq} {x : ℤ} {B : ℝ}
    (b : ∀ i∈range h, |boxsum h g (x-i)|≤(h:ℝ)*B) : |smooth h g x|≤B := by
  rw [smooth_eq,abs_div,abs_of_pos (by positivity : 0<(h:ℝ)^2)]
  have l := Rotation.abs_sum_bound _ _ b
  rw [card_range] at l
  exact (div_le_div_of_nonneg_right l (sq_nonneg _)).trans_eq (by field_simp)

lemma smoothed_sup {n : ℕ} {g : Seq} (h : Calibrated n g) (x : ℤ) :
    |smooth (side n) g x| ≤ (n:ℝ)^8200 := by
  apply smoothed_point (by unfold side Fold470.H; positivity)
  intro k _
  unfold boxsum
  simpa only [card_range] using Rotation.abs_sum_bound (range (side n))
    (fun j => g (x-k+j)) (fun _ _ => h.1 _)

lemma smoothed_core {n : ℕ} {g : Seq} (h : Calibrated n g) (x : ℤ) (hx : x∈core n) :
    |smooth (side n) g x| ≤ 1/(n:ℝ)^30000 := by
  apply smoothed_point (by unfold side Fold470.H; positivity)
  intro k hk
  rw [mul_one_div]
  apply h.2
  intro j hj
  rw [core,mem_Ico] at hx
  rw [mem_range] at hk hj
  rw [interval,mem_Ico]
  omega

lemma strip_size {n : ℕ} (a : 5≤n) :
    (core n).card≤2*D n ∧ (Mean.band n \ core n).card ≤ 4*side n ∧ core n ⊆ Mean.band n := by
  have g : core n ⊆ Mean.band n := by
    intro i hi
    rw [core,mem_Ico] at hi
    rw [Mean.band,mem_Ico]
    omega
  have b := (Mean.scale_basic a).2.2
  rw [card_sdiff_of_subset g]
  refine ⟨?_,?_,g⟩
  · rw [core,Int.card_Ico]
    omega
  rw [core,Mean.band,Int.card_Ico,Int.card_Ico]
  omega

lemma large_width : ∀ᶠ n in atTop, (side n:ℝ)*(n:ℝ)^38200 ≤ D n := by
  have z := tendsto_pow_const_div_const_pow_of_one_lt 38200 (show (1:ℝ)<2 by norm_num)
  filter_upwards [z.eventually_lt_const zero_lt_one,eventually_ge_atTop 5] with n small age
  have w : (n:ℝ)^38200 ≤ 2^n := ((div_lt_one (by positivity : 0<(2:ℝ)^n)).mp small).le
  have exp := Gain.large age
  have l : side n*2^n ≤ D n := by
    have := third_bounds n
    rw [Gain.exact_D age]
    unfold side Fold470.H m
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans (by exact_mod_cast l)

lemma smoothed_mass {n : ℕ} (a : 5≤n) (sz : (side n:ℝ)*(n:ℝ)^38200≤D n)
    {g : Seq} (h : Calibrated n g) :
    ∑ i ∈ Mean.band n, |smooth (side n) g i| ≤ 6*(D n:ℝ)/(n:ℝ)^30000 := by
  obtain ⟨lo,hi,sub⟩ := strip_size a
  have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have e := sum_le_card_nsmul _ _ _ (smoothed_core h)
  have f := sum_le_card_nsmul (Mean.band n \ core n) (fun i => |smooth (side n) g i|)
    _ (fun i _ => smoothed_sup h i)
  rw [nsmul_eq_mul] at f e
  rw [← sum_sdiff sub]
  apply (add_le_add f e).trans
  apply le_trans (b:=4*(side n:ℝ)*(n:ℝ)^8200 + 2*(D n:ℝ)*(1/(n:ℝ)^30000))
  · exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast lo) (by positivity))
  field_simp
  linarith only [sz]

lemma diff_count {n : ℕ} (a : 5≤n) :
    ((diffs (Mean.band n)).card:ℝ) ≤ 9*(D n:ℝ) := by
  obtain ⟨d,_,h⟩ := Mean.scale_basic a
  have sub : diffs (Mean.band n) ⊆ Mean.shifts n := by
    intro z hz
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_image.mp hz
    simp only [mem_product,Mean.band,Mean.shifts,mem_Ico,mem_Icc] at mem ⊢
    omega
  have c : (Mean.shifts n).card ≤ 9*D n := by rw [Mean.shifts,Int.card_Icc]; omega
  exact_mod_cast (card_le_card sub).trans c

end Local470.Cube
#print axioms Local470.Cube.smoothed_mass

/-! ## A sufficient estimate on unaveraged weights -/

namespace Local470.Cube
open Finset Smooth Bilinear Filter

/-- An estimate on the unaveraged prime function with a model removed.
The discrepancy between the model and 1 is controlled by a pointwise
bound and by its mean on every box of length h in the original interval. -/
def RawInput (n : ℕ) : Prop :=
  ∃ f : Seq, On (interval n) f ∧ Energy f ((D n:ℝ)^4/(n:ℝ)^1600) ∧
    Calibrated n (fun i => base n i - f i)

lemma smooth_sub (n : ℕ) (f g : Seq) (i : ℤ) :
    smooth n (fun j => f j - g j) i = smooth n f i - smooth n g i := by
  simp only [smooth,avg,shift,sum_sub_distrib,sub_div]

lemma cost {n : ℕ} (a : 1000≤n) :
    (9*(D n:ℝ))^2*(6*D n/(n:ℝ)^30000*((n:ℝ)^8200)^3)^2 ≤ (D n:ℝ)^4/(n:ℝ)^1600 := by
  have l : (1000:ℝ)≤n := by exact_mod_cast a
  have p : 0<(n:ℝ) := by linarith
  have large := pow_le_pow_right₀ (show (1:ℝ)≤n by linarith) (by decide : 2≤9200)
  have h : (2916:ℝ)≤(n:ℝ)^9200 := le_trans (by nlinarith) large
  have dp : 0<(D n:ℝ) := by exact_mod_cast (Mean.scale_basic (n:=n) (by omega)).1
  field_simp
  first | exact h | linarith only [h]

lemma factor_loss {n : ℕ} (a : 1000≤n) :
    256*((D n:ℝ)^4/(n:ℝ)^1600) ≤ (D n:ℝ)^4/Gain.P n^5 := by
  have l : (1000:ℝ)≤n := by exact_mod_cast a
  have p : 0<(n:ℝ) := by linarith
  have h : (256:ℝ)≤(n:ℝ)^100 := (show (256:ℝ)≤n by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  have dp : 0<(D n:ℝ) := by exact_mod_cast (Mean.scale_basic (n:=n) (by omega)).1
  unfold Gain.P
  field_simp
  exact h

theorem transfer : ∀ᶠ n in atTop, RawInput n → ThirdEnergy n (Gain.P n) := by
  filter_upwards [large_width,eventually_ge_atTop 1000] with n sz big
  rintro ⟨f,hf,raw,cal⟩
  have age : 5≤n := by omega
  let g := smooth (side n) (fun i => base n i - f i)
  let F := smooth (side n) f
  have eq (i : ℤ) : g i = weight n i - F i := by
    unfold g F
    rw [smooth_sub,weight_eq age]
  have good : Bound (Mean.band n) F ((D n:ℝ)^4/(n:ℝ)^1600) := smooth_bound hf raw
  have supp : On (Mean.band n) g := by
    intro i ne
    by_contra miss
    have e : weight n i=0 := Classical.byContradiction (fun he => miss (Mean.inside n _ he))
    have z : F i=0 := Classical.byContradiction (fun he => miss (good.1 _ he))
    exact ne (by rw [eq,e,z,sub_zero])
  have err : Bound (Mean.band n) g ((D n:ℝ)^4/(n:ℝ)^1600) := by
    have b := perturb supp (by positivity : 0≤(n:ℝ)^8200) (smoothed_sup cal)
      (smoothed_mass age sz cal)
    refine ⟨supp,fun S T => ?_⟩
    apply (b.2 S T).trans
    apply le_trans _ (cost big)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (diff_count age) 2)
      (sq_nonneg _)
  have e : (fun i : ℤ => weight n i) = (fun i => F i+g i) := by
    funext i
    rw [eq,add_sub_cancel]
  apply to_prime
  rw [e]
  exact fun S T => (to_energy (add good err) S T).trans (factor_loss big)

theorem infinite (often : ∃ᶠ n in atTop, RawInput n) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  apply Gain.infinite
  exact (often.and_eventually transfer).mono (fun _ z => z.2 z.1)

end Local470.Cube
#print axioms Local470.Cube.transfer
#print axioms Local470.Cube.infinite
