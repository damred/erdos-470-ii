/-
Erdős 470(ii). Quadratic phases in finite Fourier sums.
Lean and Mathlib v4.33.1. SPDX-License-Identifier: Apache-2.0

These finite lemmas do not assume any estimate on primes. The goal is
to avoid importing the complete U³ estimate by retaining the signs in
the rectangle sum. The role of quadratic phases in the product grid
is inspired by grp06/erdos-470, primitive/primitive.tex, sections 7–8.
Here the treatment uses discrete Fourier inversion and a pair of integer
differences. The analytic input in Erdos470Paper is still external.
-/
import Erdos470Energy

/-! ## Centered frequencies and the geometric sum -/

namespace Local470.Mode
open Finset
open scoped ComplexConjugate Real

noncomputable def e (x : ℝ) : ℂ := Complex.exp (↑(2*π*x) * Complex.I)
@[simp] lemma norm_e (x : ℝ) : ‖e x‖=1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma e_zero : e 0 = 1 := by simp [e]
lemma e_add (x y : ℝ) : e (x+y)=e x * e y := by
  simp only [e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
@[simp] lemma e_int (i : ℤ) : e i = 1 := by
  unfold e
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I i using 2
  ring
lemma e_conj (x : ℝ) : conj (e x)=e (-x) := by
  simp [e,← Complex.exp_conj, map_ofNat]
lemma e_pow (x : ℝ) (i : ℕ) : e (x*i) = e x ^ i := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma sin_small {v : ℝ} (hv : 0≤v) (up : v≤1) : v/2 ≤ Real.sin v := by
  have hi := (abs_le.mp (Real.sin_bound (by rw [abs_of_nonneg hv]; exact up))).1
  rw [abs_of_nonneg hv] at hi
  linarith only [hi,pow_le_of_le_one hv up (by decide : 3≠0),
    pow_le_of_le_one hv up (by decide : 5≠0),hv]

lemma sin_unit {v : ℝ} (hv : 0≤v) (up : v≤1) :
    min v (1-v) ≤ Real.sin (π*v) := by
  have small (u : ℝ) (l : 0≤u) (r : u≤1/2) : u ≤ Real.sin (π*u) := by
    have d := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ 2*u by linarith [Real.pi_pos])
      (show π*u ≤ π/2 by nlinarith [Real.pi_pos])
      (show 2*u ≤ π*u from mul_le_mul_of_nonneg_right Real.two_le_pi l)
    linarith only [d,sin_small (show 0≤2*u by linarith) (by linarith)]
  rcases le_total v (1-v) with lo|hi
  · exact (min_le_left _ _).trans (small v hv (by linarith))
  have g := small (1-v) (by linarith) (by linarith)
  rw [mul_sub,mul_one,Real.sin_pi_sub] at g
  exact (min_le_right _ _).trans g


lemma chord {x : ℝ} (h : |x| ≤ 1/2) : 2*|x| ≤ ‖e x-1‖ := by
  have sm : |x| ≤ Real.sin (π*|x|) := by
    simpa only [min_eq_left (show |x|≤1-|x| by linarith)] using
      sin_unit (abs_nonneg x) (show |x|≤1 by linarith)
  have eq : ‖e x - 1‖^2 = (2*Real.sin (π*|x|))^2 := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,norm_e,
      map_one,map_one,mul_one,e,Complex.exp_ofReal_mul_I_re,
      mul_assoc,Real.cos_two_mul']
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      nlinarith only [Real.sin_sq_add_cos_sq (π*x)]
    rw [abs_of_nonpos hx,mul_neg,Real.sin_neg]
    nlinarith only [Real.sin_sq_add_cos_sq (π*x)]
  nlinarith only [eq,norm_nonneg (e x-1),sm,abs_nonneg x]

lemma lipschitz (x : ℝ) : ‖e x-1‖ ≤ 16*|x| := by
  have le : ‖(↑(2*π*x):ℂ)*Complex.I‖ ≤ 8*|x| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0<2*π)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)
  by_cases sm : 8*|x|≤1
  · exact (Complex.norm_exp_sub_one_le (le.trans sm)).trans (by linarith)
  exact (norm_sub_le _ _).trans (by rw [norm_e,norm_one]; linarith)

noncomputable def nearInt (x : ℝ) : ℤ := ⌊x+1/2⌋
lemma close (x : ℝ) : |x-nearInt x|≤1/2 := by
  unfold nearInt
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

lemma geometric (x : ℝ) (N : ℕ) :
    |x-nearInt x| * ‖∑ j ∈ range N, e (x*j)‖ ≤ 1 := by
  have low := chord (close x)
  rw [sub_eq_add_neg,e_add,← Int.cast_neg,e_int,mul_one,Int.cast_neg] at low
  have g := congrArg norm (geom_sum_mul (e x) N)
  rw [norm_mul] at g
  have hi := norm_sub_le (e x^N) 1
  rw [norm_pow,norm_e,one_pow,norm_one] at hi
  simp_rw [e_pow,sub_eq_add_neg]
  nlinarith only [mul_le_mul_of_nonneg_left low (norm_nonneg (∑ j ∈ range N, e x ^ j)),g,hi]

noncomputable def freq (N u : ℕ) : ℝ := (u : ℝ)/N-nearInt ((u : ℝ)/N)
lemma eval (N u : ℕ) (j : ℤ) : e (freq N u * j) = e ((j:ℝ)/N)^u := by
  rw [← e_pow,freq,sub_mul,sub_eq_add_neg,e_add,← Int.cast_mul,← Int.cast_neg,e_int,mul_one]
  congr 1
  ring

theorem orth {N : ℕ} (j : ℤ) (small : |j| < N) :
    ∑ u ∈ range N, e (freq N u * j) = if j=0 then (N:ℂ) else 0 := by
  have p : 0 < (N:ℤ) := (abs_nonneg j).trans_lt small
  have pr : 0 < (N:ℝ) := by exact_mod_cast p
  by_cases eq : j=0
  · simp [eq]
  have no : e ((j:ℝ)/N) - 1 ≠ 0 := by
    intro unit
    have low := chord (close ((j:ℝ)/N))
    rw [sub_eq_add_neg,e_add,← Int.cast_neg,e_int,mul_one,unit,norm_zero,Int.cast_neg] at low
    have z : (j:ℝ)/N = nearInt ((j:ℝ)/N) := by
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      rw [sub_eq_add_neg]
      linarith
    have lt : |(j:ℝ)/N| < 1 := by
      rw [abs_div,abs_of_pos pr,div_lt_one pr]
      exact_mod_cast small
    rw [z,← Int.cast_abs] at lt
    have a := Int.abs_lt_one_iff.mp (show |nearInt ((j:ℝ)/N)|<1 by exact_mod_cast lt)
    rw [a,Int.cast_zero,div_eq_zero_iff] at z
    exact eq (by exact_mod_cast z.resolve_right pr.ne')
  simp_rw [eval,if_neg eq]
  have g := geom_sum_mul (e ((j:ℝ)/N)) N
  rw [← e_pow,div_mul_cancel₀ _ pr.ne',e_int,sub_self] at g
  exact (mul_eq_zero.mp g).resolve_right no

end Local470.Mode

/-! ## Fourier inversion without wraparound -/

namespace Local470.Mode
open Finset
open scoped ComplexConjugate

abbrev Signal := ℤ → ℂ
noncomputable def ft (T : Finset ℤ) (f : Signal) (θ : ℝ) :=
  ∑ i ∈ T, f i * e (θ*i)
def Within (T : Finset ℤ) (f : Signal) : Prop := ∀ i, i ∉ T → f i = 0

lemma kernel {T : Finset ℤ} {N : ℕ} (f g : Signal) (supp : Within T g)
    (t : ℤ) (short : ∀ i∈T, ∀ j∈T, |i+t-j| < N) :
    ∑ u ∈ range N, ft T f (freq N u) * conj (ft T g (freq N u)) * e (freq N u*t)
      = N * ∑ i∈T, f i * conj (g (i+t)) := by
  simp only [ft,map_sum,map_mul,e_conj,sum_mul,mul_sum]
  rw [sum_congr rfl (fun u (_ : u∈range N) => sum_comm (s:=T) (t:=T) (f:=fun i j => f j * e (freq N u*j) * (conj (g i)*e (-(freq N u*i))) * e (freq N u*t))),sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have term (j : ℤ) (u : ℕ) :
      f i * e (freq N u*i) * (conj (g j)*e (-(freq N u*j))) * e (freq N u*t) =
      (f i*conj (g j)) * e (freq N u * ((i+t-j:ℤ):ℝ)) := by
    push_cast
    rw [show freq N u*(i+t-(j:ℝ))=freq N u*i + -(freq N u*j) + freq N u*t by ring,
      e_add,e_add]
    ring
  simp_rw [term,← mul_sum]
  have each (j : ℤ) (hj : j∈T) := orth (i+t-j) (short i hi j hj)
  rw [sum_congr rfl (fun j hj => congrArg (fun z => f i*conj (g j)*z) (each j hj))]
  simp only [sub_eq_zero,mul_ite,mul_zero,sum_ite_eq]
  split
  · ring
  next miss => simp [supp _ miss]

lemma corr {T : Finset ℤ} {N : ℕ} {f : Signal} (supp : Within T f)
    (t : ℤ) (short : ∀ i∈T, ∀ j∈T, |i+t-j| < N) :
    ∑ u ∈ range N, (‖ft T f (freq N u)‖^2:ℝ) * e (freq N u*t)
      = N * ∑ i∈T, f i * conj (f (i+t)) := by
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using kernel f f supp t short

lemma parseval {T : Finset ℤ} {N : ℕ} {f : Signal} (supp : Within T f)
    (short : ∀ i∈T, ∀ j∈T, |i-j| < N) :
    ∑ u ∈ range N, ‖ft T f (freq N u)‖^2 = (N:ℝ) * ∑ i∈T, ‖f i‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Int.cast_zero,mul_zero,e_zero,mul_one,add_zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    Complex.ofReal_pow] using corr (N:=N) supp 0 (by simpa)

end Local470.Mode

/-! ## Duality for signed correlations -/

namespace Local470.Mode
open Finset
open scoped ComplexConjugate

/-- Duality estimate with the phase of each correlation chosen independently. -/
lemma dual {T S : Finset ℤ} {N : ℕ} {f g : Signal} (sf : Within T f) (sg : Within T g)
    (short : ∀ i∈T, ∀ j∈T, |i-j| < N)
    (ok : ∀ t∈S, ∀ i∈T, ∀ j∈T, |i+t-j| < N)
    (width : ∀ t∈S, ∀ s∈S, |t-s| < N)
    {A : ℝ} (power : ∀ θ : ℝ, ‖ft T g θ‖ ≤ A) (pos : 0<N) :
    ∑ t∈S, ‖∑ i∈T, f i * conj (g (i+t))‖ ≤ A * ((∑ i∈T, ‖f i‖^2) + S.card) := by
  let H (u : ℕ) := ft T f (freq N u) * conj (ft T g (freq N u))
  let a (t : ℤ) := ∑ i∈T, f i * conj (g (i+t))
  let b (t : ℤ) := if t∈S then conj (a t)/(‖a t‖:ℂ) else 0
  have within : Within S b := fun i m => if_neg m
  have unit (t : ℤ) (ht : t∈S) : a t * b t = (‖a t‖:ℂ) := by
    rw [show b t=conj (a t)/(‖a t‖:ℂ) from if_pos ht,← mul_div_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,mul_self_div_self]
  have mass : ∑ t∈S, ‖b t‖^2 ≤ (S.card:ℝ) := by
    apply le_trans _ (show (∑ _t∈S, (1:ℝ)) ≤ S.card by simp)
    apply sum_le_sum
    intro t ht
    rw [show b t=conj (a t)/(‖a t‖:ℂ) from if_pos ht,norm_div,RCLike.norm_conj,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    by_cases z : ‖a t‖=0
    · simp [z]
    simp [z]
  have eq : ∑ u ∈ range N, H u * ft S b (freq N u) =
      (N:ℂ) * ∑ t∈S, (‖a t‖:ℂ) := by
    simp only [ft,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    rw [← unit t ht,← mul_assoc,show (N:ℂ)*a t = ∑ u ∈ range N, H u * e (freq N u*t)
      from (kernel f g sg t (ok t ht)).symm,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  have ap := (norm_nonneg _).trans (power 0)
  have nn : 0≤∑ t∈S, ‖a t‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have h := norm_sum_le (range N) (fun u => H u * ft S b (freq N u))
  rw [eq,← Complex.ofReal_sum,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg nn] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0<(N:ℝ))
  apply h.trans
  apply le_trans (b:=∑ u∈range N, A*(‖ft T f (freq N u)‖^2 + ‖ft S b (freq N u)‖^2))
  · apply sum_le_sum
    intro u _
    unfold H
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (power _) (norm_nonneg _)) (norm_nonneg _))
    rw [mul_comm _ A,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ap
    nlinarith only [sq_nonneg (‖ft T f (freq N u)‖ - ‖ft S b (freq N u)‖),sq_nonneg ‖ft S b (freq N u)‖,
      sq_nonneg ‖ft T f (freq N u)‖]
  rw [← mul_sum,sum_add_distrib,parseval sf short,parseval within width,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl mass) ap) (by positivity)

end Local470.Mode

/-! ## Removing a quadratic phase -/

namespace Local470.Mode
open Finset
open scoped ComplexConjugate

noncomputable def strip (a : ℤ) (L : ℕ) := Ico a (a+L)
lemma of_strip (a : ℤ) (L : ℕ) {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ i∈strip a L, f i = ∑ j∈range L, f (a+j) := by
  symm
  apply sum_bij' (fun (i : ℕ) _ => a+i) (fun (z : ℤ) _ => (z-a).toNat)
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro j hj
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    exact mem_range.mpr (by omega)
  · intro i _
    omega
  · intro j hj
    have := (mem_Ico.mp hj).1
    omega
  exact fun _ _ => rfl

lemma strip_card (a : ℤ) (L : ℕ) : (strip a L).card=L := by
  rw [strip,Int.card_Ico]
  omega

noncomputable def sums (a : ℤ) (F : ℤ → ℂ) (j : ℕ) := ∑ x∈strip a j, F x

lemma partial_bound (a : ℤ) (L : ℕ) (F : ℤ → ℂ) (v : ℝ) :
    ‖∑ x∈strip a L, F x * e (v*x)‖ ≤
      ‖sums a F L‖ + 16*|v| * ∑ j∈range L, ‖sums a F (j+1)‖ := by
  let f (i : ℕ) := e (v*((a+(i:ℤ):ℤ):ℝ))
  have gap (i : ℕ) : ‖f (i+1)-f i‖ ≤ 16*|v| := by
    have eq : f (i+1)=f i * e v := by
      unfold f
      rw [← e_add]
      congr 1
      push_cast
      ring
    rw [eq,← mul_sub_one,norm_mul,show ‖f i‖=1 from norm_e _,one_mul]
    exact lipschitz _
  have g := sum_range_by_parts f (fun i => F (a+i)) L
  simp only [smul_eq_mul] at g
  rw [of_strip,sum_congr rfl (fun (i : ℕ) (_ : i ∈ range L) => mul_comm (F (a+i)) (f i)),g]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul,show ‖f (L-1)‖=1 from norm_e _,one_mul,sums,of_strip]
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le L 1)) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i _
  rw [norm_mul,sums,of_strip]
  exact mul_le_mul_of_nonneg_right (gap i) (norm_nonneg _)

noncomputable def chirp (w : ℤ → ℝ) (κ : ℝ) (i : ℤ) : ℂ :=
  w i * e (-κ*(i:ℝ)^2/2)
noncomputable def pair (w : ℤ → ℝ) (t : ℤ) (i : ℤ) : ℂ :=
  ↑(w i*w (i+t))
noncomputable def swept (w : ℤ → ℝ) (κ : ℝ) (t : ℤ) (i : ℤ) : ℂ :=
  pair w t i * e ((κ*t)*i)

lemma remove (w : ℤ → ℝ) (κ : ℝ) (t i : ℤ) :
    chirp w κ i * conj (chirp w κ (i+t)) =
      swept w κ t i * e (κ*(t:ℝ)^2/2) := by
  simp only [chirp,swept,pair,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,e_conj]
  rw [mul_mul_mul_comm,← e_add,mul_assoc _ (e _) (e _),← e_add]
  push_cast
  ring_nf

lemma energy {a : ℤ} {S : Finset ℤ} {w : ℤ → ℝ} {N L : ℕ} {κ B A : ℝ}
    (supp : ∀ i, i ∉ strip a L → w i = 0) (bound : ∀ i, |w i|≤B)
    (short : ∀ i∈strip a L, ∀ j∈strip a L, |i-j| < N)
    (ok : ∀ t∈S, ∀ i∈strip a L, ∀ j∈strip a L, |i+t-j| < N)
    (width : ∀ t∈S, ∀ s∈S, |t-s| < N)
    (power : ∀ θ : ℝ, ‖ft (strip a L) (chirp w κ) θ‖ ≤ A)
    (pos : 0<N) (j : ℕ) (le : j≤L) :
    ∑ t∈S, ‖sums a (swept w κ t) j‖ ≤ A*(L*B^2+S.card) := by
  let T := strip a L
  let U := strip a j
  have sub : U⊆T := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨l,by omega⟩
  let g := chirp w κ
  let f (i : ℤ) : ℂ := if i∈U then g i else 0
  have sf : Within T f := fun i m => if_neg (fun hi => m (sub hi))
  have sg : Within T g := fun i m => by simp [g,chirp,supp _ m]
  have e1 (t : ℤ) : ‖∑ i∈T, f i * conj (g (i+t))‖ = ‖sums a (swept w κ t) j‖ := by
    have eq : ∑ i∈T, f i * conj (g (i+t)) =
        sums a (swept w κ t) j * e (κ*(t:ℝ)^2/2) := by
      rw [← sum_subset sub (f:=fun i => f i * conj (g (i+t)))
        (by intro i _ m; simp [f,m]),sums,sum_mul]
      exact sum_congr rfl fun i hi => by rw [show f i=g i from if_pos hi]; exact remove _ _ _ _
    rw [eq,norm_mul,norm_e,mul_one]
  have m : ∑ i∈T, ‖f i‖^2 ≤ L*B^2 := by
    rw [← strip_card a L,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases h : i∈U
    · simpa [f,h,g,chirp,norm_e] using bound i
    simpa [f,h] using (abs_nonneg _).trans (bound i)
  have eg := dual sf sg short ok width power pos
  simp_rw [e1] at eg
  exact eg.trans (mul_le_mul_of_nonneg_left (add_le_add m le_rfl) ((norm_nonneg _).trans (power 0)))

end Local470.Mode

/-! ## Uniform estimates on frequency strips -/

namespace Local470.Mode
open Finset
open scoped ComplexConjugate

/-- An upper envelope on an entire strip of frequencies. The displacement
from κt may be chosen separately for every shift t. -/
noncomputable def envelope (a : ℤ) (L : ℕ) (w : ℤ → ℝ) (κ R : ℝ) (t : ℤ) :=
  ‖sums a (swept w κ t) L‖ + 16*R * ∑ j∈range L, ‖sums a (swept w κ t) (j+1)‖

lemma envelope_nonneg (a : ℤ) (L : ℕ) (w : ℤ → ℝ) (κ : ℝ) {R : ℝ} (p : 0≤R) (t : ℤ) :
    0 ≤ envelope a L w κ R t := by unfold envelope; positivity

theorem on_line {a : ℤ} {L : ℕ} {w : ℤ → ℝ} {κ θ R : ℝ} {t : ℤ}
    (h : |θ - κ*t| ≤ R) :
    ‖ft (strip a L) (pair w t) θ‖ ≤ envelope a L w κ R t := by
  have eq (i : ℤ) : pair w t i * e (θ*i) = swept w κ t i * e ((θ-κ*t)*i) := by
    rw [swept,mul_assoc,← e_add]
    congr 2
    ring
  simp_rw [ft,eq]
  exact (partial_bound a L (swept w κ t) (θ-κ*t)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)))

theorem line_mass {a : ℤ} {S : Finset ℤ} {w : ℤ → ℝ} {N L : ℕ} {κ B A R : ℝ}
    (supp : ∀ i, i ∉ strip a L → w i = 0) (bound : ∀ i, |w i|≤B)
    (short : ∀ i∈strip a L, ∀ j∈strip a L, |i-j| < N)
    (ok : ∀ t∈S, ∀ i∈strip a L, ∀ j∈strip a L, |i+t-j| < N)
    (width : ∀ t∈S, ∀ s∈S, |t-s| < N)
    (power : ∀ θ : ℝ, ‖ft (strip a L) (chirp w κ) θ‖ ≤ A)
    (pos : 0<N) (p : 0≤R) :
    ∑ t∈S, envelope a L w κ R t ≤ (1+16*R*L)*(A*(L*B^2+S.card)) := by
  have e1 := energy supp bound short ok width power pos
  simp only [envelope,sum_add_distrib,← mul_sum]
  rw [sum_comm (s:=S) (t:=range L),add_mul,one_mul,mul_assoc (16*R)]
  apply add_le_add (e1 L le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bd := sum_le_card_nsmul (range L) (fun j => ∑ t∈S, ‖sums a (swept w κ t) (j+1)‖)
    (A*(L*B^2+S.card)) (fun j hj => e1 (j+1) (mem_range.mp hj))
  simpa only [card_range,nsmul_eq_mul] using bd

/-- Discrete slope strips contain only O(NR + 1) individual modes. -/
noncomputable def bin (N u : ℕ) : ℤ := u - (N:ℤ)*nearInt ((u:ℝ)/N)
lemma bin_spec {N : ℕ} (p : 0<N) (u : ℕ) : (bin N u:ℝ) = N*freq N u := by
  unfold bin freq
  push_cast
  field_simp

lemma bin_inj (N : ℕ) : Set.InjOn (bin N) (range N : Set ℕ) := by
  intro u hu v hv eq
  have l := mem_range.mp hu
  have r := mem_range.mp hv
  have d : (N:ℤ) ∣ (u:ℤ)-v := by
    refine ⟨nearInt ((u:ℝ)/N)-nearInt ((v:ℝ)/N),?_⟩
    rw [mul_sub]
    unfold bin at eq
    omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have z := Int.le_of_dvd (show 0 < -((u:ℤ)-v) by omega) (dvd_neg.mpr d)
    omega
  have z := Int.le_of_dvd (show 0 < (u:ℤ)-v by omega) d
  omega

lemma strip_count {N : ℕ} (p : 0<N) (θ : ℝ) {R : ℝ} (pos : 1≤(N:ℝ)*R) :
    (((range N).filter (fun u => |freq N u - θ| ≤ R)).card:ℝ) ≤ 6*(N*R) := by
  apply le_trans _ (Block.near_card (N*θ) pos)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (bin N) _ ((bin_inj N).mono (filter_subset _ _))
  intro i hi
  have h := (mem_filter.mp hi).2
  have v : |(bin N i:ℝ)-N*θ| ≤ (N:ℝ)*R := by
    rw [bin_spec p,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  rw [abs_le] at v
  apply mem_Icc.mpr
  refine ⟨?_,Int.le_floor.mpr (by linarith)⟩
  apply Int.cast_le (R:=ℝ) |>.mp
  linarith [Int.floor_le ((N:ℝ)*θ-2*(N*R))]

end Local470.Mode

/-! ## Two separated points -/

namespace Local470.Mode
open Finset

/-- A dense set of integers has a nonzero difference in a prescribed
range. Record a large block and a residue within it. -/
lemma spaced {T : Finset ℕ} {A : ℕ} {L H : ℝ} (low : 1≤L) (high : H≤A)
    (hp : 0<H) (sub : T ⊆ range A) (many : (2*(A:ℝ)/H)*L < T.card) :
    ∃ i∈T, ∃ j∈T, L/2 ≤ |(i:ℝ)-j| ∧ |(i:ℝ)-j| ≤ H := by
  let k := ⌊L⌋₊
  have k1 : 0<k := Nat.floor_pos.mpr low
  let tag (i : ℕ) := (⌊(i:ℝ)/H⌋₊,i%k)
  let box := range (⌊(A:ℝ)/H⌋₊+1) ×ˢ range k
  have dot : box.card < T.card := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    unfold box
    rw [card_product,card_range,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply lt_of_le_of_lt _ many
    apply mul_le_mul _ (Nat.floor_le (by linarith : 0≤L)) (by positivity) (by positivity)
    have r := Nat.floor_le (by positivity : 0≤(A:ℝ)/H)
    rw [mul_div_assoc]
    linarith only [r,(one_le_div hp).mpr high]
  have locate (i : ℕ) (hi : i∈T) : tag i ∈ box := by
    apply mem_product.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.mp (sub hi)).le) hp.le))),
      mem_range.mpr (Nat.mod_lt i k1)⟩
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to dot locate
  obtain ⟨same,rem⟩ := Prod.mk.inj eq
  have kl : (k:ℝ) ≥ L/2 := by
    have e : (1:ℝ)≤k := by exact_mod_cast k1
    unfold k at *
    linarith [Nat.lt_floor_add_one L]
  have bound : k ≤ i-j ∨ k≤j-i := by
    have a := Nat.mod_add_div i k
    have b := Nat.mod_add_div j k
    rcases lt_trichotomy (i/k) (j/k) with c|c|c
    · have h := Nat.mul_le_mul_left k (show i/k+1≤j/k from c)
      rw [mul_add,mul_one] at h
      omega
    · rw [c] at a
      omega
    have h := Nat.mul_le_mul_left k (show j/k+1 ≤ i/k from c)
    rw [mul_add,mul_one] at h
    omega
  refine ⟨i,hi,j,hj,kl.trans ?_,?_⟩
  · rw [le_abs]
    rcases bound with c|c
    · left
      exact le_sub_iff_add_le.mpr (by exact_mod_cast (show k+j ≤ i by omega))
    right
    rw [neg_sub]
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show k+i≤j by omega))
  have a := Nat.floor_le (show 0≤(i:ℝ)/H by positivity)
  have b := Nat.lt_floor_add_one ((i:ℝ)/H)
  rw [same] at a b
  rw [abs_le]
  have c := Nat.floor_le (show 0≤(j:ℝ)/H by positivity)
  have d := Nat.lt_floor_add_one ((j:ℝ)/H)
  rw [le_div_iff₀ hp] at a c
  rw [div_lt_iff₀ hp] at b d
  constructor <;> linarith

end Local470.Mode

/-! ## The inverse estimate for repeated near-integers -/

namespace Local470.Mode
open Finset

lemma difference {θ ε L H : ℝ} {T : Finset ℕ} {A : ℕ}
    (hit : ∀ i∈T, |(i:ℝ)*θ - nearInt (i*θ)| ≤ ε)
    (low : 1≤L) (high : H≤A) (hp : 0<H) (sub : T ⊆ range A) (many : 2*A/H*L < T.card) :
    ∃ q a : ℤ, L/2 ≤ |(q:ℝ)| ∧ |(q:ℝ)| ≤ H ∧ |(q:ℝ)*θ-a|≤2*ε := by
  obtain ⟨i,hi,j,hj,lo,up⟩ := spaced low high hp sub many
  refine ⟨(i:ℤ)-j,nearInt (i*θ)-nearInt (j*θ),?_⟩
  push_cast
  refine ⟨lo,up,?_⟩
  rw [show ((i:ℝ)-j)*θ-(nearInt (i*θ)- (nearInt (j*θ):ℝ))=
    (i*θ-nearInt (i*θ))-(j*θ-nearInt (j*θ)) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hit i hi) (hit j hj))

/-- Many near-resonances force a common rational slope with denominator
at most K². A short difference supplies the denominator. A long difference
then fixes the numerator relation exactly, by integrality. -/
theorem inverse {K B θ : ℝ} {A : ℕ} (big : 10≤K) (wide : K^8≤A) (tall : K^8≤B)
    (shape : (A:ℝ)≤2*B) (small : |θ|≤K^2)
    {T : Finset ℕ} (sub : T ⊆ range A) (many : A/K < T.card)
    (hit : ∀ i∈T, |(i:ℝ)*θ - nearInt (i*θ)| ≤ K/B) :
    ∃ q a : ℤ, q≠0 ∧ |(q:ℝ)|≤K^2 ∧ |(a:ℝ)|≤K^5 ∧
      |θ-(a:ℝ)/q| ≤ K^7/(A*B) := by
  have one : 1≤K := by linarith
  have p : 0<K := by linarith
  have ap : 0<(A:ℝ) := lt_of_lt_of_le (by positivity) wide
  have bp : 0<B := lt_of_lt_of_le (by positivity) tall
  have small_pow (k : ℕ) (g : k≤8) := pow_le_pow_right₀ one g
  obtain ⟨q,a,q1,q2,qa⟩ := difference hit le_rfl ((small_pow 2 (by decide)).trans wide)
    (by positivity) sub (lt_of_le_of_lt (by
      rw [mul_one,div_le_div_iff₀ (by positivity) p]
      nlinarith only [mul_le_mul_of_nonneg_left (show 2*K≤K^2 by nlinarith) ap.le]) many)
  have qp : 0 < |(q:ℝ)| := lt_of_lt_of_le (by norm_num) q1
  have qz : q≠0 := by intro eq; simp [eq] at qp
  have l : 1≤(A:ℝ)/K^5 := (one_le_div (by positivity)).mpr ((small_pow 5 (by decide)).trans wide)
  have h : (A:ℝ)/K^3≤A := div_le_self ap.le (one_le_pow₀ one)
  obtain ⟨r,b,r1,r2,rb⟩ := difference hit l h (by positivity) sub
    (lt_of_le_of_lt (by
      calc
        _ = 2*A/K^2 := by field_simp
        _ ≤ A/K := by
          rw [div_le_div_iff₀ (by positivity) p]
          nlinarith only [mul_le_mul_of_nonneg_left (show 2*K≤K^2 by nlinarith) ap.le]) many)
  have rp : 0 < |(r:ℝ)| := by linarith only [l,r1]
  have z : ((q*b-r*a:ℤ):ℝ) = r*(q*θ-a)-q*(r*θ-b) := by push_cast; ring
  have z1 : |((q*b-r*a:ℤ):ℝ)| < 1 := by
    rw [z]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul]
    apply lt_of_le_of_lt (add_le_add
      (mul_le_mul r2 qa (abs_nonneg _) (by positivity))
      (mul_le_mul q2 rb (abs_nonneg _) (by positivity)))
    have u : A/K^3*(2*(K/B)) ≤ 4/K^2 := by field_simp; linarith only [shape]
    have v : K^2*(2*(K/B)) ≤ 2/K^2 := by
      field_simp
      linarith only [(small_pow 5 (by decide)).trans tall]
    have w : 6/K^2<1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    rw [show (6:ℝ)=4+2 by norm_num,add_div] at w
    exact lt_of_le_of_lt (add_le_add u v) w
  rw [← Int.cast_abs] at z1
  have e0 := Int.abs_lt_one_iff.mp (show |q*b-r*a|<1 by exact_mod_cast z1)
  have eq : (r:ℝ)*(θ-(a:ℝ)/q) = r*θ-b := by
    rw [e0,Int.cast_zero] at z
    field_simp
    linarith only [z]
  refine ⟨q,a,qz,q2,?_,?_⟩
  · have u := abs_sub_le (a:ℝ) (q*θ) 0
    rw [sub_zero,sub_zero,abs_sub_comm,abs_mul] at u
    have v := mul_le_mul q2 small (abs_nonneg _) (by positivity)
    have w : K/B ≤ 1 := (div_le_one bp).mpr (by simpa using (small_pow 1 (by decide)).trans tall)
    linarith only [u,v,w,qa,mul_le_mul_of_nonneg_right big (show 0≤K^4 by positivity),
      one_le_pow₀ one (n:=4)]
  apply le_of_mul_le_mul_left _ rp
  rw [← abs_mul,eq]
  apply rb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right r1 (by positivity))
  field_simp
  nlinarith
end Local470.Mode
#print axioms Local470.Mode.line_mass
#print axioms Local470.Mode.inverse
#print axioms Local470.Mode.strip_count
