/-
Erdős 470(ii). Arithmetic progressions for logarithmically twisted primes.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

This file uses the explicit formula library of ErdosGRH and the
shifted-pole prime sum of Chowla.PrimeTwist. Only sharp prefixes are
needed. The weights on residue classes can be arbitrary complex
numbers of modulus one. The lower endpoint excludes primes dividing q.
-/
import Chowla.PrimeTwist.PrimeSum
import ErdosGRH.Bridge.Zeta
import ErdosGRH.Bridge.Orthogonality

namespace Local470.Analytic
open Finset ErdosGRH Chowla.PrimeTwist
open scoped Classical
noncomputable section

def bound (q : ℕ) (u Y : ℝ) :=
  2*(Y+2)/(1+ |u|) + 9000*Real.sqrt (Y+1) * (conductorLog q u Y)^3 * Real.log (Y+6)

variable {q : ℕ} [NeZero q]

theorem characters (h : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ q) (u : ℝ) (v L : ℕ) (lv : q<v)
    (Y : ℝ) (high : ((v+L:ℕ):ℝ)≤Y) :
    ‖∑ j ∈ Ico v (v+L) with j.Prime, twistedChar χ u j * (Real.log j:ℂ)‖ ≤ 2*bound q u Y := by
  let f (j : ℕ) : ℂ := if j.Prime then twistedChar χ u j * (Real.log j:ℂ) else 0
  have qp := NeZero.pos q
  have y : 0≤Y := le_trans (Nat.cast_nonneg _) high
  have part (x : ℕ) (a : 1≤x) (b : x≤v+L) : ‖∑ j∈Icc 1 x, f j‖ ≤ bound q u Y := by
    have est := norm_log_prime_sum h χ u a ((Nat.cast_le.mpr b).trans high)
    unfold f
    rw [← sum_filter]
    apply est.trans
    unfold bound
    apply add_le_add _ le_rfl
    split
    · exact le_rfl
    positivity
  have eq (m : ℕ) (lo : 0 < m) : Icc 1 (m-1) = Ico 1 m := by
    ext j
    simp only [mem_Icc,mem_Ico]
    omega
  have a := part (v+L-1) (by omega) (by omega)
  have b := part (v-1) (by omega) (by omega)
  rw [eq (v+L) (by omega)] at a
  rw [eq v (by omega)] at b
  rw [sum_filter]
  change ‖∑ j∈Ico v (v+L), f j‖ ≤ _
  rw [show (∑ j∈Ico v (v+L), f j) = (∑ j∈Ico 1 (v+L), f j) - ∑ j∈Ico 1 v, f j by
    rw [← sum_Ico_consecutive f (by omega : 1≤v) (by omega)]; abel,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add a b)

theorem one_class (h : DirichletLNonvanishingRightOfHalf)
    (r : ZMod q) (unit : IsUnit r) (u : ℝ) (v L : ℕ) (lv : q<v)
    (Y : ℝ) (high : ((v+L:ℕ):ℝ)≤Y) :
    ‖∑ j∈(Ico v (v+L)).filter Nat.Prime,
        if r=(j : ZMod q) then phase u j * (Real.log j:ℂ) else 0‖ ≤ 2*bound q u Y := by
  let T := (Ico v (v+L)).filter Nat.Prime
  let z (χ : DirichletCharacter ℂ q) :=
    ∑ j ∈ T, twistedChar χ u j * (Real.log j:ℂ)
  have est := norm_average_le r z (fun χ => characters h χ u v L lv Y high)
  suffices eq : (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * z χ =
      ∑ j∈T, if r=(j : ZMod q) then phase u j * (Real.log j:ℂ) else 0 by
    rw [eq] at est
    exact est
  have nz : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [z,twistedChar,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [← mul_assoc,← sum_mul]
  simp only [mul_assoc (q.totient:ℂ)⁻¹, ← mul_sum]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ unit]
  split <;> simp [← mul_assoc,nz]

theorem periodic (h : DirichletLNonvanishingRightOfHalf)
    (w : ZMod q → ℂ) (modulus : ∀ r, ‖w r‖=1) (u : ℝ) (v L : ℕ) (lv : q<v)
    (Y : ℝ) (high : ((v+L:ℕ):ℝ)≤Y) :
    ‖∑ j ∈ Ico v (v+L) with j.Prime, w j * (phase u j * (Real.log j:ℂ))‖ ≤
      q*(2*bound q u Y) := by
  let U := (univ : Finset (ZMod q)).filter IsUnit
  let T := (Ico v (v+L)).filter Nat.Prime
  let val (j : ℕ) := phase u j * (Real.log j:ℂ)
  have valid (j : ℕ) (hj : j∈T) : (j:ZMod q)∈U := by
    obtain ⟨hit,pr⟩ := mem_filter.mp hj
    have z := lv.trans_le (mem_Ico.mp hit).1
    exact mem_filter.mpr ⟨mem_univ _,(ZMod.isUnit_iff_coprime _ _).mpr
      (pr.coprime_iff_not_dvd.mpr fun dv => z.not_ge (Nat.le_of_dvd (NeZero.pos q) dv))⟩
  have eq : ∑ j∈T, w j * val j = ∑ r∈U, w r *
      (∑ j∈T, if r=(j:ZMod q) then val j else 0) := by
    simp only [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl (fun j hj => by rw [sum_ite_eq',ite_eq_left (valid j hj)])
  change ‖∑ j∈T, w j * val j‖ ≤ _
  rw [eq]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_card_nsmul _ _ (2*bound q u Y) (fun r hr => ?_))
  · have card : U.card≤q := (card_filter_le _ _).trans_eq (by rw [card_univ,ZMod.card])
    have nn := (norm_nonneg _).trans (characters h 1 u v L lv Y high)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) nn
  rw [norm_mul,modulus,one_mul]
  exact one_class h r (mem_filter.mp hr).2 u v L lv Y high

theorem ordinary (h : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℕ, 2≤x →
    |Chebyshev.theta x - (x:ℝ)| ≤ C * Real.sqrt x * (Real.log x)^4 := by
  obtain ⟨C,c⟩ := chebyshev_psi_of_zeta (zetaNonvanishing_of_GRH h)
  refine ⟨|C|+16,by positivity,?_⟩
  intro x hx
  have z : (2:ℝ)≤x := by exact_mod_cast hx
  have h1 := c x z
  have h2 := Chebyshev.psi_sub_theta_le (x:=(x:ℝ)) (by linarith)
  have l : 1/2 ≤ Real.log x := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at a
    linarith only [a,Real.log_le_log (by norm_num : (0:ℝ)<2) z]
  have r : 2*Real.sqrt x * Real.log x ≤ 16*Real.sqrt x * Real.log x^4 := by
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) l 3
    linarith only [mul_le_mul_of_nonneg_left b
      (show 0≤Real.sqrt x * Real.log x from mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
  apply (abs_sub_le _ (Chebyshev.psi x) _).trans
  rw [abs_of_nonpos (sub_nonpos.mpr (Chebyshev.theta_le_psi _))]
  have r1 := mul_le_mul_of_nonneg_right (le_abs_self C)
    (show 0≤Real.sqrt x * Real.log x^4 by positivity)
  linarith only [h1,h2,r,r1]

end
end Local470.Analytic

#print axioms Local470.Analytic.ordinary
#print axioms Local470.Analytic.periodic
