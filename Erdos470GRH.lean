/-
Erdős 470(ii). Derive both prime estimates from Dirichlet nonvanishing.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

Statements is the interface of the compact GRH proof by Levent Alpöge
with Claude. The import of Main that discharges the last hypothesis is
isolated in Erdos470Solution. The proof here uses no short-interval
Gowers uniformity hypothesis.
-/
import Erdos470Bounds
import Erdos470Character
import Statements

namespace Local470.Analytic
open Finset Mode Mellin Real Filter Chowla.PrimeTwist
open scoped Classical

lemma phase_eq (t : ℝ) {j : ℕ} (p : 0 < j) :
    phase (2*π*t) j = e (t*log j) := by
  rw [phase, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne' : (j:ℂ) ≠ 0),
    ← Complex.natCast_log, e]
  congr 1
  push_cast
  ring

lemma rat_eq {q : ℕ} (qp : 0 < q) (a : ℤ) (j : ℕ) :
    e (-(a:ℝ)/q * ((j:ZMod q).val:ℝ)) = e (-(a:ℝ)/q*j) := by
  have p : 0 < (q:ℝ) := by exact_mod_cast qp
  have z : ((j%q:ℕ):ℝ)+(q:ℝ)*((j/q:ℕ):ℝ)=(j:ℝ) := by
    exact_mod_cast Nat.mod_add_div j q
  rw [ZMod.val_natCast]
  have step : -(a:ℝ)/q*((j%q:ℕ):ℝ) = -(a:ℝ)/q*j+((a*(j/q:ℕ):ℤ):ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp
    linarith only [congrArg (fun x : ℝ => (a:ℝ)*x) z]
  rw [step,e_add,e_int,mul_one]

theorem estimates (h : _root_.DirichletLNonvanishingRightOfHalf) : Mellin.Estimates := by
  constructor
  · obtain ⟨C,p,est⟩ := ordinary h
    refine ⟨C,p,fun x hx => ?_⟩
    have eq : ∑ j∈Icc 1 x, primeLog j = Chebyshev.theta x := by
      rw [Chebyshev.theta,Nat.floor_natCast,
        show Ioc 0 x=Icc 1 x by ext; simp only [mem_Ioc,mem_Icc]; omega,sum_filter]
      rfl
    rw [eq]
    exact est _ hx
  intro q a t qp v L lv Y high
  let _ : NeZero q := ⟨qp.ne'⟩
  let w (r : ZMod q) := e (-(a:ℝ)/q * r.val)
  have bd := periodic h w (fun r => norm_e _) (2*π*t) v L lv Y high
  refine le_trans (le_of_eq ?_) bd
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  by_cases pr : j.Prime
  · rw [ite_eq_left pr,primeLog,ite_eq_left pr,phase_eq t pr.pos,
      show w j = e (-(a:ℝ)/q*j) from rat_eq qp a j]
    rw [show t*log j-a/(q:ℝ)*j = -(a:ℝ)/q*j + t*log j by ring,e_add]
    ring
  simp [pr,primeLog]

theorem erdos_470_ii (h : _root_.DirichletLNonvanishingRightOfHalf) :
    Set.Infinite Erdos470.PrimitiveWeird := (estimates h).infinite

theorem family (h : _root_.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ n : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      Erdos470.PrimitiveWeird (2^n*p*q) :=
  (estimates h).family

end Local470.Analytic

#print axioms Local470.Analytic.erdos_470_ii
#print axioms Local470.Analytic.family
