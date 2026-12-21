/-
Erdős 470(ii). The two explicit prime estimates suffice.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

The bound for twisted logarithmic weights uses the constants of
Chowla.PrimeTwist.norm_log_prime_sum, with a factor 2q to pass
to residue classes and to take the difference of two prefixes.
The declaration Estimates.infinite is conditional on Estimates.
-/
import Erdos470Mellin

/-! ## Prime-sum estimates and the ordinary error term -/

namespace Local470.Mellin
open Finset Mode Real Gain Filter

noncomputable def budget (q : ℕ) (u Y : ℝ) :=
  2*(Y+2)/(1+ |u|) + 9000*sqrt (Y+1) * (log (4*q*(1+ |u|)*(Y+6)))^3 * log (Y+6)

/-- Interface to the two classical estimates. The prime character sum
is reassembled over residues by the module importing the GRH proof. -/
structure Estimates : Prop where
  plain : ∃ C : ℝ, 0<C ∧ ∀ x : ℕ, 2≤x →
    |(∑ j∈Icc 1 x, primeLog j)-(x:ℝ)| ≤ C*sqrt x*log x^4
  twisted : ∀ (q : ℕ) (a : ℤ) (t : ℝ), 0<q → ∀ v L : ℕ, q<v →
    ∀ Y : ℝ, ((v+L:ℕ):ℝ)≤Y →
    ‖∑ j∈Ico v (v+L), (primeLog j:ℂ) * e (t*log j-a/(q:ℝ)*j)‖ ≤
      q*(2*budget q (2*π*t) Y)

lemma sum_interval (v L : ℕ) (p : 0<v) {M : Type*} [AddCommGroup M] (f : ℕ → M) :
    ∑ j∈Ico v (v+L), f j =
      (∑ j∈Icc 1 (v+L-1), f j) - ∑ j∈Icc 1 (v-1), f j := by
  have eq (m : ℕ) (hm : 0 < m) : Icc 1 (m-1) = Ico 1 m := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [eq _ (by omega),eq _ p,← sum_Ico_consecutive f p (by omega)]
  abel

namespace Large
variable {n : ℕ} (u : Large n)
include u

lemma xbig : scale n^2000≤(X n:ℝ) :=
  (u.hbig (by decide : 2000≤2000)).trans
    (u.width.trans (by exact_mod_cast (Mean.scale_basic u.a).2.1))

lemma xge : 10≤(X n:ℝ) :=
  (u.big.trans (le_self_pow₀ u.one (by decide : 2000≠0))).trans u.xbig

lemma separation : 2*scale n^6 < (left n:ℝ) := by
  have l := u.hbig (by decide : 7≤2000)
  have w := u.width
  have p := mul_le_mul_of_nonneg_right u.big (show 0≤scale n^6 by positivity)
  have z : D n≤left n := by unfold left; have := u.away; omega
  apply lt_of_lt_of_le _ (show (D n:ℝ)≤left n by exact_mod_cast z)
  linarith only [p,l,w,one_le_pow₀ u.one (n:=6)]

lemma save : sqrt (X n)*scale n^900 ≤ D n := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity),
    u.eq,← pow_mul,sq (D n:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ u.dp.le
  rw [mul_comm]
  exact u.dbig (by decide)

lemma logX : log (X n) ≤ scale n := by
  refine (exponents u.age).2.2.2.2.2.trans ?_
  unfold scale P
  rw [← pow_mul]
  exact pow_le_pow_right₀ u.toPrepared.toReady.one (by decide)

lemma log2 : log (2*X n+6) ≤ (scale n)^2 := by
  have x := u.xge
  have e1 : 2*X n+6 ≤ (X n:ℝ)^2 := by nlinarith
  apply (log_le_log (by positivity) e1).trans
  rw [log_pow]
  push_cast
  nlinarith only [u.big,u.logX]

lemma root2 : sqrt (2*X n+1) ≤ 2*sqrt (X n) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity),mul_pow,
    sq_sqrt (by positivity)]
  linarith only [u.xge]

lemma plain_error {C : ℝ} (_cp : 0<C) (le : C ≤ scale n)
    (bound : ∀ x : ℕ, 2≤x → |(∑ j∈Icc 1 x, primeLog j)-(x:ℝ)| ≤ C*sqrt x*log x^4)
    {x : ℕ} (low : 2≤x) (up : x≤2*X n) :
    |(∑ j∈Icc 1 x, primeLog j)-(x:ℝ)| ≤ D n/scale n^300/2 := by
  have xl : (2:ℝ)≤x := by exact_mod_cast low
  have xu : (x:ℝ)≤2*X n := by exact_mod_cast up
  have nn := log_nonneg (show (1:ℝ)≤x by linarith)
  have rt : sqrt x ≤ 2*sqrt (X n) :=
    (sqrt_le_sqrt (show (x:ℝ)≤2*X n+1 by linarith)).trans u.root2
  have lg : log x ≤ scale n^2 :=
    (log_le_log (by linarith : 0<(x:ℝ)) (by linarith : (x:ℝ)≤2*X n+6)).trans u.log2
  have kp := u.kp
  apply (bound x low).trans
  apply le_trans (b:=scale n*(2*sqrt (X n))*(scale n^2)^4)
  · gcongr
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity)]
  apply le_trans _ u.save
  calc
    _ = sqrt (X n)*(4*scale n^309) := by ring
    _ ≤ sqrt (X n)*scale n^310 := by
      rw [pow_succ (scale n) 309,mul_comm (scale n^309)]
      gcongr
      linarith only [u.big]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.one (by decide)) (sqrt_nonneg _)

end Large
end Local470.Mellin

/-! ## Uniform bounds for the conductor and the shifted pole -/

namespace Local470.Mellin.Large
open Finset Mode Real Gain Filter
variable {n : ℕ} (u : Large n)
include u

lemma conductor {q : ℕ} (qp : 0<q) (qu : (q:ℝ)≤scale n^6)
    {t : ℝ} (up : |t|≤scale n^7 * X n) :
    0 ≤ log (4*q*(1+ |2*π*t|)*(2*X n+6)) ∧
    log (4*q*(1+ |2*π*t|)*(2*X n+6)) ≤ scale n^2 := by
  have x := u.xge
  have xp := u.xp
  have a : (1:ℝ)≤q := by exact_mod_cast qp
  have z : (q:ℝ) ≤ X n :=
    qu.trans ((pow_le_pow_right₀ u.one (by decide : 6≤2000)).trans u.xbig)
  have f : |t| ≤ (X n:ℝ)^2 :=
    up.trans ((mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ u.one (by decide : 7≤2000)).trans u.xbig) xp.le).trans_eq (sq _).symm)
  have v : |2*π*t| ≤ 8*(X n:ℝ)^2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*π)]
    exact mul_le_mul (by linarith [pi_le_four]) f (abs_nonneg _) (by norm_num)
  constructor
  · apply log_nonneg
    have d : 1≤(4:ℝ)*q*(1+ |2*π*t|) := one_le_mul_of_one_le_of_one_le
      (by linarith) (by linarith [abs_nonneg (2*π*t)])
    exact one_le_mul_of_one_le_of_one_le d (by linarith)
  have exp1 : 4*(q:ℝ)≤(X n:ℝ)^2 := by nlinarith
  have exp2 : 1+ |2*π*t|≤(X n:ℝ)^3 := by
    nlinarith only [v,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) x 2,
      mul_le_mul_of_nonneg_right x (sq_nonneg (X n:ℝ))]
  have exp3 : 2*X n+6≤(X n:ℝ)^2 := by nlinarith
  apply (log_le_log (by positivity) (show (4:ℝ)*q*(1+ |2*π*t|)*(2*X n+6) ≤ (X n:ℝ)^7 by
    rw [show (X n:ℝ)^7 = (X n:ℝ)^2*(X n:ℝ)^3*(X n:ℝ)^2 by ring]
    gcongr)).trans
  rw [log_pow]
  push_cast
  nlinarith only [u.big,u.logX]

lemma allowance {q : ℕ} (qp : 0<q) (qu : (q:ℝ)≤scale n^6)
    {t : ℝ} (lo : scale n^200*side n≤ |t|) (up : |t|≤scale n^7 * X n) :
    q*(2*budget q (2*π*t) (2*X n)) ≤ D n/scale n^150 := by
  have kp := u.kp
  have hp := u.hp
  have dp := u.dp
  have xp := u.xp
  have x := u.xge
  have big := u.big
  have lower : scale n^200*side n ≤ 1+ |2*π*t| := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*π)]
    apply lo.trans
    linarith only [mul_le_mul_of_nonneg_right (show 1≤2*π by linarith [two_le_pi]) (abs_nonneg t)]
  obtain ⟨cl,cr⟩ := u.conductor qp qu up
  have lr := u.log2
  have ln := log_nonneg (show (1:ℝ)≤2*X n+6 by linarith)
  have pole : 2*(2*(X n:ℝ)+2)/(1+ |2*π*t|) ≤ 6*X n/(scale n^200*side n) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) lower
  have rt := u.root2
  unfold budget
  apply le_trans (b:=scale n^6*(2*(6*X n/(scale n^200*side n)+
      9000*(2*sqrt (X n))*(scale n^2)^3*scale n^2)))
  · gcongr
  rw [mul_add,mul_add,le_div_iff₀ (by positivity),add_mul]
  have first : scale n^6*(2*(6*X n/(scale n^200*side n)))*scale n^150 ≤ (D n:ℝ)/2 := by
    rw [u.eq]
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) big 44]
  have second : scale n^6*(2*(9000*(2*sqrt (X n))*(scale n^2)^3*scale n^2))*scale n^150 ≤
      (D n:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply le_trans _ u.save
    calc
      _ = sqrt (X n)*(72000*scale n^164) := by ring
      _ ≤ sqrt (X n)*scale n^169 := by
        rw [show scale n^169 = scale n^5*scale n^164 by ring]
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) big 5]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.one (by decide)) (sqrt_nonneg _)
  linarith only [first,second]

end Local470.Mellin.Large

/-! ## Applying the bounds on the full dyadic sequence -/

namespace Local470.Mellin
open Finset Mode Real Gain Filter

lemma scales : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with n a
  unfold scale P
  rw [← pow_mul]
  exact le_self_pow₀ (by exact_mod_cast a) (by decide)

theorem estimates_apply (est : Estimates) : ∀ᶠ n in atTop, PrefixBounds n := by
  obtain ⟨C,cp,raw⟩ := est.plain
  filter_upwards [eventual,scales.eventually (eventually_ge_atTop C)] with n u growth
  have far := u.separation
  have four : (4:ℝ)≤scale n^6 :=
    le_trans (by linarith [u.big] : (4:ℝ)≤scale n) (le_self_pow₀ u.one (by decide))
  have age : 3≤left n := by exact_mod_cast (show (3:ℝ)≤left n by linarith)
  have f (L : ℕ) (hl : L≤len n) :
      |(∑ j∈Icc 1 (left n+L-1), primeLog j)-((left n+L-1:ℕ):ℝ)| ≤
        D n/scale n^300/2 :=
    u.plain_error cp growth raw (by omega) ((Nat.sub_le _ _).trans (u.location hl).2.2)
  constructor
  · intro L hl
    have low := f 0 (Nat.zero_le _)
    have high := f L hl
    rw [Nat.add_zero] at low
    have eq : intervalSum n L (fun j => (primeLog j:ℂ)-1) =
        (↑((∑ j∈Icc 1 (left n+L-1), primeLog j)-((left n+L-1:ℕ):ℝ)) -
         ↑((∑ j∈Icc 1 (left n-1), primeLog j)-((left n-1:ℕ):ℝ)) : ℂ) := by
      unfold intervalSum
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← Complex.ofReal_sum]
      have g := sum_interval (left n) L (by omega) primeLog
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at g
      rw [g,show left n+L-1=left n-1+L by omega]
      push_cast
      ring
    rw [eq]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    linarith only [low,high]
  intro q a t qp qu lo up L le
  have v : q<left n := by exact_mod_cast (show (q:ℝ)<left n by linarith)
  have bound := est.twisted q a t qp (left n) L v (2*X n)
    (by exact_mod_cast (u.location le).2.2)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at bound
  exact bound.trans (u.allowance qp qu lo up)

theorem Estimates.infinite (est : Estimates) : Set.Infinite Erdos470.PrimitiveWeird :=
  erdos_470_ii (estimates_apply est).frequently

theorem Estimates.family (est : Estimates) :
    ∀ᶠ n : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      Erdos470.PrimitiveWeird (2^n*p*q) :=
  Mellin.family (estimates_apply est)

end Local470.Mellin
#print axioms Local470.Mellin.estimates_apply
#print axioms Local470.Mellin.Estimates.infinite
#print axioms Local470.Mellin.Estimates.family
