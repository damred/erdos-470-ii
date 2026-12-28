/-
Erdős 470(ii). The local mean-square criterion.
SPDX-License-Identifier: Apache-2.0

This module covers the divisor argument, the geometric matching,
the exact local variance criterion, and finite estimates
used in the bilinear argument. Local470.infinite takes LocalMeanSquare
as an explicit hypothesis. Erdos470Quadratic supplies the variance estimate
from quadratic input, which the subsequent analytic modules discharge.

The definition and initial sufficient condition are adapted from
  google-deepmind/formal-conjectures at 9097e2f90e66, ErdosProblems/470.lean
  lefttosolve2/open-math-agents, reductions/Erdos470.erdos_470.parts.ii.R3.lean
  by @hyprspacecoyote and proofs/Erdos470.erdos_470.parts.ii.R3.H1.lean.
The original divisor argument credits @ivillar and @biondadave.
The central construction is due to G. Melfi, JNT 147 (2015).
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Erdos470
def PrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird
end Erdos470
namespace OMA.R_Erdos470_erdos_470_parts_ii_R3

/-- The exact (sufficient) criterion for `2^k p q` to be primitive weird. -/
def H1 : Prop :=
  ∀ k p q : ℕ, p.Prime → q.Prime → 2 ^ (k + 1) < p → 2 ^ (k + 1) < q → p ≠ q →
    2 ^ (k + 1) * p * q < (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) →
    (∀ b c : ℕ, b < 2 ^ (k + 1) → c < 2 ^ (k + 1) →
      ¬ (b * p + c * q ≤ (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q ∧
        (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q < b * p + c * q + 2 ^ (k + 1))) →
    Erdos470.PrimitiveWeird (2 ^ k * p * q)

end OMA.R_Erdos470_erdos_470_parts_ii_R3

-- The divisor-sum and proper-divisor bounds adapt the R2.H1 proof by ivillar.
-- The subset decomposition comes from biondadave’s proof of the conditional prime-gap variant.
open Finset

namespace OMA.PrimitiveWeirdDivisors

theorem sig_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ i ∈ (m * n).divisors, i) = (∑ i ∈ m.divisors, i) * ∑ i ∈ n.divisors, i := by
  simp only [← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem sig_prime {p : ℕ} (hp : p.Prime) : (∑ i ∈ p.divisors, i) = p + 1 := by
  rw [hp.sum_divisors]

theorem sig_two_pow (i : ℕ) : (∑ x ∈ (2 ^ i).divisors, x) + 1 = 2 ^ (i + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction i with
  | zero => simp
  | succ j ih => rw [sum_range_succ, pow_succ 2 (j + 1)]; omega

theorem cop_two_pow {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (i : ℕ) : (2 ^ i).Coprime p :=
  Nat.Coprime.pow_left i ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))

theorem aux (s M K p q : ℕ) (hs : s + 1 = M) (hM : M ≤ K) (hp : 2 * K < p) (hq : 2 * K < q) :
    s * (p + 1) * (q + 1) ≤ M * p * q := by
  subst hs
  have h1 : 2 * K + 1 ≤ p := hp
  have h2 : 2 * K + 1 ≤ q := hq
  zify at *
  have e1 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have e2 := mul_le_mul_of_nonneg_right hM (show (0 : ℤ) ≤ p + q + 1 by positivity)
  nlinarith

theorem not_weird_of {d : ℕ} (h : 2 * d ≥ ∑ x ∈ d.divisors, x) : ¬ d.Weird := by
  rintro ⟨ha, -⟩
  rw [Nat.abundant_iff_sum_divisors] at ha
  omega

-- A set of divisors of 2^k * p * q sums to A0 + p * B + q * C, where A0 is a
-- sum of distinct divisors of 2^k.
lemma decomp (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (t : Finset ℕ)
    (ht : t ⊆ (2 ^ k * p * q).divisors) :
    ∃ A0 B C : ℕ, ∑ d ∈ t, d = A0 + p * B + q * C ∧ A0 + 1 ≤ 2 ^ (k + 1) := by
  have e1 : ∑ d ∈ t.filter (fun d => p ∣ d), d = p * ∑ d ∈ t.filter (fun d => p ∣ d), d / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    exact (Nat.mul_div_cancel' hd.2).symm
  have e2 : ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d =
      q * ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter] at hd
    exact (Nat.mul_div_cancel' hd.2).symm
  have hsub : (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d) ⊆ (2 ^ k).divisors := by
    intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨⟨hdt, hnp⟩, hnq⟩ := hd
    have hdn := Nat.dvd_of_mem_divisors (ht hdt)
    have hcp : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).symm
    have hcq : Nat.Coprime d q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq).symm
    have h1 : d ∣ 2 ^ k * p := Nat.Coprime.dvd_of_dvd_mul_right hcq hdn
    have h2 : d ∣ 2 ^ k := Nat.Coprime.dvd_of_dvd_mul_right hcp h1
    exact Nat.mem_divisors.mpr ⟨h2, by positivity⟩
  refine ⟨∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d,
    ∑ d ∈ t.filter (fun d => p ∣ d), d / p,
    ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => q ∣ d), d / q, ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not t (fun d => p ∣ d),
      ← Finset.sum_filter_add_sum_filter_not (t.filter (fun d => ¬ p ∣ d)) (fun d => q ∣ d),
      e1, e2]
    ring
  · calc ∑ d ∈ (t.filter (fun d => ¬ p ∣ d)).filter (fun d => ¬ q ∣ d), d + 1
        ≤ ∑ d ∈ (2 ^ k).divisors, d + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) 1
      _ = 2 ^ (k + 1) := sig_two_pow k

theorem sigma_lt_threshold {N p q : ℕ} (hN : 0 < N) (hp : N < p) :
    (N - 1) * (p + 1) * (q + 1) < N * p * q + N * p := by
  have hN' : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hl : (N - 1) * (p + 1) < N * p := by
    nlinarith only [hp, hN', congrArg (fun t => t * p) hN']
  calc
    _ < (N * p) * (q + 1) := Nat.mul_lt_mul_of_pos_right hl (by omega)
    _ = _ := by ring

end OMA.PrimitiveWeirdDivisors

open OMA.PrimitiveWeirdDivisors

theorem OMA.previouslyProved : OMA.R_Erdos470_erdos_470_parts_ii_R3.H1 := by
  intro k p q hp hq hNp hNq hpq hAB hblock
  set N := 2 ^ (k + 1) with hN
  have hK : N = 2 * 2 ^ k := by rw [hN, pow_succ]; ring
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2p : 2 < p := by omega
  have h2q : 2 < q := by omega
  have cp : (2 ^ k).Coprime p := cop_two_pow hp h2p k
  have cq : (2 ^ k * p).Coprime q :=
    Nat.Coprime.mul_left (cop_two_pow hq h2q k) ((Nat.coprime_primes hp hq).2 hpq)
  have s2k := sig_two_pow k
  -- sigma of n
  have hsig : (∑ i ∈ (2 ^ k * p * q).divisors, i) = (N - 1) * (p + 1) * (q + 1) := by
    rw [sig_mul cq, sig_mul cp, sig_prime hp, sig_prime hq]
    have : (∑ x ∈ (2 ^ k).divisors, x) = N - 1 := by omega
    rw [this]
  have hB : N * p * q = 2 * (2 ^ k * p * q) := by rw [hK]; ring
  set A := (N - 1) * (p + 1) * (q + 1) with hA
  set n := 2 ^ k * p * q with hn
  have hpd : (∑ i ∈ n.properDivisors, i) + n = A := by
    rw [← hsig, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- abundant
    rw [Nat.abundant_iff_sum_divisors, hsig]
    omega
  · -- not pseudoperfect
    rintro ⟨-, s, hs, hsum⟩
    set T := n.properDivisors \ s with hT
    have hTs : (∑ i ∈ T, i) + n + n = A := by
      rw [← hpd, ← Finset.sum_sdiff hs, hsum]
    have hp_bound : A < N * p * q + N * p := sigma_lt_threshold (by omega) hNp
    have hq_bound : A < N * p * q + N * q := by
      simpa only [hA, mul_right_comm] using
        (sigma_lt_threshold (q := p) (by omega) hNq)
    have hsub : T ⊆ n.divisors := fun _ hd =>
      Nat.properDivisors_subset_divisors (Finset.sdiff_subset hd)
    obtain ⟨a, b, c, habc, ha⟩ := decomp k p q hp hq T hsub
    have hb : b < N := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      rw [mul_comm p N] at this
      omega
    have hc : c < N := by
      by_contra! h
      have := Nat.mul_le_mul_left q h
      rw [mul_comm q N] at this
      omega
    apply hblock b c hb hc
    rw [mul_comm b p, mul_comm c q]
    constructor <;> omega
  · -- proper divisors are not weird
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨hdn, hdlt⟩ := hd
    obtain ⟨y, z, hy, hz, rfl⟩ := dvd_mul.1 hdn
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.1 hy
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hu
    have si := sig_two_pow i
    have hMi : 2 ^ (i + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hM2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    rcases (Nat.dvd_prime hp).1 hv with h1 | h1 <;> rcases (Nat.dvd_prime hq).1 hz with h2 | h2 <;>
      rw [h1, h2] at hdlt ⊢
    · apply not_weird_of
      simp only [mul_one]
      omega
    · apply not_weird_of
      rw [mul_one, sig_mul (cop_two_pow hq h2q i), sig_prime hq]
      set s := ∑ x ∈ (2 ^ i).divisors, x
      nlinarith
    · apply not_weird_of
      rw [mul_one, sig_mul (cop_two_pow hp h2p i), sig_prime hp]
      set s := ∑ x ∈ (2 ^ i).divisors, x
      nlinarith
    · apply not_weird_of
      have cpi : (2 ^ i * p).Coprime q :=
        Nat.Coprime.mul_left (cop_two_pow hq h2q i) ((Nat.coprime_primes hp hq).2 hpq)
      rw [sig_mul cpi, sig_mul (cop_two_pow hp h2p i), sig_prime hp, sig_prime hq]
      have hik : i < k := by
        rcases Nat.lt_or_ge i k with h | h
        · exact h
        · exfalso; have : i = k := by omega
          subst this; omega
      have hMk : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := aux (∑ x ∈ (2 ^ i).divisors, x) (2 ^ (i + 1)) (2 ^ k) p q si hMk (by omega) (by omega)
      rw [hM2] at this
      linarith

namespace Local470
/-- A pair passes the coefficient gap test. The gap is arithmetic,
with no presumption that either coordinate is prime. -/
def Gap (S p q : ℕ) : Prop :=
  S+1 < p ∧ p < q ∧ (S+1)*p*q < S*(p+1)*(q+1) ∧
  (∀ b c : ℕ, ¬ (b*p+c*q ≤ S*(p+1)*(q+1)-(S+1)*p*q ∧
                  S*(p+1)*(q+1)-(S+1)*p*q < b*p+c*q+(S+1)))

lemma gap_to_primitive {S k p q : ℕ} (he : S+1=2^(k+1)) (h : Gap S p q)
    (pp : p.Prime) (pq : q.Prime) : Erdos470.PrimitiveWeird (2^k*p*q) := by
  obtain ⟨hl,lt,ab,block⟩ := h
  apply OMA.previouslyProved k p q pp pq (by omega) (by omega) lt.ne
  · rw [← he,Nat.add_sub_cancel]; exact ab
  intro b c _ _
  rw [← he,Nat.add_sub_cancel]; exact block b c

end Local470

namespace End470
def excess (S p q : ℕ) := S*(p+1)*(q+1) - (S+1)*p*q

/-- The two endpoint decompositions use a common coefficient h. -/
def Ends (S p q E C h b t u : ℕ) : Prop :=
  1 ≤ h ∧ b < h ∧ 0 < t ∧ S+t < p ∧ 0 < u ∧ S+u < p ∧
  E = (C*h+b)*p+S+t ∧ E = C*q+b*p+S+u

lemma interpolate {S p q E C h b t u : ℕ} (ends : Ends S p q E C h b t u)
    {i : ℕ} (hi : i ≤ C) :
    ∃ a : ℕ, i*q+a*p+S < E ∧ E < i*q+(a+1)*p := by
  obtain ⟨_,_,ht,hst,hu,hsu,first,last⟩ := ends
  let j := C-i
  have hj : j+i=C := Nat.sub_add_cancel hi
  refine ⟨j*h+b,?_⟩
  by_cases zero : C=0
  · have z : i=0 := by omega
    rw [zero] at first
    simp only [zero_mul,zero_add] at first
    rw [z,show j=0 by omega,zero_mul,zero_add,zero_mul,zero_add,add_mul,one_mul]
    omega
  have eq : C*E=C*(i*q+(j*h+b)*p+S)+j*t+i*u := by
    rw [← hj] at first last ⊢
    nlinarith only [congrArg (fun z => j*z) first,congrArg (fun z => i*z) last]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=C)
    nlinarith only [eq,Nat.mul_le_mul_left j ht,Nat.mul_le_mul_left i hu,hj,
      show 0<C by omega]
  apply Nat.lt_of_mul_lt_mul_left (a:=C)
  rw [← hj] at eq ⊢
  nlinarith only [eq,Nat.mul_le_mul_left j hst,Nat.mul_le_mul_left i hsu,hj,
    show 0<C by omega]

theorem sufficient {k S p q h b t u : ℕ} (he : S+1=2^(k+1)) (low : S+1<p)
    (pp : p.Prime) (pq : q.Prime) (lt : p<q)
    (ends : Ends S p q (excess S p q) (excess S p q/q) h b t u) :
    Erdos470.PrimitiveWeird (2^k*p*q) := by
  have pos : 0<excess S p q := by
    have := (interpolate ends (Nat.zero_le _))
    obtain ⟨a,ha,_⟩ := this
    omega
  apply Local470.gap_to_primitive he _ pp pq
  refine ⟨low,lt,Nat.lt_of_sub_pos pos,?_⟩
  intro x i hbad
  change x*p+i*q ≤ excess S p q ∧ excess S p q < x*p+i*q+(S+1) at hbad
  have hi : i ≤ excess S p q/q := (Nat.le_div_iff_mul_le pq.pos).mpr (by omega)
  obtain ⟨a,le,gt⟩ := interpolate ends hi
  rcases Nat.lt_or_ge a x with l|g
  · have := Nat.mul_le_mul_right p (show a+1 ≤ x from l)
    omega
  have := Nat.mul_le_mul_right p g
  omega

end End470

namespace Gap470
open End470 Finset

lemma sandwich {k S p q C : ℕ} (he : S+1=2^(k+1)) (pp : p.Prime) (pq : q.Prime)
    (low : S+1<p) (lt : p<q)
    (lo : (S+1)*p*q+C*q+S < S*(p+1)*(q+1))
    (hi : S*(p+1)*(q+1) < (S+1)*p*q+(C+1)*p) :
    Erdos470.PrimitiveWeird (2^k*p*q) := by
  let E := excess S p q
  have above : C*q+S<E := by unfold E excess; omega
  have below : E<(C+1)*p := by unfold E excess; omega
  have ord := Nat.mul_le_mul_left C lt.le
  have div : E/q=C := Nat.div_eq_of_lt_le (by omega)
    (below.trans_le (Nat.mul_le_mul_left _ lt.le))
  rw [add_mul,one_mul] at below
  apply End470.sufficient (h:=1) (b:=0) (t:=E-(C*p+S)) (u:=E-(C*q+S)) he low pp pq lt
  change Ends S p q E (E/q) _ _ _ _
  rw [div]
  unfold Ends
  simp only [mul_one,zero_mul,add_zero]
  omega

def Absent (k : ℕ) : Prop :=
  ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2<p ∧ p<q ∧ Erdos470.PrimitiveWeird (2^k*p*q)

end Gap470

/-! ## Prime pairs away from the central construction -/

namespace Wide470
open Finset Gap470

/-- The extra 2j in the ordering permits the reflected offset to exceed a. -/
theorem shifted {k S p q a b j : ℕ} (he : S+1=2^(k+1)) (hS : 3≤S)
    (pp : p.Prime) (pq : q.Prime) (pa : p+a=2*S) (qb : q=2*S+b)
    (hb : 0<b) (ba : b≤a+2*j)
    (lo : 4*j*S+2*j*b < b*(a+b))
    (hi : a*(a+b+2*j+2)<(4*j+2)*S)
    (small : a+1<S) : Erdos470.PrimitiveWeird (2^k*p*q) := by
  have hp := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have hq := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
  let C := (a+2*j-b)/2
  have c : 2*C+b=a+2*j := by unfold C; omega
  apply sandwich (C:=C) he pp pq (by omega) (by omega)
  · rw [qb]
    nlinarith only [lo,congrArg (fun z => z*(2*S+b)) pa,congrArg (fun z => z*S) pa,
      congrArg (fun z => z*(2*S+b)) c]
  rw [qb]
  nlinarith only [hi,congrArg (fun z => z*(2*S+b)) pa,congrArg (fun z => z*S) pa,
    congrArg (fun z => z*p) c,congrArg (fun z => z*(a+2*j+2)) pa,
    congrArg (fun z => z*b) pa]

def z (S j : ℕ) := Nat.sqrt (2*j*S+j^2)
def box (n h : ℕ) := Ico n (n+h)
def Sparse (k : ℕ) := Gap470.Absent k
def P (n h : ℕ) := ((box n h).filter Nat.Prime).card
open Filter
lemma infinite (often : ∃ᶠ k in atTop, ¬Sparse k) :
    Set.Infinite {n : ℕ | Erdos470.PrimitiveWeird n} := by
  intro finite
  obtain ⟨B,hB⟩ := finite.bddAbove
  obtain ⟨k,hit,hk⟩ := (often.and_eventually (eventually_ge_atTop B)).exists
  unfold Sparse Gap470.Absent at hit
  obtain ⟨p,q,pp,pq,_,_,w⟩ := not_not.mp hit
  have bound : 2^k*p*q≤B := hB w
  have := pp.pos
  have := pq.pos
  have le := Nat.le_of_dvd (show 0<2^k*p*q by positivity)
    (dvd_mul_of_dvd_left (Nat.dvd_mul_right (2^k) p) q)
  have := Nat.lt_two_pow_self (n:=k)
  omega

end Wide470

/-! ## The two translated offsets -/

namespace Fold470
open Finset Wide470

structure Fit (S j v h : ℕ) : Prop where
  hp : 1 ≤ h
  wide : 100*h ≤ v
  big : 100*v^2 ≤ z S j*h
  tiny : 100*j*v ≤ z S j*h
  room : (4*v+4*h)*z S j ≤ S

lemma basic {S j v h : ℕ} (f : Fit S j v h) :
    100*v ≤ z S j ∧ 100*j ≤ z S j ∧ 4*z S j ≤ S := by
  have hp := f.hp
  have wide := f.wide
  have hv : h ≤ v := by omega
  have hz := Nat.mul_le_mul_left (z S j) hv
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0<v by omega)
    nlinarith only [hz,f.big]
  · apply Nat.le_of_mul_le_mul_right (f.tiny.trans hz) (show 0<v by omega)
  exact (Nat.mul_le_mul_right (z S j) (show 4≤4*v+4*h by omega)).trans f.room

lemma spacing {S j l v h : ℕ} (f : Fit S j v h) (jl : j<l) :
    z S j + 4*v + l ≤ z S l + j := by
  have hp := f.hp
  have w := f.wide
  let r := z S j
  have big : 100*v^2 ≤ r*h := f.big
  have room : (4*v+4*h)*r ≤ S := f.room
  have rz : 100*v ≤ r := (basic f).1
  have small : 2*r*(4*v)+16*v^2+2*(r+4*v) ≤ 2*S := by
    nlinarith only [big,room,rz,Nat.mul_le_mul_left r hp,Nat.zero_le v]
  let d := l-j
  have dp : 1≤d := by unfold d; omega
  have s : r+4*v≤S := by omega
  have grow : 2*(r+4*v)*d+2*S ≤ 2*S*d+2*(r+4*v) := by
    nlinarith only [Nat.mul_le_mul_right (S-(r+4*v)) dp,
      Nat.sub_add_cancel s,congrArg (fun x => d*x) (Nat.sub_add_cancel s)]
  have low : r^2 ≤ 2*j*S+j^2 := Nat.sqrt_le' _
  have g : r+4*v+d ≤ z S (j+d) := by
    apply Nat.le_sqrt'.mpr
    nlinarith only [small,grow,low,Nat.zero_le (j*d)]
  have : j+d=l := by unfold d; omega
  rw [this] at g
  unfold r at g
  omega

private lemma bounds {S j r v h x y : ℤ}
    (hp : 1≤h) (w : 100*h≤v) (jp : 0≤j) (rp : 0≤r)
    (big : 100*v^2≤r*h) (tiny : 100*j*v≤r*h) (room : (4*v+4*h)*r≤S)
    (sq : r^2 ≤ 2*j*S+j^2) (sq' : 2*j*S+j^2 < (r+1)^2)
    (xl : 0≤x) (xu : x≤3*v) (yl : -v≤y) (yu : y≤2*v)
    (yx : y≤x) (lo : 6*h≤x+3*y) (hi : 3*x+y≤8*v-4*h) :
    4*j*S+2*j*(r+j+y)<(r+j+y)*(r-j+x+(r+j+y)) ∧
    (r-j+x)*(r-j+x+(r+j+y)+2*j+2)<(4*j+2)*S := by
  have vp : 0<v := by omega
  have pos : 0≤x+y := by omega
  have sz : x+y≤5*v := by omega
  have low : -5*v^2 ≤ y*(x+y) := by
    nlinarith only [mul_le_mul_of_nonneg_right yl pos,mul_le_mul_of_nonneg_left sz vp.le]
  have high : x*(x+y+2) ≤ 21*v^2 := by
    nlinarith only [mul_le_mul xu (show x+y+2≤7*v by omega) (by omega) (by omega)]
  have r1 := mul_le_mul_of_nonneg_left hp rp
  constructor
  · have s : 2*j*S+j^2+1 ≤ (r+1)^2 := by omega
    nlinarith only [low,s,mul_le_mul_of_nonneg_left lo rp,
      mul_le_mul_of_nonneg_left yx jp,r1,big,show 0<v^2 by positivity]
  nlinarith only [sq,high,mul_le_mul_of_nonneg_left hi rp,
    mul_le_mul_of_nonneg_left (show x-y-2≤4*v by omega) jp,r1,big,tiny,room,
    show 0<v^2 by positivity]

theorem triangle {k S j p q v h : ℕ} (he : S+1=2^(k+1)) (f : Fit S j v h)
    (pp : p.Prime) (pq : q.Prime)
    (x y : ℤ) (pa : p+x+z S j=2*(S:ℤ)+j) (qb : (q:ℤ)=2*S+j+z S j+y)
    (xl : 0≤x) (xu : x≤3*(v:ℤ)) (yl : -(v:ℤ)≤y) (yu : y≤2*(v:ℤ))
    (yx : y≤x) (lo : 6*(h:ℤ)≤x+3*y) (hi : 3*x+y≤8*(v:ℤ)-4*h) :
    Erdos470.PrimitiveWeird (2^k*p*q) ∧ 2<p ∧ p<2*S ∧ 2*S<q := by
  obtain ⟨rz,rj,rs⟩ := basic f
  have hp := f.hp
  have w := f.wide
  have sq : (z S j)^2 ≤ 2*j*S+j^2 := Nat.sqrt_le' _
  have sq' : 2*j*S+j^2 < (z S j+1)^2 := Nat.sqrt_lt'.mp (by unfold z; omega)
  have bd := bounds (S:=(S:ℤ)) (j:=(j:ℤ)) (v:=(v:ℤ)) (r:=(z S j:ℤ)) (h:=(h:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast f.big)
    (by exact_mod_cast f.tiny) (by exact_mod_cast f.room) (by exact_mod_cast sq)
    (by exact_mod_cast sq') xl xu yl yu yx lo hi
  let a := 2*S-p
  let b := q-2*S
  have ha : (z S j:ℤ)-j+x = (a:ℤ) := by unfold a; omega
  have hb : (z S j:ℤ)+j+y = (b:ℤ) := by unfold b; omega
  rw [ha,hb] at bd
  have ans : 4*j*S+2*j*b < b*(a+b) ∧ a*(a+b+2*j+2)<(4*j+2)*S := by exact_mod_cast bd
  exact ⟨shifted he (by omega) pp pq (by omega) (by omega) (by omega) (by omega)
    ans.1 ans.2 (by omega),by omega,by omega,by omega⟩

end Fold470

/-! ## The two branches of the matching -/

namespace Fold470
open Finset Wide470

def width (v h : ℕ) := 3*v-16*h
def l (S j : ℕ) := 2*S+j-z S j
def r (S j : ℕ) := 2*S+j+z S j
def left (S j v h i : ℕ) :=
  if i<2*v-8*h then l S j+1-(i+5*h)
  else l S j+1-(2*v+(i-(2*v-8*h))+5*h)
def right (S j v h i : ℕ) :=
  if i<2*v-8*h then r S j+i+2*h
  else r S j-((i-(2*v-8*h))+4*h)
def wingL (S j v : ℕ) := Ico (l S j-3*v) (l S j)
def wingR (S j v : ℕ) := Ico (r S j-v) (r S j+2*v)
def wings (S j v : ℕ) := wingL S j v ∪ wingR S j v

lemma room {S j v h : ℕ} (f : Fit S j v h) :
    4*v ≤ l S j ∧ l S j ≤ 2*S ∧ 2*S+4*v ≤ r S j ∧
    l S j + z S j = 2*S+j := by
  obtain ⟨_,_,_⟩ := basic f
  unfold l r
  omega

lemma located {S j v h i : ℕ} (f : Fit S j v h) (hi : i<width v h) :
    left S j v h i ∈ wingL S j v ∧ right S j v h i ∈ wingR S j v := by
  obtain ⟨_,_,_,_⟩ := room f
  have hp := f.hp
  have w := f.wide
  unfold width at hi
  simp only [wingL,wingR,mem_Ico,left,right]
  split <;> omega

lemma distinct {S j v h i t : ℕ} (f : Fit S j v h) (hi : i<width v h)
    (ht : t<width v h) (same : left S j v h i = left S j v h t ∨
      right S j v h i = right S j v h t) : i=t := by
  obtain ⟨_,_,_,_⟩ := room f
  have hp := f.hp
  have w := f.wide
  unfold width at hi ht
  simp only [left,right] at same
  split_ifs at same <;> omega

lemma separate {S j t n m v h : ℕ} (f : Fit S j v h) (g : Fit S t v h)
    (lt : j<t) (hn : n ∈ wings S j v) (hm : m ∈ wings S t v) : n≠m := by
  obtain ⟨_,_,_,e⟩ := room f
  obtain ⟨_,_,_,e'⟩ := room g
  have d := spacing f lt
  have s : r S j+4*v≤r S t := by unfold r; omega
  simp only [wings,wingL,wingR,mem_union,mem_Ico] at hn hm
  omega

theorem pair {S k p q j v h i : ℕ} (he : S+1=2^(k+1)) (f : Fit S j v h)
    (hi : i<width v h) (pp : p.Prime) (pq : q.Prime)
    (lp : p ∈ box (left S j v h i) h) (uq : q ∈ box (right S j v h i) h) :
    Erdos470.PrimitiveWeird (2^k*p*q) ∧ 2<p ∧ p<2*S ∧ 2*S<q := by
  obtain ⟨_,_,_,e⟩ := room f
  have hp := f.hp
  have w := f.wide
  have e' : r S j = 2*S+j+z S j := rfl
  unfold width at hi
  simp only [box,mem_Ico,left,right] at lp uq
  apply triangle he f pp pq ((l S j:ℤ)-p) ((q:ℤ)-r S j)
  all_goals split_ifs at lp uq <;> omega

theorem forced_empty {S k j v h i : ℕ} (he : S+1=2^(k+1)) (f : Fit S j v h)
    (hi : i<width v h) (miss : Sparse k) :
    P (left S j v h i) h=0 ∨ P (right S j v h i) h=0 := by
  by_contra! contra
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero contra.1)
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero contra.2)
  obtain ⟨lp,pp⟩ := mem_filter.mp hp
  obtain ⟨uq,pq⟩ := mem_filter.mp hq
  obtain ⟨w,gt,low,high⟩ := pair he f hi pp pq lp uq
  exact miss ⟨p,q,pp,pq,gt,low.trans high,w⟩

end Fold470

/-! ## Disjoint starts and the cost of failure -/

namespace Fold470
open Finset Wide470 Filter

def region (S v : ℕ) (J : Finset ℕ) := J.biUnion (fun j => wings S j v)
def active (F : Finset ℕ) (h : ℕ) := F.filter fun n => ¬P n h=0
def total (F : Finset ℕ) (h : ℕ) := ∑ n ∈ F, P n h
def squares (F : Finset ℕ) (h : ℕ) := ∑ n ∈ F, (P n h)^2
def pick (S v h : ℕ) (a : ℕ × ℕ) :=
  if P (left S a.1 v h a.2) h = 0 then left S a.1 v h a.2 else right S a.1 v h a.2

lemma pick_mem {S j v h i : ℕ} (f : Fit S j v h) (hi : i<width v h) :
    pick S v h (j,i) ∈ wings S j v := by
  obtain ⟨hl,hr⟩ := located f hi
  simp only [pick,wings,mem_union]
  split <;> simp [hl,hr]

lemma pick_inj {S j t v h i u : ℕ} (f : Fit S j v h) (g : Fit S t v h)
    (hi : i<width v h) (hu : u<width v h) (e : pick S v h (j,i)=pick S v h (t,u)) :
    (j,i)=(t,u) := by
  rcases Nat.lt_trichotomy j t with lt|eq|gt
  · exact (separate f g lt (pick_mem f hi) (pick_mem g hu) e).elim
  · subst t
    obtain ⟨hl,hr⟩ := located f hi
    obtain ⟨hl',hr'⟩ := located f hu
    obtain ⟨_,_,_,_⟩ := room f
    simp only [wingL,wingR,mem_Ico] at hl hr hl' hr'
    simp only [pick] at e
    suffices i=u by rw [this]
    apply distinct f hi hu
    split_ifs at e <;> omega
  exact (separate g f gt (pick_mem g hu) (pick_mem f hi) e.symm).elim

lemma region_card {S v h : ℕ} {J : Finset ℕ} (fits : ∀ j ∈ J, Fit S j v h) :
    (region S v J).card = J.card*(6*v) := by
  have dis : Set.PairwiseDisjoint (J: Set ℕ) (fun j => wings S j v) := by
    intro j hj t ht ne
    apply disjoint_left.mpr
    intro n hn hm
    rcases lt_or_gt_of_ne ne with a|b
    · exact separate (fits j hj) (fits t ht) a hn hm rfl
    exact separate (fits t ht) (fits j hj) b hm hn rfl
  unfold region
  rw [card_biUnion dis]
  have size (j : ℕ) (hj : j ∈ J) : (wings S j v).card=6*v := by
    obtain ⟨_,_,_,_⟩ := room (fits j hj)
    have d : Disjoint (wingL S j v) (wingR S j v) := by
      apply disjoint_left.mpr
      intro n hn hm
      simp only [wingL,wingR,mem_Ico] at hn hm
      omega
    rw [wings,card_union_of_disjoint d,wingL,wingR,Nat.card_Ico,Nat.card_Ico]
    omega
  rw [sum_congr rfl size,sum_const,smul_eq_mul]

theorem empty {k S v h : ℕ} {J : Finset ℕ} (he : S+1=2^(k+1))
    (fits : ∀ j ∈ J, Fit S j v h) (miss : Sparse k) :
    J.card*width v h ≤ ((region S v J).filter (fun n => P n h=0)).card := by
  have e : (J ×ˢ range (width v h)).card = J.card*width v h := by simp
  rw [← e]
  apply card_le_card_of_injOn (pick S v h)
  · rintro ⟨j,i⟩ hij
    obtain ⟨hj,hi⟩ := mem_product.mp hij
    have d := mem_range.mp hi
    have f := fits j hj
    apply mem_filter.mpr
    refine ⟨mem_biUnion.mpr ⟨j,hj,pick_mem f d⟩,?_⟩
    have forced := forced_empty he f d miss
    simp only [pick]
    split <;> tauto
  rintro ⟨j,i⟩ hij ⟨t,u⟩ htu e
  obtain ⟨hj,hi⟩ := mem_product.mp hij
  obtain ⟨ht,hu⟩ := mem_product.mp htu
  exact pick_inj (fits j hj) (fits t ht) (mem_range.mp hi) (mem_range.mp hu) e

theorem occupied {k S v h : ℕ} {J : Finset ℕ} (he : S+1=2^(k+1))
    (fits : ∀ j ∈ J, Fit S j v h) (miss : Sparse k) :
    (active (region S v J) h).card ≤ J.card*(3*v+16*h) := by
  have e := card_filter_add_card_filter_not (s:=region S v J) (fun n => P n h=0)
  rw [region_card fits] at e
  have b := empty he fits miss
  have c := Nat.mul_le_mul_left J.card
    (show 6*v ≤ width v h+(3*v+16*h) by unfold width; omega)
  rw [mul_add J.card (width v h)] at c
  unfold active
  omega

lemma variance (F : Finset ℕ) (h : ℕ) :
    (total F h)^2 ≤ (active F h).card*squares F h := by
  have f : ∑ n ∈ active F h, P n h = total F h := sum_filter_of_ne (by simp)
  have g : (∑ n ∈ active F h, (P n h)^2) ≤ squares F h := sum_le_sum_of_subset (filter_subset _ _)
  have cs := sum_mul_sq_le_sq_mul_sq (active F h) (fun _ => (1:ℕ)) (fun n => P n h)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,f] at cs
  exact cs.trans (Nat.mul_le_mul_left _ g)

theorem obstruction {k S v h : ℕ} {J : Finset ℕ} (he : S+1=2^(k+1))
    (fits : ∀ j ∈ J, Fit S j v h) (miss : Sparse k) :
    (total (region S v J) h)^2 ≤ J.card*(3*v+16*h)*squares (region S v J) h :=
  (variance _ _).trans (Nat.mul_le_mul_right _ (occupied he fits miss))

theorem factor {k S v h : ℕ} {J : Finset ℕ} (he : S+1=2^(k+1))
    (fits : ∀ j ∈ J, Fit S j v h) (wide : 1100*h≤v) (miss : Sparse k) :
    199*(total (region S v J) h)^2 ≤ 100*(region S v J).card*squares (region S v J) h := by
  have e : 199*(3*v+16*h)≤100*(6*v) := by omega
  have b := Nat.mul_le_mul_left 199 (obstruction he fits miss)
  rw [region_card fits]
  apply b.trans
  rw [← mul_assoc, mul_left_comm 199 J.card,mul_left_comm 100 J.card]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)

theorem infinite_of_factor
    (often : ∃ᶠ k in atTop, ∃ (S v h : ℕ) (J : Finset ℕ), S+1=2^(k+1) ∧
      (∀ j ∈ J, Fit S j v h) ∧ 1100*h≤v ∧
      100*(region S v J).card*squares (region S v J) h < 199*(total (region S v J) h)^2) :
    Set.Infinite {n : ℕ | Erdos470.PrimitiveWeird n} := by
  apply Wide470.infinite
  apply often.mono
  rintro k ⟨S,v,h,J,he,fits,wide,good⟩ miss
  exact (Nat.not_le_of_lt good) (factor he fits wide miss)

end Fold470

/-! ## An explicit choice of ordinary intervals -/

namespace Fold470
open Finset Wide470 Filter

def V (h : ℕ) := 2048*h
def group (u : ℕ) := Ico (1020*u) (1022*u)
def len (u h : ℕ) := 2*u*(8216*h)
def lo (S u h : ℕ) := l S (1020*u)-len u h
def hi (S u h : ℕ) := r S (1020*u)-V h
def band (S u h : ℕ) := box (lo S u h) (len u h) ∪ box (hi S u h) (len u h)
structure Setting (S u h : ℕ) : Prop where
  hp : 16 ≤ h
  up : 32 ≤ u
  eq : S+1=32768*(V h)^2*u

lemma group_card (u : ℕ) : (group u).card=2*u := by
  rw [group,Nat.card_Ico]
  omega

lemma scale_bounds {S u h j : ℕ} (a : Setting S u h) (b : j ∈ group u) :
    8175*V h*u≤z S j ∧ z S j ≤ 8185*V h*u := by
  have hp := a.hp
  have up := a.up
  have vp : 100≤V h := by unfold V; omega
  have t : 10000≤(V h)^2 := by nlinarith
  obtain ⟨le,lt⟩ := mem_Ico.mp b
  have A : 32767*(V h)^2*u≤S := by
    nlinarith only [a.eq,Nat.mul_le_mul t up]
  have C : S≤32768*(V h)^2*u := by have := a.eq; omega
  constructor
  · apply Nat.le_sqrt'.mpr
    nlinarith only [Nat.mul_le_mul le A, Nat.zero_le (j^2), Nat.zero_le ((V h)^2*u^2)]
  have g : (z S j)^2 ≤ 2*j*S+j^2 := Nat.sqrt_le' _
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  nlinarith only [g,Nat.mul_le_mul lt.le C,Nat.pow_le_pow_left lt.le 2,
    Nat.mul_le_mul_right (u^2) t,Nat.zero_le (u^2)]

theorem group_fit {S u h : ℕ} (a : Setting S u h) :
    ∀ j ∈ group u, Fit S j (V h) h := by
  intro j b
  have hp := a.hp
  have up := a.up
  have w : V h = 2048*h := rfl
  have vp : 100≤V h := by omega
  obtain ⟨le,lt⟩ := mem_Ico.mp b
  obtain ⟨low,high⟩ := scale_bounds a b
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · have c : 204800*h≤8175*u*h := by
      nlinarith only [Nat.mul_le_mul_right h up,Nat.zero_le h]
    nlinarith only [Nat.mul_le_mul_left (V h) c,Nat.mul_le_mul_right h low,
      congrArg (fun x => x*V h) w]
  · nlinarith only [Nat.mul_le_mul_right (V h) lt.le,Nat.mul_le_mul low hp,
      Nat.zero_le (V h*u)]
  have B := Nat.mul_le_mul_left (4*V h+4*h) high
  have c := congrArg (fun x => x*V h*u) w
  have t := Nat.mul_le_mul (show 1≤(V h)^2 by nlinarith) up
  nlinarith only [B,c,a.eq,t]

lemma root_distance {S u h j : ℕ} (a : Setting S u h) (b : j ∈ group u) :
    z S (1020*u) ≤ z S j ∧
    z S j ≤ z S (1020*u)+1+8215*h*(j-1020*u) := by
  have hp := a.hp
  have up := a.up
  obtain ⟨le,lt⟩ := mem_Ico.mp b
  have stop : 1020*u ∈ group u := mem_Ico.mpr ⟨le_rfl,by omega⟩
  let d := j-1020*u
  have eq : j=1020*u+d := by unfold d; omega
  let t := z S (1020*u)
  have st : 2*(1020*u)*S+(1020*u)^2 < (t+1)^2 :=
    Nat.sqrt_lt'.mp (by unfold t z; omega)
  have low : 8175*V h*u≤t := (scale_bounds a stop).1
  have sq : (z S j)^2 ≤ 2*j*S+j^2 := Nat.sqrt_le' _
  have aux : 2*S+2040*u ≤ 2*t*(8215*h) := by
    have e := a.eq
    unfold V at low e
    nlinarith only [e,Nat.mul_le_mul_right h low,
      Nat.mul_le_mul_right u (show 1≤h^2 by nlinarith),Nat.zero_le u]
  constructor
  · apply Nat.sqrt_le_sqrt
    nlinarith only [Nat.mul_le_mul_right S le,Nat.pow_le_pow_left le 2]
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  change _ ≤ (t+1+8215*h*d)^2
  have save : d^2≤(8215*h*d)^2 :=
    Nat.pow_le_pow_left (by nlinarith only [Nat.mul_le_mul_right d hp, Nat.zero_le d]) 2
  rw [eq] at sq ⊢
  nlinarith only [sq,st,Nat.mul_le_mul_right d aux,save,Nat.zero_le (h*d)]

theorem in_band {S u h : ℕ} (a : Setting S u h) :
    region S (V h) (group u) ⊆ band S u h := by
  intro n hn
  obtain ⟨j,b,hj⟩ := mem_biUnion.mp hn
  have hp := a.hp
  have up := a.up
  have stop : 1020*u ∈ group u := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have fit := group_fit a
  obtain ⟨_,_,_,e⟩ := room (fit j b)
  obtain ⟨_,_,_,e'⟩ := room (fit _ stop)
  obtain ⟨d1,d2⟩ := root_distance a b
  obtain ⟨le,lt⟩ := mem_Ico.mp b
  have m : l S j≤l S (1020*u) := by
    rcases le.eq_or_lt with same|smaller
    · rw [same]
    have := spacing (fit _ stop) smaller
    omega
  have d3 : z S j+(j-1020*u)+3*V h≤z S (1020*u)+len u h := by
    have inc : 1+8215*h*(j-1020*u)+(j-1020*u)+3*V h≤len u h := by
      unfold V len
      nlinarith only [Nat.mul_le_mul_left h (show j-1020*u+1≤2*u by omega),
        Nat.mul_le_mul_left (j-1020*u) hp,Nat.zero_le (j-1020*u),hp]
    omega
  have d4 : len u h ≤ l S (1020*u) := by
    have hz := (scale_bounds a stop).1
    have big := (basic (fit _ stop)).2.2
    have aux : len u h ≤ 8175*V h*u := by
      unfold len V
      nlinarith only [Nat.zero_le (h*u)]
    omega
  have t : r S j = 2*S+j+z S j := rfl
  have t' : r S (1020*u) = 2*S+1020*u+z S (1020*u) := rfl
  simp only [wings,wingL,wingR,band,box,lo,hi,mem_union,mem_Ico] at hj ⊢
  omega

end Fold470

/-! ## Prime coverage and second moments -/

namespace Fold470
open Finset Wide470 Filter

def blanks (n d h : ℕ) := ((box n d).filter fun m => P m h=0).card
def crowded (n d h : ℕ) := (active (box n d) h).card
def test (n d h : ℕ) : Prop :=
  1288*d*squares (box n d) h < 2054*(total (box n d) h)^2

lemma counts (n d h : ℕ) : blanks n d h + crowded n d h = d := by
  have b := card_filter_add_card_filter_not (s:=box n d) (fun m => P m h=0)
  rw [box,Nat.card_Ico,Nat.add_sub_cancel_left] at b
  exact b

theorem two_intervals {k S u h : ℕ} (a : Setting S u h) (he : S+1=2^(k+1))
    (miss : Sparse k) :
    12256*(u*h) ≤ blanks (lo S u h) (len u h) h + blanks (hi S u h) (len u h) h := by
  have e := empty he (group_fit a) miss
  rw [group_card,show width (V h) h = 6128*h by unfold width V; omega] at e
  have d := card_le_card (filter_subset_filter (fun n => P n h=0) (in_band a))
  rw [band, filter_union] at d
  rw [show 12256*(u*h)=2*u*(6128*h) by ring]
  exact e.trans (d.trans (card_union_le _ _))

theorem crowded_bound {k S u h : ℕ} (a : Setting S u h) (he : S+1=2^(k+1))
    (miss : Sparse k) :
    crowded (lo S u h) (len u h) h + crowded (hi S u h) (len u h) h ≤ 20608*(u*h) := by
  have b := two_intervals a he miss
  have w := counts (lo S u h) (len u h) h
  have v := counts (hi S u h) (len u h) h
  have le : len u h = 16432*(u*h) := by unfold len; ring
  omega

lemma many_of_test {n d h : ℕ} (a : test n d h) : 1288*d < 2054*crowded n d h := by
  by_contra! e
  apply (Nat.not_le_of_lt a)
  have cs := Nat.mul_le_mul_left 2054 (variance (box n d) h)
  rw [← mul_assoc] at cs
  exact cs.trans (Nat.mul_le_mul_right _ e)

theorem one_side {k S u h : ℕ} (a : Setting S u h) (he : S+1=2^(k+1))
    (miss : Sparse k) :
    ¬test (lo S u h) (len u h) h ∨ ¬test (hi S u h) (len u h) h := by
  by_contra! both
  have p := many_of_test both.1
  have q := many_of_test both.2
  have c := crowded_bound a he miss
  have le : len u h = 16432*(u*h) := by unfold len; ring
  omega

def S₀ (k : ℕ) := 2^(k+1)-1
def U (k m : ℕ) := 2^(k-(2*m+36))
def H (m : ℕ) := 2^m
def valid (k m : ℕ) := 4 ≤ m ∧ 2*m+41 ≤ k
def both (k m : ℕ) : Prop :=
  let S := S₀ k
  let u := U k m
  let h := H m
  test (lo S u h) (len u h) h ∧ test (hi S u h) (len u h) h
def hits (k m : ℕ) :=
  let S := S₀ k
  let u := U k m
  let h := H m
  crowded (lo S u h) (len u h) h + crowded (hi S u h) (len u h) h

lemma S₀_eq (k : ℕ) : S₀ k+1=2^(k+1) :=
  Nat.sub_add_cancel (show 0<2^(k+1) by positivity)

theorem automatic {k m : ℕ} (b : valid k m) : Setting (S₀ k) (U k m) (H m) := by
  unfold valid at b
  refine ⟨?_,?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0<2) b.1
  · exact Nat.pow_le_pow_right (by decide : 0<2) (show 5≤k-(2*m+36) by omega)
  rw [S₀_eq]
  unfold V H U
  rw [show 32768=(2:ℕ)^15 from rfl,show 2048=(2:ℕ)^11 from rfl,
    ← pow_add,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

end Fold470

/-! ## Moving intervals and the adjoint identity -/

namespace Local470
open Finset Fold470 Wide470 Filter

def radius (u h : ℕ) := 2^38*(u*h)
def region (X D : ℕ) := Ico (X-D) (X+D)
noncomputable def centered (X D i : ℕ) : ℝ :=
  if i ∈ region X D then (if i.Prime then Real.log i else 0)-1 else 0
noncomputable def error (X D h n : ℕ) : ℝ :=
  ∑ i ∈ box n h, centered X D i
noncomputable def tent (X D h i : ℕ) : ℝ :=
  ∑ n ∈ range (X+D), if i ∈ box n h then error X D h n else 0
noncomputable def corr (X D h : ℕ) : ℝ :=
  ∑ i ∈ region X D, centered X D i * tent X D h i

lemma adjoint (X D h : ℕ) :
    corr X D h = ∑ n ∈ range (X+D), error X D h n ^ 2 := by
  unfold corr tent
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [mul_ite,mul_zero,← sum_filter]
  rw [← sum_mul]
  have sub : (region X D).filter (fun i => i ∈ box n h) ⊆ box n h :=
    fun i hi => (mem_filter.mp hi).2
  rw [sum_subset sub (by
    intro i hi ht
    have q : i ∉ region X D := fun he => ht (mem_filter.mpr ⟨he,hi⟩)
    simp [centered,q])]
  exact (sq _).symm

lemma weight_empty {X D h n : ℕ} (p : X-D ≤ n) (q : n+h≤X+D)
    (miss : P n h=0) : error X D h n ^ 2 = (h:ℝ)^2 := by
  have v : error X D h n = ∑ _i ∈ box n h, (-1:ℝ) := by
    apply sum_congr rfl
    intro i hi
    have bad : ¬ i.Prime := by
      intro pr
      exact (Nat.not_lt_of_ge miss.le) (card_pos.mpr
        ⟨i,mem_filter.mpr ⟨hi,pr⟩⟩)
    have mem : i ∈ region X D := by
      simp only [box,region,mem_Ico] at hi ⊢
      omega
    simp [centered,bad,mem]
  rw [v,sum_const,box,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]
  ring

lemma charge {X D h a d : ℕ} (left : X-D≤a) (right : a+d+h≤X+D) :
    (blanks a d h:ℝ)*(h:ℝ)^2 ≤ corr X D h := by
  rw [adjoint,blanks,← nsmul_eq_mul,← sum_const]
  let T := (box a d).filter fun n => P n h = 0
  have sub : T ⊆ range (X+D) := by
    intro n hn
    have b := mem_Ico.mp (mem_filter.mp hn).1
    rw [mem_range]
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=fun n => error X D h n^2)
    (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro n hn
  obtain ⟨r,s⟩ := mem_filter.mp hn
  rw [box,mem_Ico] at r
  exact (weight_empty (by omega) (by omega) s).ge

lemma location {S u h : ℕ} (g : Setting S u h) :
    let X := 2*(S+1)
    let D := radius u h
    let d := len u h
    X=D*h ∧ X-D≤lo S u h ∧ lo S u h+d+h≤X+D ∧
      X-D≤hi S u h ∧ hi S u h+d+h≤X+D := by
  have hp := g.hp
  have up := g.up
  have j : 1020*u ∈ group u := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have zhi := (scale_bounds g j).2
  have left := (room (group_fit g _ j)).2.2.2
  have u1 : u ≤ u*h := Nat.le_mul_of_pos_right _ (by omega)
  have h1 : h ≤ u*h := Nat.le_mul_of_pos_left _ (by omega)
  have eq : 2*(S+1)=radius u h*h := by rw [g.eq]; unfold radius V; ring
  have ld : len u h=16432*(u*h) := by unfold len; ring
  have zub : z S (1020*u)≤8185*2048*(u*h) := zhi.trans_eq (by unfold V; ring)
  dsimp only
  refine ⟨eq,?_⟩
  rw [ld]
  unfold lo hi r V radius
  rw [ld]
  omega

end Local470

/-! ## A sufficient local mean-square estimate -/

namespace Local470
open Finset Wide470 Fold470 Filter

theorem cost {k S u h : ℕ} (a : Setting S u h) (e : S+1=2^(k+1))
    (miss : Sparse k) :
    6128*((u:ℝ)*h)*(h:ℝ)^2 ≤ corr (2*(S+1)) (radius u h) h := by
  obtain ⟨_,l1,r1,l2,r2⟩ := location a
  have b := two_intervals a e miss
  have le : 6128*(u*h) ≤ blanks (lo S u h) (len u h) h ∨
      6128*(u*h) ≤ blanks (hi S u h) (len u h) h := by omega
  rcases le with left|right
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast left) (sq_nonneg _)).trans (charge l1 r1)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast right) (sq_nonneg _)).trans (charge l2 r2)

/-! ## Selecting failures of the quantitative bound

The range contains the original linear block and reaches 6 n^10 for large n.
Selecting a failure throughout this larger range lets the concentration
argument use arbitrarily small fixed ratios of n to the exponent. -/

/-- The target variance at exponent j and translate parameter n. -/
def AtScale (j n : ℕ) : Prop :=
  let h := H (j/3+n)
  let d := radius (U j (j/3+n)) h
  corr (2*(S₀ j+1)) d h ≤ (1/2^30:ℝ)*(d:ℝ)*(h:ℝ)^2

def Miss (n j : ℕ) : Prop :=
  3*2^64*n ≤ j ∧ j ≤ max (6*2^64*n) (6*n^10) ∧ (Sparse j ∨ ¬AtScale j n)

/-- At the manuscript's scales we need a vanishing coefficient. Use X/h
directly here, so the statement is independent of the matching construction. -/
def DecayingAtScale (j n : ℕ) : Prop :=
  let x := 2^(j+2)
  let h := H (j/3+n)
  let d := x / h
  corr x d h ≤ (100000044/(n:ℝ)^7)*(d:ℝ)*(h:ℝ)^2

def DecayMiss (n j : ℕ) : Prop :=
  3*2^64*n ≤ j ∧ 3*n^10 ≤ j ∧ j ≤ 6*n^10 ∧ ¬DecayingAtScale j n

/- Prioritize the original failures. Once those have been excluded, the
same analytic estimates test a failure of the stronger polynomial bound. -/
open scoped Classical in
noncomputable def k (n : ℕ) :=
  if h : ∃ j, Miss n j then Classical.choose h
  else if g : ∃ j, DecayMiss n j then Classical.choose g
  else 3*2^64*n

lemma k_bounds (n : ℕ) : 3*2^64*n ≤ k n ∧ k n ≤ max (6*2^64*n) (6*n^10) := by
  unfold k
  split
  · next h =>
      obtain ⟨hl,hu,_⟩ := Classical.choose_spec h
      exact ⟨hl,hu⟩
  split
  · next g =>
      obtain ⟨hl,_,hu,_⟩ := Classical.choose_spec g
      exact ⟨hl,hu.trans (le_max_right _ _)⟩
  · omega

lemma polynomial_cap {n : ℕ} (a : 1000 ≤ n) : k n ≤ 6*n^10 := by
  have b : 2^64 ≤ n^9 := (by decide : 2^64 ≤ (1000:ℕ)^9).trans (Nat.pow_le_pow_left a 9)
  apply (k_bounds n).2.trans
  apply max_le _ le_rfl
  rw [pow_succ n 9,mul_assoc]
  exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ b)

lemma no_miss {n : ℕ} (ok : ¬(Sparse (k n) ∨ ¬AtScale (k n) n)) :
    ¬∃ j, Miss n j := by
  intro h
  apply ok
  rw [k,dite_eq_left h]
  exact (Classical.choose_spec h).2.2

lemma no_decay_miss {n : ℕ} (ok : ¬(Sparse (k n) ∨ ¬AtScale (k n) n))
    (small : 3*n^10 ≤ k n → DecayingAtScale (k n) n) :
    ¬∃ j, DecayMiss n j := by
  intro g
  rw [k,dite_eq_right (no_miss ok),dite_eq_left g] at small
  obtain ⟨_,lo,_,fail⟩ := Classical.choose_spec g
  exact fail (small lo)

theorem all_of_selected (h : ∀ᶠ n in atTop, ¬(Sparse (k n) ∨ ¬AtScale (k n) n)) :
    ∀ᶠ j in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      Erdos470.PrimitiveWeird (2^j*p*q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (6*2^64*(N+1))] with j hj
  by_contra miss
  let n := j / (3*2^64)
  exact no_miss (hN n (by unfold n; omega)) ⟨j,by unfold n; omega,by unfold n; omega,.inl miss⟩

/-- The residual exponent is 0, 1 or 2. -/
noncomputable def third (n : ℕ) := k n / 3

lemma third_bounds (n : ℕ) :
    2^64*n ≤ third n ∧ 3*third n ≤ k n ∧ k n ≤ 3*third n+2 := by
  have := k_bounds n
  unfold third
  omega

noncomputable def m (n : ℕ) := third n+n
noncomputable def X (n : ℕ) := 2^(k n+2)
noncomputable def side (n : ℕ) := H (m n)
noncomputable def D (n : ℕ) := X n / side n

lemma setup {n : ℕ} (a : 5≤n) :
    Setting (S₀ (k n)) (U (k n) (m n)) (side n) ∧
    X n=2*(S₀ (k n)+1) ∧ D n=radius (U (k n) (m n)) (side n) := by
  have v : valid (k n) (m n) := by
    have := third_bounds n
    unfold valid m
    omega
  have set := automatic v
  have x : X n=2*(S₀ (k n)+1) := by rw [X,S₀_eq,pow_succ _ (k n+1),mul_comm]
  have z : 0<side n := by unfold side H; positivity
  refine ⟨set,x,?_⟩
  rw [D,x,(location set).1,side]
  exact Nat.mul_div_cancel _ z

/-- The local variance estimate used by the all-exponents argument.
The unnormalised tent uses no divisions. -/
def LocalMeanSquare : Prop :=
  ∀ᶠ n in atTop,
    corr (X n) (D n) (side n) ≤ (1/2^30:ℝ)*(D n:ℝ)*(side n:ℝ)^2

theorem witness (analytic : LocalMeanSquare) :
    ∀ᶠ n in atTop, ¬(Sparse (k n) ∨ ¬AtScale (k n) n) := by
  filter_upwards [eventually_ge_atTop 5,analytic] with n a small
  obtain ⟨g,x,d⟩ := setup a
  rw [x,d] at small
  rintro (miss|bad)
  case inr => exact bad small
  have h := (cost g (S₀_eq _) miss).trans small
  have p : 0 < (U (k n) (m n):ℝ) := by exact_mod_cast (show 0<U (k n) (m n) by have := g.up; omega)
  have q : 0 < (side n:ℝ) := by exact_mod_cast (show 0<side n by have := g.hp; omega)
  unfold radius at h
  push_cast at h
  nlinarith only [h,show 0<(U (k n) (m n):ℝ)*(side n:ℝ)^3 by positivity]

theorem infinite (analytic : LocalMeanSquare) :
    Set.Infinite {n : ℕ | Erdos470.PrimitiveWeird n} := by
  apply Wide470.infinite
  rw [frequently_atTop]
  intro b
  obtain ⟨n,ok,a⟩ := ((witness analytic).and (eventually_ge_atTop b)).exists
  exact ⟨k n,by have := k_bounds n; omega,fun h => ok (.inl h)⟩

end Local470

/-! ## Finite inequalities for the bilinear estimate -/

namespace Local470
open Finset

noncomputable def rectangles {α β : Type} (I : Finset α) (J : Finset β)
    (F : α → β → ℝ) :=
  ∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ J, ∑ l ∈ J, F i j * F k j * F i l * F k l

lemma rect_expand {α β : Type} (I : Finset α) (J : Finset β) (F : α → β → ℝ) :
    rectangles I J F = ∑ i ∈ I, ∑ k ∈ I, (∑ j ∈ J, F i j * F k j)^2 := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma gram {α β : Type} (I : Finset α) (J : Finset β)
    (F : α → β → ℝ) (a : α → ℝ) :
    ∑ j ∈ J, (∑ i ∈ I, a i * F i j)^2 =
    ∑ z ∈ I ×ˢ I, (a z.1 * a z.2) * (∑ j ∈ J, F z.1 j * F z.2 j) := by
  simp_rw [mul_sum]
  rw [sum_comm (s:=I ×ˢ I)]
  apply sum_congr rfl
  intro j _
  rw [sq,sum_mul,sum_product]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by simp only; ring)

/-- Two applications of Cauchy-Schwarz, with no regularity of either coefficient. -/
theorem bilinear_fourth {α β : Type} (I : Finset α) (J : Finset β)
    (F : α → β → ℝ) (a : α → ℝ) (b : β → ℝ) :
    (∑ j ∈ J, b j * ∑ i ∈ I, a i * F i j)^4 ≤
      (∑ j ∈ J, b j ^ 2)^2 * (∑ i ∈ I, a i ^ 2)^2 * rectangles I J F := by
  have one := sum_mul_sq_le_sq_mul_sq J b (fun j => ∑ i ∈ I, a i * F i j)
  have two := sum_mul_sq_le_sq_mul_sq (I ×ˢ I) (fun z => a z.1 * a z.2)
    (fun z => ∑ j ∈ J, F z.1 j * F z.2 j)
  rw [← gram] at two
  have e : (∑ z ∈ I ×ˢ I, (a z.1 * a z.2)^2) = (∑ i ∈ I, a i ^ 2)^2 := by
    rw [sq (∑ i ∈ I, a i ^ 2),sum_mul,sum_product]
    exact sum_congr rfl (fun i _ => by rw [mul_sum]; simp only [mul_pow])
  rw [e,sum_product,← rect_expand] at two
  have g := pow_le_pow_left₀ (sq_nonneg _) one 2
  rw [← pow_mul,mul_pow] at g
  rw [mul_assoc]
  exact g.trans (mul_le_mul_of_nonneg_left two (sq_nonneg _))

/-- Control shifted rectangles by the third Gowers energy, in its sum-of-squares form. -/
theorem shift_energy {α : Type} [DecidableEq α] (I : Finset α) (count : α → ℝ)
    (R : α → ℝ) (C : ℝ) (h : ∀ i ∈ I, 0 ≤ count i ∧ count i ≤ C) :
    (∑ i ∈ I, count i * |R i|)^2 ≤
      (C * ∑ i ∈ I, count i) * (∑ i ∈ I, R i ^ 2) := by
  have g := sum_mul_sq_le_sq_mul_sq I count (fun i => |R i|)
  simp only [sq_abs] at g
  apply g.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

end Local470

/-! ## Counting near-integral slopes -/

namespace Local470
open Finset

/-- On one block of origins, equal nearest integers force small separation. -/
lemma slope_change {M V W r : ℝ} (m : 0<M) (a : M≤V) (b : V≤W) (c : W≤2*M)
    (p : 0<r) : r*(W-V) ≤ (r/V^2-r/W^2)*(8*M^3) := by
  have v := m.trans_le a
  have w := v.trans_le b
  have vw : V^2*W^2 ≤ (2*M)^2*(2*M)^2 :=
    mul_le_mul (pow_le_pow_left₀ v.le (b.trans c) 2) (pow_le_pow_left₀ w.le c 2)
      (sq_nonneg _) (sq_nonneg _)
  have size : V^2*W^2 ≤ (W+V)*(8*M^3) := by
    refine vw.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 2*M≤W+V by linarith) (show (0:ℝ)≤M^3 by positivity)]
  have g := mul_le_mul_of_nonneg_left size (mul_nonneg p.le (sub_nonneg.mpr b))
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<V^2*W^2 by positivity)
  have eq : (r/V^2-r/W^2)*(V^2*W^2)=r*(W-V)*(W+V) := by field_simp; ring
  calc
    _ ≤ r*(W-V)*((W+V)*(8*M^3)) := g
    _ = _ := by rw [← mul_assoc,← eq]; ring

/-- Count resonant members of the progression of block starts v i = start + i U.
C is any strict integer upper bound for nearest-integer labels and H any
positive integer with 16 δ M^3 < r U H. Here r denotes the numerator frequency
multiplied by X. -/
theorem resonance_count {M U r δ start : ℝ} {C H : ℕ}
    (T : Finset ℕ) (label : ℕ → ℕ) (m : 0<M) (u : 0<U) (p : 0<r)
    (small : 16*δ*M^3 < r*U*H)
    (all : ∀ i ∈ T, let v := start + (i:ℝ)*U
      M≤v ∧ v≤2*M ∧ label i<C ∧ |r/v^2-(label i:ℝ)| ≤ δ) :
    T.card ≤ C*H := by
  let code := fun i => (label i,i%H)
  have far (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (ij : i<j)
      (same : code i=code j) : False := by
    obtain ⟨il,_,_,it⟩ := all i hi
    obtain ⟨_,jr,_,jt⟩ := all j hj
    have lab : label i=label j := (Prod.mk.inj same).1
    have rem : i%H=j%H := (Prod.mk.inj same).2
    have sep : i+H ≤ j := by
      have l := Nat.mod_add_div i H
      have s := Nat.mod_add_div j H
      have d : i/H < j/H := by
        by_contra! h
        have := Nat.mul_le_mul_left H h
        omega
      have z := Nat.mul_le_mul_left H (show i/H+1≤j/H from d)
      rw [mul_add,mul_one] at z
      omega
    let V := start+(i:ℝ)*U
    let W := start+(j:ℝ)*U
    have sep' : (i:ℝ)+H ≤ j := by exact_mod_cast sep
    have gap : U*H≤W-V := by
      unfold V W
      linarith only [mul_le_mul_of_nonneg_right sep' u.le]
    have close : r/V^2-r/W^2≤2*δ := by
      rw [lab] at it
      unfold V W
      linarith only [(abs_le.mp it).2,(abs_le.mp jt).1]
    have ord : V≤W := sub_nonneg.mp ((by positivity : 0≤U*(H:ℝ)).trans gap)
    have z := (slope_change m il ord jr p).trans
      (mul_le_mul_of_nonneg_right close (by positivity))
    nlinarith only [z,small,mul_le_mul_of_nonneg_left gap p.le]
  by_cases z : T = ∅
  · simp [z]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr z
  have d : 0≤δ := (abs_nonneg _).trans (all i hi).2.2.2
  have hp : 0<H := by
    by_contra! bad
    rw [show H=0 by omega,Nat.cast_zero,mul_zero] at small
    exact (by positivity : 0≤16*δ*M^3).not_gt small
  have sub : T.image code ⊆ range C ×ˢ range H := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (all j hj).2.2.1,mem_range.mpr (Nat.mod_lt j hp)⟩
  have inj : Set.InjOn code T := by
    intro j hj k hk e
    rcases Nat.lt_trichotomy j k with lt|eq|gt
    · exact (far _ _ hj hk lt e).elim
    · exact eq
    exact (far _ _ hk hj gt e.symm).elim
  have bound := card_le_card sub
  rw [card_image_iff.mpr inj,card_product,card_range,card_range] at bound
  exact bound

end Local470

/-! ## Concentration in one shift square -/

namespace Local470
open Finset

/-- A positive shift triple uses m for the row and d,e for absolute differences.
It is enough to count one sign pattern in one square. -/
structure Triple where
  m : ℕ
  d : ℕ
  e : ℕ

namespace Triple

def InTile (v : Triple) (X a b ρ : ℕ) : Prop :=
  a*v.m ≤ v.d*X ∧ v.d*X < (a+ρ)*v.m ∧ b ≤ v.e*v.m ∧ v.e*v.m < b+ρ

lemma product_range {v : Triple} {X a b ρ : ℕ} (_p : 0<v.m) (q : 0<v.e)
    (t : v.InTile X a b ρ) :
    a*b ≤ v.d*v.e*X ∧ v.d*v.e*X < (a+ρ)*(b+ρ) := by
  obtain ⟨l,r,s,u⟩ := t
  constructor
  · calc
      _ ≤ a*(v.e*v.m) := Nat.mul_le_mul_left _ s
      _ = v.e*(a*v.m) := by ring
      _ ≤ v.e*(v.d*X) := Nat.mul_le_mul_left _ l
      _ = _ := by ring
  calc
    _ = v.e*(v.d*X) := by ring
    _ < v.e*((a+ρ)*v.m) := Nat.mul_lt_mul_of_pos_left r q
    _ = (a+ρ)*(v.e*v.m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ u.le

lemma same_product {v w : Triple} {X a b ρ : ℕ}
    (thin : (a+ρ)*(b+ρ) ≤ a*b+X)
    (p : 0<v.m) (q : 0<v.e) (t : v.InTile X a b ρ)
    (p' : 0<w.m) (q' : 0<w.e) (t' : w.InTile X a b ρ) :
    v.d*v.e=w.d*w.e := by
  have g := product_range p q t
  have g' := product_range p' q' t'
  rcases Nat.lt_trichotomy (v.d*v.e) (w.d*w.e) with l | c | r
  · have z := Nat.mul_le_mul_right X (show v.d*v.e+1≤w.d*w.e from l)
    rw [add_mul,one_mul] at z
    omega
  · exact c
  have z := Nat.mul_le_mul_right X (show w.d*w.e+1≤v.d*v.e from r)
  rw [add_mul,one_mul] at z
  omega

/-- Once e is known, the position of m is determined by this short offset. -/
lemma offset {v : Triple} {X a b ρ E : ℕ} (p : 0<E) (q : E≤v.e)
    (t : v.InTile X a b ρ) :
    b/v.e ≤ v.m ∧ v.m-b/v.e < ρ/E+2 := by
  have l := t.2.2.1
  have r := t.2.2.2
  have ep : 0<v.e := by omega
  have left : b/v.e ≤ v.m := by
    apply Nat.le_of_mul_le_mul_left _ ep
    rw [mul_comm]
    exact (Nat.div_mul_le_self _ _).trans l
  refine ⟨left,?_⟩
  have k := Nat.mod_add_div b v.e
  have h := Nat.mod_lt b ep
  have s := Nat.mod_add_div ρ E
  have d := Nat.mod_lt ρ p
  have z : ρ < v.e*(ρ/E+1) := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ q)
    rw [mul_add,mul_one]
    omega
  have le : v.m < b/v.e+(ρ/E+2) := by
    apply Nat.lt_of_mul_lt_mul_left
    rw [mul_add,mul_add]
    nlinarith only [k,h,z,r]
  omega

theorem tile_count (T : Finset Triple) {X a b ρ E R : ℕ}
    (thin : (a+ρ)*(b+ρ) ≤ a*b+X) (p : 0<E)
    (all : ∀ v ∈ T, 0<v.m ∧ 0<v.d ∧ E≤v.e ∧ v.InTile X a b ρ ∧
      (v.d*v.e).divisors.card ≤ R) :
    T.card ≤ R*(ρ/E+2) := by
  rcases T.eq_empty_or_nonempty with z|⟨w,hw⟩
  · simp [z]
  obtain ⟨pw,dw,ew,tw,bw⟩ := all w hw
  have fixed (v : Triple) (hv : v ∈ T) : v.d*v.e=w.d*w.e := by
    obtain ⟨pv,_,ev,tv,_⟩ := all v hv
    exact same_product thin pv (p.trans_le ev) tv pw (p.trans_le ew) tw
  let code := fun v : Triple => (v.d,v.m-b/v.e)
  have incl : T.image code ⊆ (w.d*w.e).divisors ×ˢ range (ρ/E+2) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨_,dv,ev,tv,_⟩ := all v hv
    have ep := p.trans_le ev
    rw [← fixed v hv]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.dvd_mul_right _ _,ne_of_gt (Nat.mul_pos dv ep)⟩,
      mem_range.mpr (offset p ev tv).2⟩
  have inj : Set.InjOn code (T:Set Triple) := by
    intro v hv u hu e
    obtain ⟨_,dv,ev,tv,_⟩ := all v hv
    obtain ⟨_,_,eu,tu,_⟩ := all u hu
    have d : v.d=u.d := (Prod.mk.inj e).1
    have l : v.m-b/v.e=u.m-b/u.e := (Prod.mk.inj e).2
    have f := (fixed v hv).trans (fixed u hu).symm
    rw [← d] at f
    have t := Nat.eq_of_mul_eq_mul_left dv f
    have x := (offset p ev tv).1
    have y := (offset p eu tu).1
    rw [t] at x l
    have m : v.m=u.m := by omega
    cases v
    cases u
    simp only at d t m
    congr
  have h := card_le_card incl
  rw [card_image_iff.mpr inj,card_product,card_range] at h
  exact h.trans (Nat.mul_le_mul_right _ bw)

end Triple
end Local470
