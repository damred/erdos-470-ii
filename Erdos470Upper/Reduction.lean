/-
Erdős 470(ii). Summing over exponents and reducing the matching bound to long runs.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.SingleSieve

@[expose] public section

namespace Erdos470.Upper
open Finset Filter
open scoped Classical

variable {k K m : ℕ} {x : ℝ}

/-- The threshold at exponent k. -/
def threshold (k : ℕ) := 2^(k+1)-1

lemma threshold_eq (k : ℕ) : threshold k + 1 = 2^(k+1) :=
  Nat.sub_add_cancel Nat.one_le_two_pow

lemma threshold_low (k : ℕ) : 2^k ≤ threshold k := by
  have t := threshold_eq k
  rw [pow_succ] at t
  have : 1 ≤ 2^k := Nat.one_le_two_pow
  omega

lemma threshold_high (k : ℕ) : (threshold k:ℝ) ≤ 2*2^k := by
  have t := threshold_eq k
  rw [pow_succ] at t
  exact_mod_cast (show threshold k ≤ 2*2^k by omega)

lemma scale_room (le : 28*m ≤ k) :
    (m*m*(8^m)^4)^2 ≤ threshold k ∧ 8^m ≤ threshold k := by
  have low := threshold_low k
  have c : m ≤ 2^m := (Nat.lt_two_pow_self (n:=m)).le
  have e : (8:ℕ)^m = 2^(3*m) := by rw [pow_mul]; rfl
  constructor
  · calc
      _ ≤ (2^m*2^m*(8^m)^4)^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul c c)) _
      _ = 2^(28*m) := by
        rw [e,← pow_mul,← pow_add,← pow_add,← pow_mul]
        congr 1
        omega
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) le).trans low
  · rw [e]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 3*m ≤ k)).trans low

/-- All pairs with at least two rows, with no restriction on the size. -/
theorem long_uniform {S : Finset (ℕ × ℕ)} (a : ∀ t ∈ S, Many (threshold k) t) :
    (S.card:ℝ) ≤ 700000*2^k := by
  have hi : threshold k ≤ 2^(k+1) := by have := threshold_eq k; omega
  have pos : 0 < threshold k := lt_of_lt_of_le (by positivity) (threshold_low k)
  have size := threshold_high k
  by_cases hk : k < 512
  · refine (many_count pos hi a).trans ?_
    have le : (k:ℝ) ≤ 512 := by exact_mod_cast hk.le
    rw [Nat.cast_succ]
    calc
      _ ≤ 32*(2*2^k:ℝ)*(512+1+1) := by gcongr
      _ ≤ _ := by linarith only [show (0:ℝ) < 2^k by positivity]
  let m := k/64
  have large : 8 ≤ m := by unfold m; omega
  obtain ⟨room,z⟩ := scale_room (m:=m) (k:=k) (by unfold m; omega)
  apply (many_sieved hi large room z a).trans
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have le : (k:ℝ)+1+1 ≤ 74*m := by exact_mod_cast (show k+1+1 ≤ 74*m by unfold m; omega)
  rw [Nat.cast_succ,div_le_iff₀ mp]
  calc
    _ ≤ 4624*(2*2^k:ℝ)*(74*m) := by gcongr
    _ ≤ _ := by linarith only [show (0:ℝ) ≤ 2^k*(m:ℝ) by positivity]

noncomputable def singles (x : ℝ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (pairs x k).filter (Short (threshold k))

noncomputable def others (x : ℝ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (pairs x k).filter (fun t => ¬Short (threshold k) t)

lemma others_long (x : ℝ) (k : ℕ) : ∀ t ∈ others x k, Many (threshold k) t := by
  intro t ht
  obtain ⟨pair,no⟩ := mem_filter.mp ht
  exact (dichotomy (threshold_eq k) (mem_pairs.mp pair).1).resolve_left no

lemma singles_cost (large : 512 ≤ K) (size : x < 8^(K+1)) (le : k ≤ K) :
    ((singles x k).card:ℝ)*(K+1) ≤ 50000*(2:ℝ)^k*((K:ℝ)+1-k)^2 := by
  let m := K/64
  have one : 1 ≤ (K:ℝ)+1-k := by
    have le' : (k:ℝ) ≤ K := by exact_mod_cast le
    linarith
  by_cases near : 8 ≤ m ∧ 12*m + 3*(K-k) + 5 ≤ k
  · have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h := short_sieved (S:=singles x k) near.1 near.2 (threshold_eq k) size le
      (fun t ht => ⟨(mem_filter.mp ht).2,(mem_pairs.mp (mem_filter.mp ht).1).2⟩)
    have low : (K:ℝ)+1 ≤ 72*(m:ℝ) := by
      exact_mod_cast (show K+1 ≤ 72*m by unfold m at *; omega)
    rw [Nat.cast_sub le] at h
    have s := threshold_high k
    calc
      _ ≤ (3*((K:ℝ)-k)+6)*(48*threshold k/(m:ℝ))*(72*m) :=
        mul_le_mul h low (by positivity) ((Nat.cast_nonneg _).trans h)
      _ = 3456*(threshold k:ℝ)*(3*((K:ℝ)-k)+6) := by field_simp; ring
      _ ≤ 3456*(2*(2:ℝ)^k)*(6*((K:ℝ)+1-k)^2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left s (by norm_num)) _ _ (by positivity)
        · nlinarith
        · linarith
      _ ≤ _ := by linarith only [show (0:ℝ) ≤ 2^k*((K:ℝ)+1-k)^2 by positivity]
  · have bound : K+1 ≤ 8*(K+1-k) := by unfold m at near; omega
    have bd : (K:ℝ)+1 ≤ 8*((K:ℝ)+1-k) := by
      have e : (K:ℝ)+1 ≤ 8*((K+1-k:ℕ):ℝ) := by exact_mod_cast bound
      rwa [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at e
    have coarse : ((singles x k).card:ℝ) ≤ 68*(2:ℝ)^k*(k+2) :=
      (Nat.cast_le.mpr ((card_filter_le _ _).trans (pairs_le x k))).trans (W_elementary_upper k)
    have d : (k:ℝ)+2 ≤ 9*((K:ℝ)+1-k) := by linarith
    calc
      _ ≤ 68*(2:ℝ)^k*(9*((K:ℝ)+1-k))*(8*((K:ℝ)+1-k)) := by
        exact mul_le_mul (coarse.trans (mul_le_mul_of_nonneg_left d (by positivity))) bd
          (by positivity) (by
            have : 0 ≤ (K:ℝ)+1-k := by linarith
            positivity)
      _ ≤ _ := by linarith only [show (0:ℝ) ≤ 2^k*((K:ℝ)+1-k)^2 by positivity]

/-- Polynomial losses in the distance from the largest exponent can be
summed without introducing any further logarithmic factors. -/
lemma sum_sq (K : ℕ) :
    ∑ k ∈ range (K+1), (2:ℝ)^k*((K:ℝ)+1-k)^2 ≤ 12*2^K := by
  let f (n : ℕ) := (K:ℝ)+1-n
  have aux (n : ℕ) (hn : n ≤ K+1) :
      ∑ k ∈ range n, (2:ℝ)^k*(f k)^2 ≤ 2^n*((f n)^2+4*f n+6) := by
    induction n with
    | zero =>
      rw [sum_range_zero]
      have h : 0 ≤ f 0 := by unfold f; simp; positivity
      positivity
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      have e : f (n+1) = f n - 1 := by unfold f; push_cast; ring
      rw [e]
      exact (add_le_add (ih (by omega)) le_rfl).trans_eq (by ring)
  have h := aux (K+1) le_rfl
  rw [show f (K+1) = 0 by unfold f; push_cast; ring,pow_succ] at h
  exact h.trans_eq (by ring)

lemma singles_total (large : 512 ≤ K) (size : x < 8^(K+1)) :
    (∑ k ∈ range (K+1), ((singles x k).card:ℝ))*(K+1) ≤ 600000*2^K := by
  rw [sum_mul]
  calc
    _ ≤ ∑ k ∈ range (K+1), 50000*(2:ℝ)^k*((K:ℝ)+1-k)^2 :=
      sum_le_sum fun k hk => singles_cost large size (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = 50000*∑ k ∈ range (K+1), (2:ℝ)^k*((K:ℝ)+1-k)^2 := by
      simp only [mul_assoc,mul_sum]
    _ ≤ 50000*(12*2^K) := mul_le_mul_of_nonneg_left (sum_sq K) (by norm_num)
    _ = _ := by ring

theorem split_total (size : x < 8^(K+1)) :
    (P x:ℝ) ≤ (∑ k ∈ range (K+1), ((singles x k).card:ℝ)) +
      ∑ k ∈ range (K+1), ((others x k).card:ℝ) := by
  rw [← sum_add_distrib]
  apply (sum_pairs size).trans
  apply sum_le_sum
  intro k _
  rw [← Nat.cast_add,singles,others,card_filter_add_card_filter_not]

end Erdos470.Upper

namespace Erdos470
open Finset Filter Upper

theorem P_cuberoot_upper {x : ℝ} (hx : 1 ≤ x) :
    (P x:ℝ) ≤ 2000000*x^((1:ℝ)/3) := by
  obtain ⟨K,lo,hi⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 8)
  by_cases large : 512 ≤ K
  · have a := singles_total large hi
    have single : (∑ k ∈ range (K+1), ((singles x k).card:ℝ)) ≤ 600000*2^K :=
      (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ K+1 by simp)).trans a
    have other : (∑ k ∈ range (K+1), ((others x k).card:ℝ)) ≤ 1400000*2^K := by
      calc
        _ ≤ ∑ k ∈ range (K+1), 700000*(2:ℝ)^k := sum_le_sum fun k _ => long_uniform (others_long x k)
        _ ≤ 700000*2^(K+1) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (geometric _) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    exact (split_total hi).trans ((add_le_add single other).trans (by linarith only [root_lower lo]))
  · have bound := Real.log_le_log (by linarith : 0 < x) hi.le
    rw [Real.log_pow] at bound
    have b : ((K+1:ℕ):ℝ) ≤ 512 := by exact_mod_cast (show K+1 ≤ 512 by omega)
    have l : Real.log 8 ≤ 7 := by
      exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)).trans (by norm_num)
    have h : Real.log x + 2 ≤ 512*7+2 := by
      have := mul_le_mul b l (Real.log_nonneg (by norm_num)) (by norm_num)
      linarith
    have zero := Real.rpow_nonneg (show 0 ≤ x by linarith) ((1:ℝ)/3)
    exact (P_elementary_upper hx).trans
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans (by linarith only [zero]))

end Erdos470

#print axioms Erdos470.Upper.singles_total
#print axioms Erdos470.P_cuberoot_upper

/-! ## Reduction to the estimate for long runs -/

namespace Erdos470
open Finset Filter

namespace Upper

/-- Only longer runs remain. In particular there is no cutoff on p-M in
this statement and no uniformity in a real size parameter is required. -/
def LongEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (S : Finset (ℕ × ℕ)),
    (∀ a ∈ S, Many (threshold k) a) → (S.card:ℝ)*(k+1) ≤ C*2^k

lemma others_total {K : ℕ} (x : ℝ) {C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ (k : ℕ) (S : Finset (ℕ × ℕ)),
      (∀ a ∈ S, Many (threshold k) a) → (S.card:ℝ)*(k+1) ≤ C*2^k) :
    (∑ k ∈ range (K+1), ((others x k).card:ℝ))*(K+1) ≤ (C*12)*2^K := by
  rw [sum_mul]
  calc
    _ ≤ ∑ k ∈ range (K+1), C*((2:ℝ)^k*((K:ℝ)+1-k)^2) := by
      apply sum_le_sum
      intro k hk
      have le : (k:ℝ) ≤ K := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))
      have h := bound k _ (others_long x k)
      have fac : (K:ℝ)+1 ≤ (k+1)*((K:ℝ)+1-k)^2 := by
        have kn := Nat.cast_nonneg (α:=ℝ) k
        have d : 1 ≤ (K:ℝ)+1-k := by linarith
        calc
          _ ≤ (k+1)*((K:ℝ)+1-k) := by nlinarith
          _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      rw [← mul_assoc C]
      exact (mul_le_mul_of_nonneg_left fac (Nat.cast_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by positivity))
    _ ≤ C*(12*2^K) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_sq K) pos
    _ = _ := by ring

end Upper
open Upper

theorem P_upper_of_long (h : LongEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, (P x:ℝ) ≤ C*x^((1:ℝ)/3)/Real.log x := by
  obtain ⟨C,pos,bound⟩ := h
  refine ⟨(600000+C*12)*Real.log 8,
    mul_pos (by positivity) (Real.log_pos (by norm_num)),?_⟩
  filter_upwards [eventually_ge_atTop ((8:ℝ)^512),eventually_gt_atTop 1] with x hx hx'
  obtain ⟨K,lo,hi⟩ := exists_nat_pow_near hx'.le (by norm_num : (1:ℝ) < 8)
  have large : 512 ≤ K := by
    by_contra! hK
    exact hi.not_ge ((pow_le_pow_right₀ (by norm_num) (show K+1 ≤ 512 by omega)).trans hx)
  have ub := (mul_le_mul_of_nonneg_right (split_total hi)
    (show (0:ℝ) ≤ K+1 by positivity))
  rw [add_mul] at ub
  have est := ub.trans (add_le_add (singles_total large hi) (others_total x pos bound))
  have logs := Real.log_le_log (zero_lt_one.trans hx') hi.le
  rw [Real.log_pow,Nat.cast_succ] at logs
  rw [le_div_iff₀ (Real.log_pos hx')]
  calc
    _ ≤ (P x:ℝ)*((K+1)*Real.log 8) := mul_le_mul_of_nonneg_left logs (by positivity)
    _ ≤ (600000*2^K+C*12*2^K)*Real.log 8 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right est (Real.log_nonneg (by norm_num))
    _ = (600000+C*12)*Real.log 8*2^K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_lower lo)
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

end Erdos470

#print axioms Erdos470.P_upper_of_long
