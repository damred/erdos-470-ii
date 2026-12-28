/-
Erdős 470(ii). Compare a short real interval to the integer scales used by the sieve.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Critical.Sieve

@[expose] public section

namespace Erdos470.Critical
open Finset Upper

variable {x : ℝ} {K k : ℕ}

noncomputable def bandPairs (x : ℝ) (k : ℕ) :=
  (pairs x k).filter (fun t => x - x^((7:ℝ)/9) < ((2^k*t.1*t.2:ℕ):ℝ))

theorem local_sum (hx : 0 ≤ x) (hi : x < 8^(K+1)) :
    (P x:ℝ) - P (x - x^((7:ℝ)/9)) ≤
      ∑ k ∈ range (K+1), ((bandPairs x k).card:ℝ) := by
  let z := x - x^((7:ℝ)/9)
  have le : z ≤ x := sub_le_self _ (Real.rpow_nonneg hx _)
  have fin := familyUpTo_finite x
  rw [← Nat.cast_sub (P_mono le),P,P,← Set.ncard_sdiff' (familyUpTo_mono le) fin,
    Set.ncard_eq_toFinset_card _ fin.sdiff]
  apply by_labels _ (fun n k => ∃ t ∈ bandPairs x k, n = 2^k*t.1*t.2)
  · intro n hn
    have h : n ∈ familyUpTo x \ familyUpTo z := by simpa using hn
    have gt : z < n := lt_of_not_ge fun b => h.2 ⟨b,h.1.2⟩
    obtain ⟨hx',w,k,p,q,_,hp,hq,g,l,rfl⟩ := h.1
    have ok : (p,q) ∈ pairs x k := mem_pairs.mpr ⟨⟨hp,hq,g,l,w⟩,hx'⟩
    exact ⟨k,mem_range.mpr (Nat.lt_succ_of_le (exponent hi ok)),(p,q),
      mem_filter.mpr ⟨ok,gt⟩,rfl⟩
  intro k _ A hA
  exact Nat.cast_le.mpr (unique_label (bandPairs x k) (fun n t => n = 2^k*t.1*t.2)
    hA fun _ _ _ _ a b => a.trans b.symm)

lemma width (hx : 0 ≤ x) (hi : x < 8^(K+1)) {N : ℕ} (u : 3*(K+1)*7 ≤ N*9) :
    x^((7:ℝ)/9) ≤ (2:ℝ)^N := by
  apply (Real.rpow_le_rpow hx hi.le (by norm_num : (0:ℝ) ≤ 7/9)).trans
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) N]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 9)]
  exact_mod_cast u

lemma make_scale (big : 1000 ≤ K) (near : 31*K ≤ 32*k) :
    Scale (threshold k) (8^(K-k)) (2^(k/3)) (K/120) := by
  have t := threshold_eq k
  refine ⟨by positivity,?_,?_,?_,by omega,?_⟩
  · rw [show (128:ℕ) = 2^7 by rfl,show (8:ℕ) = 2^3 by rfl,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show k/3*3 ≤ k by omega)).trans (threshold_low k)
  · rw [show (8:ℕ) = 2^3 by rfl,← pow_mul,← pow_add]
    exact (show threshold k ≤ 2^(k+1) by omega).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [show (8:ℕ) = 2^3 by rfl,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

lemma in_band (big : 1000 ≤ K) (lo : (8:ℝ)^K ≤ x) (hi : x < 8^(K+1))
    (le : k ≤ K) {p q : ℕ} (h : (p,q) ∈ bandPairs x k) :
    Counting.ValidPair k (p,q) ∧ Band (threshold k) (8^(K-k)) q := by
  obtain ⟨b,l⟩ := mem_filter.mp h
  obtain ⟨v,u⟩ := mem_pairs.mp b
  change x - x^((7:ℝ)/9) < ((2^k*p*q:ℕ):ℝ) at l
  change ((2^k*p*q:ℕ):ℝ) ≤ x at u
  have hl := width ((by positivity : 0 ≤ (8:ℝ)^K).trans lo) hi (N:=3*K-1) (by omega)
  have half : (2:ℝ)^(3*K-1)*2 = 8^K := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega),show (8:ℝ) = 2^3 by norm_num,← pow_mul]
  have low : (8:ℕ)^K ≤ 2*(2^k*p*q) := by
    exact_mod_cast (show (8:ℝ)^K ≤ 2*((2^k*p*q:ℕ):ℝ) by linarith only [lo,l,hl,half])
  have high : 2^k*p*q ≤ (8:ℕ)^(K+1) := by exact_mod_cast u.trans hi.le
  have dec : (8:ℕ)^K = (2^k)^3*8^(K-k) := by
    rw [← pow_mul,mul_comm k, pow_mul,show (2:ℕ)^3 = 8 by rfl,← pow_add,Nat.add_sub_of_le le]
  rw [dec] at low
  rw [pow_succ,dec] at high
  obtain ⟨r,E,a⟩ := necessary (threshold_eq k) v
  have t := threshold_eq k
  rw [pow_succ] at t
  have tm := threshold_low k
  have ml : threshold k ≤ p := by have := a.gap; omega
  have mu : p ≤ 4*2^k := by have := a.gap; have := a.small; omega
  refine ⟨v,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (2^k:ℕ)^2)
    calc
      _ ≤ (2^k)^2*(2*2^k*8^(K-k)) := by gcongr; omega
      _ = 2*((2^k)^3*8^(K-k)) := by ring
      _ ≤ 2*(2*(2^k*p*q)) := Nat.mul_le_mul_left _ low
      _ ≤ 2*(2*(2^k*(4*2^k)*q)) := by gcongr
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (2^k:ℕ)^2)
    calc
      _ = 2^k*2^k*q := by ring
      _ ≤ 2^k*p*q := by gcongr; exact tm.trans ml
      _ ≤ (2^k)^3*8^(K-k)*8 := high
      _ = (2^k)^2*(8*2^k*8^(K-k)) := by ring
      _ ≤ _ := by gcongr

lemma together (hx : 0 ≤ x) (hi : x < 8^(K+1)) (le : k ≤ K)
    {t u : ℕ × ℕ} (ht : t ∈ bandPairs x k) (hu : u ∈ bandPairs x k) :
    Close (threshold k) (8^(K-k)) (2^(k/3)) t u := by
  have a := (mem_pairs.mp (mem_filter.mp ht).1).2
  have b := (mem_filter.mp hu).2
  have w := width hx hi (N:=k+(6+k/3+k+3*(K-k))) (by omega)
  rw [pow_add,pow_add _ (6+k/3+k),pow_add _ (6+k/3),pow_add _ 6,pow_mul,
    show (2:ℝ)^6 = 64 by norm_num,show (2:ℝ)^3 = 8 by norm_num] at w
  have h : 2^k*t.1*t.2 ≤ 2^k*u.1*u.2 + 2^k*(64*2^(k/3)*2^k*8^(K-k)) := by
    push_cast at a b
    exact_mod_cast (show (2:ℝ)^k*t.1*t.2 ≤ 2^k*u.1*u.2 + 2^k*(64*2^(k/3)*2^k*8^(K-k))
      by linarith only [a,b,w])
  unfold Close
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^k)
  rw [← mul_assoc,mul_add,← mul_assoc]
  apply h.trans
  have := threshold_low k
  gcongr

lemma near_count (big : 1000 ≤ K) (lo : (8:ℝ)^K ≤ x) (hi : x < 8^(K+1))
    (le : k ≤ K) (near : 31*K ≤ 32*k) :
    ((bandPairs x k).card:ℝ) ≤ 3092376453120*(2:ℝ)^k/((K/120:ℕ):ℝ)^2 := by
  have hx : 0 ≤ x := le_trans (by positivity) lo
  apply (at_exponent (S:=bandPairs x k) (make_scale big near) (threshold_eq k)
    (fun _ h => in_band big lo hi le h) (fun _ h _ g => together hx hi le h g)).trans
  push_cast
  rw [← pow_mul]
  gcongr
  · norm_num
  · omega

end Erdos470.Critical

/-! ## Sum over all possible exponents -/

namespace Erdos470
open Finset Filter Upper

namespace Critical
variable {x : ℝ} {K k : ℕ}

/-- A polynomial loss in the distance from the last exponent is summable. -/
lemma sum_cube (K : ℕ) :
    ∑ k ∈ range (K+1), (2:ℝ)^k*((K:ℝ)+1-k)^3 ≤ 52*2^K := by
  let f (n : ℕ) := (K:ℝ)+1-n
  have aux (n : ℕ) (hn : n ≤ K+1) :
      ∑ k ∈ range n, (2:ℝ)^k*(f k)^3 ≤ 2^n*((f n)^3+6*(f n)^2+18*f n+26) := by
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

/-- Use the individual sieve estimate near the last exponent. For lower
exponents the elementary estimate suffices, even after losing both logs. -/
lemma cost (big : 1000 ≤ K) (lo : (8:ℝ)^K ≤ x) (hi : x < 8^(K+1)) (le : k ≤ K) :
    ((bandPairs x k).card:ℝ)*(K+1)^2 ≤ 10^18*((2:ℝ)^k*((K:ℝ)+1-k)^3) := by
  have kl : (k:ℝ) ≤ K := Nat.cast_le.mpr le
  have d : 1 ≤ (K:ℝ)+1-k := by linarith
  by_cases near : 31*K ≤ 32*k
  · have mp : (0:ℝ) < (K/120:ℕ) := by exact_mod_cast (show 0 < K/120 by omega)
    have h := (le_div_iff₀ (pow_pos mp 2)).mp (near_count big lo hi le near)
    have f : (K:ℝ)+1 ≤ 240*(K/120:ℕ) := by exact_mod_cast (show K+1 ≤ 240*(K/120) by omega)
    calc
      _ ≤ ((bandPairs x k).card:ℝ)*(240*((K/120:ℕ):ℝ))^2 := by gcongr
      _ = ((bandPairs x k).card*((K/120:ℕ):ℝ)^2)*240^2 := by ring
      _ ≤ 3092376453120*(2:ℝ)^k*240^2 := mul_le_mul_of_nonneg_right h (by norm_num)
      _ ≤ 10^18*((2:ℝ)^k*1) := by linarith only [show (0:ℝ) ≤ 2^k by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (one_le_pow₀ d) (by positivity)) (by norm_num)
  · have t : 32*(k:ℝ) ≤ 31*K := by exact_mod_cast (le_of_not_ge near)
    have f : (K:ℝ)+1 ≤ 33*((K:ℝ)+1-k) := by linarith
    have g : (k:ℝ)+2 ≤ 33*((K:ℝ)+1-k) := by linarith
    have h : (bandPairs x k).card ≤ W k := (card_filter_le _ _).trans (pairs_le x k)
    calc
      _ ≤ (68*(2:ℝ)^k*(k+2))*(K+1)^2 := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr h).trans (W_elementary_upper k)) (by positivity)
      _ ≤ (68*(2:ℝ)^k*(33*((K:ℝ)+1-k)))*(33*((K:ℝ)+1-k))^2 := by gcongr
      _ = (68*33^3)*((2:ℝ)^k*((K:ℝ)+1-k)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num)
        (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans d) _))

lemma total (big : 1000 ≤ K) (lo : (8:ℝ)^K ≤ x) (hi : x < 8^(K+1)) :
    ((P x:ℝ) - P (x - x^((7:ℝ)/9)))*(K+1)^2 ≤ 10^18*(52*(2:ℝ)^K) := by
  apply (mul_le_mul_of_nonneg_right (local_sum (le_trans (by positivity) lo) hi)
    (sq_nonneg ((K:ℝ)+1))).trans
  rw [sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_cube K) (show (0:ℝ) ≤ 10^18 by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun k hk => cost big lo hi (Nat.le_of_lt_succ (mem_range.mp hk))

end Critical

/-- At the critical exponent, every interval loses at least one further logarithm
compared with the global order of magnitude of P. -/
theorem P_critical_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      (P x:ℝ) - P (x - x^((7:ℝ)/9)) ≤ C*x^((1:ℝ)/3)/(Real.log x)^2 := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 8)
  refine ⟨10^18*52*(Real.log 8)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((8:ℝ)^1000),eventually_gt_atTop 1] with x hx hx'
  obtain ⟨K,lo,hi⟩ := exists_nat_pow_near hx'.le (by norm_num : (1:ℝ) < 8)
  have large : 1000 ≤ K := by
    by_contra! hK
    exact hi.not_ge ((pow_le_pow_right₀ (by norm_num) (show K+1 ≤ 1000 by omega)).trans hx)
  have logs := Real.log_le_log (zero_lt_one.trans hx') hi.le
  rw [Real.log_pow,Nat.cast_succ] at logs
  have l := Real.log_pos hx'
  have pos : 0 ≤ (P x:ℝ) - P (x - x^((7:ℝ)/9)) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (P_mono (sub_le_self _
      (Real.rpow_nonneg (zero_le_one.trans hx'.le) _))))
  rw [le_div_iff₀ (pow_pos l 2)]
  calc
    _ ≤ ((P x:ℝ) - P (x - x^((7:ℝ)/9)))*(((K:ℝ)+1)*Real.log 8)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le logs 2) pos
    _ ≤ (10^18*(52*(2:ℝ)^K))*(Real.log 8)^2 := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Critical.total large lo hi) (sq_nonneg _)
    _ = 10^18*52*(Real.log 8)^2*2^K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_lower lo) (by positivity)

end Erdos470

#print axioms Erdos470.P_critical_upper
