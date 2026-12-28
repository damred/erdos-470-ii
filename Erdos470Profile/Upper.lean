/-
Erdős 470(ii). The elementary upper bound for arbitrary short intervals.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Profile.Rows
public import Erdos470Critical.Upper

@[expose] public section

namespace Erdos470.Profile
open Finset Upper
variable {k K : ℕ} {x H : ℝ}

noncomputable def slice (x H : ℝ) (k : ℕ) :=
  (pairs x k).filter (fun t => x - H < ((2^k*t.1*t.2:ℕ):ℝ))

theorem local_sum (hx : 0 ≤ H) (hi : x < 8^(K+1)) :
    (P x:ℝ) - P (x - H) ≤
      ∑ k ∈ range (K+1), ((slice x H k).card:ℝ) := by
  let z := x - H
  have le : z ≤ x := sub_le_self _ hx
  have fin := familyUpTo_finite x
  rw [← Nat.cast_sub (P_mono le),P,P,← Set.ncard_sdiff' (familyUpTo_mono le) fin,
    Set.ncard_eq_toFinset_card _ fin.sdiff]
  apply by_labels _ (fun n k => ∃ t ∈ slice x H k, n = 2^k*t.1*t.2)
  · intro n hn
    have h : n ∈ familyUpTo x \ familyUpTo z := by simpa using hn
    have gt : z < n := lt_of_not_ge fun b => h.2 ⟨b,h.1.2⟩
    obtain ⟨hx',w,k,p,q,_,hp,hq,g,l,rfl⟩ := h.1
    have ok : (p,q) ∈ pairs x k := mem_pairs.mpr ⟨⟨hp,hq,g,l,w⟩,hx'⟩
    exact ⟨k,mem_range.mpr (Nat.lt_succ_of_le (exponent hi ok)),(p,q),
      mem_filter.mpr ⟨ok,gt⟩,rfl⟩
  intro k _ A hA
  exact Nat.cast_le.mpr (unique_label (slice x H k) (fun n t => n = 2^k*t.1*t.2)
    hA fun _ _ _ _ a b => a.trans b.symm)

noncomputable def root (k : ℕ) := (2:ℝ)^(k/3)

lemma root_sum (K : ℕ) : ∑ k ∈ range (K+1), root k ≤ 6*root K := by
  let f (k : ℕ) := root k+root (k+1)+root (k+2)
  have aux (n : ℕ) : ∑ k ∈ range n, root k ≤ f n := by
    induction n with
    | zero => rw [sum_range_zero]; unfold f root; positivity
    | succ k ih =>
      rw [sum_range_succ]
      have h : root (k+3) = root k*2 := by
        unfold root
        rw [show (k+3)/3=k/3+1 by omega,pow_succ]
      apply (add_le_add ih le_rfl).trans
      unfold f
      linarith only [h]
  apply (aux _).trans
  have cmp (i : ℕ) (u : i ≤ 3) : root (K+i) ≤ root K*2 := by
    unfold root
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold f
  linarith only [cmp 1 (by decide),cmp 2 (by decide),cmp 3 (by decide)]

lemma one_cost (big : 1000 ≤ K) (lo : (8:ℝ)^K ≤ x) (hi : x < 8^(K+1)) (le : k ≤ K)
    (hp : 0 ≤ H) (hw : H ≤ x^((7:ℝ)/9)) :
    ((slice x H k).card:ℝ) ≤ 10^12*(root k + root K^2*(H/8^K)*2^k) := by
  let D := (8:ℕ)^(K-k)
  let V := H/8^K*2^k
  let T := (2:ℝ)^k
  have hx : 0 ≤ x := le_trans (by positivity) lo
  have tp : 0 < T := by unfold T; positivity
  have dp : 0 < (D:ℝ) := by unfold D; positivity
  have vp : 0 ≤ V := by unfold V; positivity
  have dec : T^3*D = (8:ℝ)^K := by
    unfold D T
    push_cast
    rw [← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^3 = 8 by norm_num,← pow_add,Nat.add_sub_of_le le]
  have pay : T^2*D*V = H := by
    unfold V
    rw [← dec]
    unfold T
    field_simp
  have low : T ≤ (threshold k:ℝ) := by unfold T; exact_mod_cast threshold_low k
  have f : Frame (threshold k) D (root k) V := by
    refine ⟨?_,?_,vp,?_,?_,?_⟩
    · unfold D
      push_cast
      exact one_le_pow₀ (by norm_num)
    · unfold root
      exact one_le_pow₀ (by norm_num)
    · have w := hw.trans (Critical.width hx hi (N:=k+(6+k/3+k+3*(K-k))) (by omega))
      rw [pow_add,pow_add _ (6+k/3+k),pow_add _ (6+k/3),pow_add _ 6,pow_mul,
        show (2:ℝ)^6 = 64 by norm_num,show (2:ℝ)^3 = 8 by norm_num] at w
      apply le_of_mul_le_mul_left _ (show 0 < T^2*D by positivity)
      rw [pay]
      apply w.trans_eq
      unfold T D root
      push_cast
      ring
    · apply le_trans _ low
      unfold T root
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · apply (threshold_high k).trans
      unfold root
      rw [← pow_mul,show (16:ℝ)=2^4 by norm_num,← pow_add,← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ok : ∀ a ∈ slice x H k, Counting.ValidPair k a ∧ Critical.Band (threshold k) D a.2 := by
    rintro ⟨p,q⟩ ha
    apply Critical.in_band big lo hi le
    obtain ⟨a,b⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨a,lt_of_le_of_lt (sub_le_sub_left hw x) b⟩
  have c : Close (threshold k) D V (slice x H k) := by
    intro a ha b hb
    have ub : T*prod a ≤ x := by
      have t := (mem_pairs.mp (mem_filter.mp ha).1).2
      unfold T prod p q
      rw [← mul_assoc]
      exact_mod_cast t
    have lb : x-H < T*prod b := by
      have t := (mem_filter.mp hb).2
      unfold T prod p q
      rw [← mul_assoc]
      push_cast at t
      exact t
    apply le_of_mul_le_mul_left _ tp
    have zz := mul_le_mul_of_nonneg_right low (show 0 ≤ T*D*V by positivity)
    linarith only [zz,ub,lb,pay]
  apply (single_exponent f (threshold_eq k) ok c).trans
  have r : root k ≤ root K := pow_le_pow_right₀ (by norm_num) (by omega : k/3 ≤ K/3)
  unfold cost V
  rw [← mul_assoc (root k^2)]
  have rp : 0 ≤ root k := by unfold root; positivity
  gcongr

lemma sum_cost (big : 1000 ≤ K) (lo : (8:ℝ)^K ≤ x) (hi : x < 8^(K+1))
    (hp : 0 ≤ H) (hw : H ≤ x^((7:ℝ)/9)) :
    (P x:ℝ) - P (x-H) ≤ 10^12*(6*root K+root K^2*(H/8^K)*2^(K+1)) := by
  apply (local_sum hp hi).trans
  calc
    _ ≤ ∑ k ∈ range (K+1), 10^12*(root k+root K^2*(H/8^K)*2^k) :=
      sum_le_sum fun k hk => one_cost big lo hi (Nat.le_of_lt_succ (mem_range.mp hk)) hp hw
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (root_sum K)
        (mul_le_mul_of_nonneg_left (geometric _) (by positivity))) (by norm_num)

end Erdos470.Profile

/-! ## The elementary estimate for real intervals -/

namespace Erdos470
open Filter Profile Upper

/-- An elementary bound uniform in all lengths up to x^(7/9). No estimates for primes
in short intervals enter the proof. -/
theorem P_profile_upper :
    ∀ᶠ x : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ x^((7:ℝ)/9) →
      (P x:ℝ) - P (x-H) ≤ 10^14*(x^((1:ℝ)/9)+H/x^((4:ℝ)/9)) := by
  filter_upwards [eventually_ge_atTop ((8:ℝ)^1000),eventually_gt_atTop 1] with x hx hx'
  intro H hp hw
  obtain ⟨K,lo,hi⟩ := exists_nat_pow_near hx'.le (by norm_num : (1:ℝ) < 8)
  have large : 1000 ≤ K := by
    by_contra! hK
    exact hi.not_ge ((pow_le_pow_right₀ (by norm_num) (show K+1 ≤ 1000 by omega)).trans hx)
  have xp := zero_lt_one.trans hx'
  have r : root K ≤ x^((1:ℝ)/9) := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) lo (by norm_num : (0:ℝ) ≤ 1/9))
    unfold root
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast (2:ℝ) (K/3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 9),mul_one]
    exact_mod_cast (show K/3*9 ≤ 3*K by omega)
  have rp : 0 ≤ root K := by unfold root; positivity
  have b : root K^2*(2:ℝ)^K*x^((4:ℝ)/9) ≤ (8:ℝ)^K*8 := by
    calc
      _ ≤ (x^((1:ℝ)/9))^2*x^((1:ℝ)/3)*x^((4:ℝ)/9) := by
        have := root_lower lo
        gcongr
      _ = x := by
        rw [sq,← Real.rpow_add xp,← Real.rpow_add xp,← Real.rpow_add xp]
        norm_num
      _ ≤ _ := by rw [← pow_succ]; exact hi.le
  have t : root K^2*(H/8^K)*2^(K+1) ≤ 16*(H/x^((4:ℝ)/9)) := by
    rw [pow_succ,← mul_div_assoc 16 H,le_div_iff₀ (by positivity)]
    calc
      _ = (root K^2*2^K*x^((4:ℝ)/9))*(2*H/8^K) := by ring
      _ ≤ ((8:ℝ)^K*8)*(2*H/8^K) := mul_le_mul_of_nonneg_right b (by positivity)
      _ = _ := by field_simp; ring
  apply (sum_cost large lo hi hp hw).trans
  linarith only [r,t,Real.rpow_pos_of_pos xp ((1:ℝ)/9),show 0 ≤ H/x^((4:ℝ)/9) by positivity]

end Erdos470

#print axioms Erdos470.P_profile_upper
