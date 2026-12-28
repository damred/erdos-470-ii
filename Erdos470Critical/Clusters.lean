/-
Erdős 470(ii). Simultaneous scales for every width exponent above 7/9.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Quantitative
public import Erdos470Growth

@[expose] public section

namespace Erdos470.Counting
open Finset Wide470 Fold470 Local470 Filter

/-- The polynomial range allows the ratio of scale to exponent to be
any sufficiently small fixed positive number. -/
theorem polynomial_scales (est : Mellin.Estimates) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 3*2^64*n ≤ j → j ≤ 6*n^10 → AtScale j n := by
  have analytic : LocalMeanSquare := by
    apply Mode.local_mean_square
    exact ((Mellin.estimates_apply est).and Mellin.eventual).mono
      (fun _ z => Mellin.quadratic z.2 z.1)
  filter_upwards [witness analytic] with n ok
  intro j lo hi
  by_contra fail
  exact no_miss ok ⟨j,lo,hi.trans (le_max_right _ _),.inr fail⟩

/-- Use d consecutive scales, starting just above d = ⌊k/A⌋. -/
lemma adjustable {A : ℕ} (a : 6*2^64 ≤ A) (est : Mellin.Estimates) :
    ∀ᶠ k : ℕ in atTop, 5 ≤ k/A ∧
      ∃ T : Finset (ℕ × ℕ), 2^k ≤ 2^41*A*k*T.card ∧
        ∀ x ∈ T, ValidPair k x ∧ Indexed (Ioc (k/A) (2*(k/A))) k x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (polynomial_scales est)
  filter_upwards [eventually_ge_atTop ((A+N+5)*A)] with k hk
  let d := k/A
  have ap : 0 < A := by omega
  have hd : A+N+5 ≤ d := (Nat.le_div_iff_mul_le ap).mpr hk
  have low : A*d ≤ k := by rw [mul_comm]; exact Nat.div_mul_le_self k A
  have high : k < A*(d+1) := by
    rw [mul_comm]
    exact lt_of_not_ge (fun e => (Nat.not_succ_le_self d) ((Nat.le_div_iff_mul_le ap).mpr e))
  have small : 6*2^64*d ≤ k := (Nat.mul_le_mul_right _ a).trans low
  let I := Ioc d (2*d)
  have card : I.card = d := by unfold I; rw [Nat.card_Ioc]; omega
  have ok : ∀ n ∈ I, 5 ≤ n ∧ 3*2^64*n ≤ k ∧ AtScale k n := by
    intro n hn
    obtain ⟨l,r⟩ := mem_Ioc.mp hn
    have big : k ≤ 6*n^10 := by
      calc
        _ ≤ A*(d+1) := high.le
        _ ≤ n*n := Nat.mul_le_mul (by omega) l
        _ = n^2 := by rw [sq]
        _ ≤ n^10 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
    exact ⟨by omega,by omega,hN n (by omega) k (by omega) big⟩
  obtain ⟨T,b,p⟩ := sum_scales_indexed I ok
  rw [card] at b
  refine ⟨show 5 ≤ d by omega,T,?_,p⟩
  have cmp : (k+3)^2 ≤ 4*k^2 := by
    have h := Nat.pow_le_pow_left (show k+3 ≤ 2*k by omega) 2
    rwa [mul_pow] at h
  have up : k ≤ 2*A*d := high.le.trans
    ((Nat.mul_le_mul_left A (show d+1 ≤ 2*d by omega)).trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
  calc
    d*2^k ≤ T.card * (2^38*(k+3)^2) := b
    _ ≤ T.card * (2^38*(4*k^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cmp)
    _ = (2^40*k*T.card)*k := by ring
    _ ≤ (2^40*k*T.card)*(2*A*d) := Nat.mul_le_mul_left _ up
    _ = d*(2^41*A*k*T.card) := by ring

end Erdos470.Counting

/-! ## Concentration above the critical exponent -/

namespace Erdos470
open Finset Filter

namespace Counting
variable {k A n : ℕ} {ε : ℝ}

lemma flexible_width (age : 5 ≤ k/A) (an : n ≤ 2*(k/A))
    (ep : 0 < ε) (ea : 1 ≤ ε*A) :
    (2:ℝ)^(2*k+6+(k/3+n)) ≤ (clusterEnd k)^((7:ℝ)/9+ε) := by
  unfold clusterEnd
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast (2:ℝ) (2*k+6+(k/3+n))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have low : ((k/A:ℕ):ℝ) ≤ ε*k := by
    calc
      _ ≤ ((k/A:ℕ):ℝ)*(ε*A) := le_mul_of_one_le_right (by positivity) ea
      _ = ε*(((k/A:ℕ):ℝ)*A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self k A) ep.le
  have large : (5:ℝ) ≤ (k/A:ℕ) := by exact_mod_cast age
  have cap : (n:ℝ) ≤ 2*((k/A:ℕ):ℝ) := by exact_mod_cast an
  have third : ((k/3:ℕ):ℝ)*3 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 3
  push_cast
  linarith only [low,large,cap,third,ep]

lemma indexed_count (hk : 0 < k) (age : 5 ≤ k/A) (ep : 0 < ε) (ea : 1 ≤ ε*A)
    {T : Finset (ℕ × ℕ)}
    (ok : ∀ x ∈ T, ValidPair k x ∧ Indexed (Ioc (k/A) (2*(k/A))) k x) :
    T.card ≤ P (clusterEnd k) - P (clusterEnd k - (clusterEnd k)^((7:ℝ)/9+ε)) := by
  have le : clusterEnd k - (clusterEnd k)^((7:ℝ)/9+ε) ≤ clusterEnd k :=
    sub_le_self _ (Real.rpow_nonneg (end_pos k).le _)
  have fin := familyUpTo_finite (clusterEnd k)
  unfold P
  rw [← Set.ncard_sdiff' (familyUpTo_mono le) fin,← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun x : ℕ × ℕ => 2^k*x.1*x.2) ?_ ?_ fin.sdiff
  · rintro ⟨p,q⟩ h
    obtain ⟨v,n,hn,a,lo,w⟩ := ok _ h
    change p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ PrimitiveWeird (2^k*p*q) at v
    obtain ⟨pp,pq,gt,lt,pw⟩ := v
    obtain ⟨l,r⟩ := window_product a lo lt w
    have b : clusterEnd k < (↑(2^k*p*q : ℕ) : ℝ) + 2^(2*k+6+(k/3+n)) := by
      unfold clusterEnd
      exact_mod_cast l
    have c := flexible_width age (mem_Ioc.mp hn).2 ep ea
    have lower : clusterEnd k - (clusterEnd k)^((7:ℝ)/9+ε) < ((2^k*p*q:ℕ):ℝ) := by
      linarith only [b,c]
    exact ⟨⟨by unfold clusterEnd; exact_mod_cast r.le,pw,k,p,q,hk,pp,pq,gt,lt,rfl⟩,
      fun hm => lower.not_ge hm.1⟩
  rintro ⟨p,q⟩ h ⟨r,s⟩ h' e
  exact unique_pair (ok _ h).1 (ok _ h').1 e

lemma jump_at {z : ℝ} (le : z ≤ clusterEnd k) (ap : 0 < A)
    (many : 2^k ≤ 2^41*A*k*(P (clusterEnd k) - P z)) :
    Real.log 2/(2^44*A)*(clusterEnd k)^((1:ℝ)/3)/Real.log (clusterEnd k) ≤
      (P (clusterEnd k):ℝ) - P z := by
  have b := P_mono le
  have c : (2:ℝ)^k ≤ 2^41 * (A:ℝ) * k * ((P (clusterEnd k):ℝ) - P z) := by
    rw [← Nat.cast_sub b]
    exact_mod_cast many
  have d : 0 ≤ (P (clusterEnd k):ℝ) - P z := sub_nonneg.mpr (by exact_mod_cast b)
  have pos := end_pos k
  have step : clusterEnd k ≤ clusterEnd (k+1) := by rw [end_step]; linarith
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have log := log_end (k:=k)
  have l : 0 < Real.log (clusterEnd k) := by
    linarith only [lp,log,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) lp.le]
  rw [div_le_iff₀ l]
  calc
    _ ≤ Real.log 2/(2^44*A)*(8*2^k) :=
      mul_le_mul_of_nonneg_left (root_bound pos.le step) (by positivity)
    _ = (Real.log 2 / (2^41*A)) * 2^k := by ring
    _ ≤ (Real.log 2 / (2^41*A)) * (2^41 * (A:ℝ) * k * ((P (clusterEnd k):ℝ) - P z)) :=
      mul_le_mul_of_nonneg_left c (by positivity)
    _ = ((P (clusterEnd k):ℝ) - P z) * ((k:ℝ)*Real.log 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [lp,log]) d

end Counting

/-- A common sequence of right endpoints works for all positive ε. -/
theorem P_concentration_of_estimates (est : Local470.Mellin.Estimates)
    (ε : ℝ) (ep : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c*(clusterEnd k)^((1:ℝ)/3)/Real.log (clusterEnd k) ≤
        (P (clusterEnd k):ℝ) - P (clusterEnd k - (clusterEnd k)^((7:ℝ)/9+ε)) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (1/ε)
  let A := max (6*2^64) B
  have a : 6*2^64 ≤ A := le_max_left _ _
  have ap : 0 < A := by omega
  have ea : 1 ≤ ε*A := by
    rw [mul_comm,← div_le_iff₀ ep]
    exact hB.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨Real.log 2/(2^44*A),div_pos (Real.log_pos (by norm_num)) (by positivity),?_⟩
  filter_upwards [Counting.adjustable a est,eventually_gt_atTop 0] with k h hk
  obtain ⟨age,T,many,p⟩ := h
  have b := Counting.indexed_count hk age ep ea p
  apply Counting.jump_at (sub_le_self _ (Real.rpow_nonneg (Counting.end_pos k).le _)) ap
  exact many.trans (Nat.mul_le_mul_left _ b)

end Erdos470

#print axioms Erdos470.P_concentration_of_estimates
