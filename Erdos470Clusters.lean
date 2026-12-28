/-
Erdős 470(ii). Localization of the prime products counted on each scale.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Erdos470

/-- The right endpoint is 16 times the cube of 2^k. -/
noncomputable def clusterEnd (k : ℕ) : ℝ := 2^(3*k+4)

/-- The interval is open at this left endpoint. -/
noncomputable def clusterStart (k : ℕ) : ℝ :=
  clusterEnd k - (clusterEnd k)^((4:ℝ)/5)

namespace Counting
open Finset Wide470 Fold470

/-- The opposite shifts of the windows cancel in the sum of the two primes.
The error from their separation is quadratic in the square-root offset. -/
lemma sum_and_gap {S u h j i p q T : ℕ} (g : Setting S u h)
    (e : S+1 = 2*T) (gj : j ∈ group u) (hi : i < V h) (small : 2048*u ≤ h)
    (lp : p ∈ box (left S j (V h) h i) h)
    (uq : q ∈ box (right S j (V h) h i) h) :
    p+q < 8*T ∧ 8*T ≤ p+q+4*h ∧ (q-p)^2 ≤ 96*h*T := by
  have f := group_fit g j gj
  obtain ⟨hl,_,_,hlz⟩ := room f
  obtain ⟨hv,hj,hS⟩ := basic f
  have hp := g.hp
  have ju := (mem_Ico.mp gj).2
  rw [left,ite_eq_left (first hi).2,box,mem_Ico] at lp
  rw [right,ite_eq_left (first hi).2,box,mem_Ico,r] at uq
  have wide : V h = 2048*h := rfl
  have step : q-p ≤ 4*z S j := by omega
  have sq : (z S j)^2 ≤ 2*j*S+j^2 := Nat.sqrt_le' _
  have jh : j ≤ h := by omega
  have js : j ≤ S := by omega
  have zs : (z S j)^2 ≤ 6*h*T := by
    have m := Nat.mul_le_mul jh (show S ≤ 2*T by omega)
    nlinarith only [sq,m,Nat.mul_le_mul_left j js]
  refine ⟨by omega,by omega,?_⟩
  nlinarith only [Nat.pow_le_pow_left step 2,zs]

/-- From the sum and gap obtain a one-sided product estimate over naturals. -/
lemma product_bounds {T h p q : ℕ} (hp : 0 < h) (ht : h ≤ T) (lt : p < q)
    (upper : p+q < 8*T) (lower : 8*T ≤ p+q+4*h) (gap : (q-p)^2 ≤ 96*h*T) :
    16*T^2 < p*q + 64*T*h ∧ p*q < 16*T^2 := by
  have a : (8*T)^2 ≤ (p+q)^2+80*h*T := by
    nlinarith only [Nat.pow_le_pow_left lower 2,Nat.mul_le_mul_left h upper.le,
      Nat.mul_le_mul_left h ht]
  have b : (p+q)^2 < (8*T)^2 := by
    have b' := Nat.pow_le_pow_left (show p+q+1 ≤ 8*T by omega) 2
    nlinarith only [b',Nat.zero_le p,Nat.zero_le q]
  have ident : (p+q)^2 = 4*(p*q)+(q-p)^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [Nat.add_sub_cancel_left]
    ring
  have pos := Nat.mul_pos hp (hp.trans_le ht)
  constructor
  · nlinarith only [a,gap,ident,pos]
  nlinarith only [b,ident,Nat.zero_le ((q-p)^2)]

/-- The width in the integer calculation is a power of two. -/
lemma window_product {k n p q : ℕ} (age : 5 ≤ n) (lo : 3*2^64*n ≤ k)
    (lt : p < q) (b : InWindows (S₀ k) (U k (k/3+n)) (H (k/3+n)) (p,q)) :
    2^(3*k+4) < 2^k*p*q + 2^(2*k+6+(k/3+n)) ∧ 2^k*p*q < 2^(3*k+4) := by
  let m := k/3+n
  have g := automatic (show valid k m by unfold valid m; omega)
  have e : S₀ k+1 = 2*2^k := by rw [S₀_eq,pow_succ,mul_comm]
  have small : 2048*U k m ≤ H m := by
    unfold U H m
    rw [show (2048:ℕ) = 2^11 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : H m ≤ 2^k := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  obtain ⟨j,gj,i,hi,c⟩ := b
  obtain ⟨lp,_⟩ := mem_filter.mp (mem_product.mp c).1
  obtain ⟨uq,_⟩ := mem_filter.mp (mem_product.mp c).2
  obtain ⟨su,sl,gap⟩ := sum_and_gap g e gj hi small lp uq
  have hp : 0 < H m := by unfold H; positivity
  obtain ⟨low,high⟩ := product_bounds hp ht lt su sl gap
  have tp : 0 < (2:ℕ)^k := by positivity
  have center : (2:ℕ)^(3*k+4) = 16*(2^k)^3 := by
    rw [pow_add,mul_comm 3 k,pow_mul]
    ring
  have width_eq : (2:ℕ)^(2*k+6+(k/3+n)) = 64*(2^k)^2*H m := by
    unfold H m
    rw [pow_add,pow_add,mul_comm 2 k,pow_mul]
    ring
  rw [center,width_eq]
  constructor
  · nlinarith only [Nat.mul_lt_mul_of_pos_left low tp]
  nlinarith only [Nat.mul_lt_mul_of_pos_left high tp]

lemma cluster_width {k n : ℕ} (age : 5 ≤ n) (lo : 3*2^64*n ≤ k) :
    (2:ℝ)^(2*k+6+(k/3+n)) ≤ (clusterEnd k)^((4:ℝ)/5) := by
  unfold clusterEnd
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast (2:ℝ) (2*k+6+(k/3+n))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 5)]
  exact_mod_cast (show (2*k+6+(k/3+n))*5 ≤ (3*k+4)*4 by omega)

/-- Every located pair gives an integer strictly inside the short interval. -/
theorem located_product {k p q : ℕ} (lt : p < q) (b : Located k (p,q)) :
    clusterStart k < (↑(2^k*p*q : ℕ) : ℝ) ∧ (↑(2^k*p*q : ℕ) : ℝ) < clusterEnd k := by
  obtain ⟨n,age,lo,w⟩ := b
  obtain ⟨l,r⟩ := window_product age lo lt w
  have b' : clusterEnd k < (↑(2^k*p*q : ℕ) : ℝ) + 2^(2*k+6+(k/3+n)) := by
    unfold clusterEnd
    exact_mod_cast l
  constructor
  · unfold clusterStart
    linarith only [b',cluster_width age lo]
  unfold clusterEnd
  exact_mod_cast r

end Counting
end Erdos470

#print axioms Erdos470.Counting.located_product
