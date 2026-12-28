/-
Erdős 470(ii). Matching upper bound for primitive weird integers of the form 2^k p q.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.Curve

@[expose] public section

set_option exponentiation.threshold 1024

namespace Erdos470.Upper
open Local470.Rotation Finset

def Regular (z M L : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ r b, Entry M x.1 x.2 r L b ∧ M ≤ 3*z*r ∧ ¬ Resonant (z^20) (z^120) (slope M L r)

lemma Scale.regular_count {z M L m N : ℕ} {S : Finset (ℕ × ℕ)} (a : Scale z M L)
    (defz : z = 8^m) (large : 8 ≤ m) (len : M ≤ z^12*N)
    (diam : ∀ x ∈ S, ∀ y ∈ S, y.1 < x.1+N)
    (ok : ∀ x ∈ S, Regular z M L x) :
    (S.card:ℝ) ≤ 1792*N/(m:ℝ)^2 := by
  let T := z^250
  have big := a.big
  have zp : 0 < z := by omega
  have tp : 0 < T := by unfold T; positivity
  have tn : T ≤ N := by
    apply le_of_mul_le_mul_left _ (show 0 < z^12 by positivity)
    unfold T
    rw [← pow_add]
    exact (Nat.pow_le_pow_right zp (by decide : 12+250 ≤ 1000)).trans (a.size.trans len)
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx,low⟩ := S.exists_min_image Prod.fst ne
    let R (y : ℕ × ℕ) (j : ℕ) := Regular z M L y ∧
      x.1+j*T ≤ y.1 ∧ y.1 < x.1+j*T+T
    have cover : ∀ y ∈ S, ∃ j ∈ range (N/T+1), R y j := by
      intro y hy
      have u := diam x hx y hy
      have l := low y hy
      let j := (y.1-x.1)/T
      have jn : j ≤ N/T := Nat.div_le_div_right (by omega)
      have lo : j*T ≤ y.1-x.1 := Nat.div_mul_le_self _ _
      have hi : y.1-x.1 < (j+1)*T := (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_succ_self _)
      rw [add_mul,one_mul] at hi
      exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le jn),ok y hy,by omega,by omega⟩
    calc
      _ ≤ ∑ _j ∈ range (N/T+1), 896*(T:ℝ)/(m:ℝ)^2 := by
        apply by_labels _ R _ cover
        intro j _ A hA
        by_cases nz : A.Nonempty
        · obtain ⟨y,hy,miny⟩ := A.exists_min_image Prod.fst nz
          obtain ⟨⟨r,b,h,d,g⟩,lo,_⟩ := hA y hy
          apply a.block defz large h.pos d g
          intro v hv
          obtain ⟨⟨r',b',h',_,_⟩,_,up⟩ := hA v hv
          have low := miny v hv
          rw [h.gap] at lo low
          rw [h'.gap] at up low
          exact ⟨r',b',h',by omega,by change r' < r+T; omega⟩
        · rw [not_nonempty_iff_eq_empty.mp nz,card_empty,Nat.cast_zero]
          positivity
      _ = 896*(((N/T+1:ℕ):ℝ)*T)/(m:ℝ)^2 := by rw [sum_const,card_range,nsmul_eq_mul]; ring
      _ ≤ 896*(2*(N:ℝ))/(m:ℝ)^2 := by
        have u : (N/T+1)*T ≤ 2*N := by
          have := Nat.div_mul_le_self N T
          rw [add_mul,one_mul]
          omega
        have le : ((N/T+1:ℕ):ℝ)*T ≤ 2*(N:ℝ) := by exact_mod_cast u
        gcongr
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

theorem curves : Curves 1797 := by
  intro m M L N S large big cap len ok diam
  let z := 8^m
  have a : Scale z M L := ⟨by
    unfold z
    simpa using Nat.pow_le_pow_right (by decide : 0<8) (show 1 ≤ m by omega),big,cap⟩
  let P (x : ℕ × ℕ) := x ∈ S ∧ Regular z M L x
  calc
    _ ≤ 5*N/(m:ℝ)^2 + 1792*N/(m:ℝ)^2 := by
      apply split_cost (Bad z M L) P
      · intro x hx
        obtain ⟨r,b,h,d⟩ := ok x hx
        by_cases g : Resonant (z^20) (z^120) (slope M L r)
        · exact .inl ⟨r,b,h,d,g⟩
        · exact .inr ⟨hx,r,b,h,d,g⟩
      · exact fun _ t => a.exception_count rfl large len t
      · intro T hT
        exact a.regular_count rfl large len
          (fun x hx y hy => diam x (hT x hx).1 y (hT y hy).1)
          (fun x hx => (hT x hx).2)
    _ = _ := by ring

theorem long_estimate : LongEstimate := long_of_curves curves (by norm_num)

end Erdos470.Upper

namespace Erdos470
open Filter

/-- Matching upper bound for primitive weird integers of the form 2^k p q.
The count P is over distinct integers, across all positive exponents. -/
theorem P_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, (P x:ℝ) ≤ C*x^((1:ℝ)/3)/Real.log x :=
  P_upper_of_long Upper.long_estimate

end Erdos470

#print axioms Erdos470.Upper.curves
#print axioms Erdos470.P_upper_bound
