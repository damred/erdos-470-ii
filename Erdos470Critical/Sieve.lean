/-
Erdős 470(ii). Sieve both primes in the localized intervals.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Critical.Geometry

@[expose] public section

namespace Erdos470.Critical
open Finset Upper

variable {M D Y m s k : ℕ} {S : Finset (ℕ × ℕ)}

def Primes (M : ℕ) (x : ℕ × ℕ) : Prop :=
  M < x.1 ∧ x.1 < x.2 ∧ x.1.Prime ∧ x.2.Prime

lemma first_prime {x : ℕ × ℕ} (eq : M+1 = 2^(k+1)) (h : Counting.ValidPair k x) :
    Primes M x := by
  obtain ⟨r,E,a⟩ := necessary (p:=x.1) (q:=x.2) eq h
  exact ⟨by rw [a.gap]; exact Nat.lt_add_of_pos_right a.pos,a.lt,a.prime,a.prime'⟩

lemma partners (a : Scale M D Y m) {p : ℕ}
    (pr : ∀ x ∈ S, Primes M x) (same : ∀ x ∈ S, x.1 = p)
    (close : ∀ x ∈ S, ∀ y ∈ S, Close M D Y x y) :
    (S.card:ℝ) ≤ 24*(128*(Y:ℝ)*D)/m := by
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx,low⟩ := S.exists_min_image Prod.snd ne
    let N := 128*Y*D
    have dp := a.dp
    have yp := a.yp
    have w : 0 < 64*Y*D := by positivity
    have size : (8^m)^4 ≤ N := by
      have := a.room.trans (Nat.le_mul_of_pos_right _ dp)
      unfold N
      linarith only [this,Nat.zero_le (Y*D)]
    have card : S.card ≤ (primeBox x.2 N m).card := by
      apply unique_label _ (fun y q => y.1 = p ∧ y.2 = q)
      · intro y hy
        obtain ⟨gt,lt,_,pq⟩ := pr y hy
        have h := close y hy x hx
        unfold Close at h
        rw [← show y.1 = x.1 from (same y hy).trans (same x hx).symm] at h
        have wid : y.2 ≤ x.2 + 64*Y*D := by
          apply le_of_mul_le_mul_left _ (a.mp.trans gt)
          have t := Nat.mul_le_mul_right (64*Y*D) gt.le
          nlinarith only [h,t]
        have hi : y.2 < x.2+N := by unfold N; linarith only [w,wid]
        exact ⟨y.2,in_box pq ((a.z.trans_lt gt).trans lt) (low y hy) hi,same y hy,rfl⟩
      exact fun _ _ _ _ e e' => Prod.ext (e.1.trans e'.1.symm) (e.2.trans e'.2.symm)
    have h := (Nat.cast_le.mpr card).trans (box_count _ _ _ a.large size)
    unfold N at h
    push_cast at h
    exact h
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

/-- After sieving the first prime, sieve the possible partners of each one.
The scale s is D in the small-quotient case and D² for each large-quotient step. -/
lemma strip (a : Scale M D Y m) (sp : 0 < s) (su : s ≤ D^2)
    (pr : ∀ x ∈ S, Primes M x)
    (close : ∀ x ∈ S, ∀ y ∈ S, Close M D Y x y)
    (span : ∀ x ∈ S, ∀ y ∈ S, s*y.1 ≤ s*x.1+2097152*Y^2) :
    (S.card:ℝ) ≤ 309237645312*Y^3*D/((s:ℝ)*m^2) := by
  have yp := a.yp
  have sy : s ≤ Y := by have := a.near; omega
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx,low⟩ := S.exists_min_image Prod.fst ne
    let N := 4194304*Y^2/s
    let T := primeBox x.1 N m
    have y2 : Y ≤ Y^2 := Nat.le_self_pow (by decide) _
    have size : (8^m)^4 ≤ N := by
      apply (Nat.le_div_iff_mul_le sp).mpr
      exact (Nat.mul_le_mul a.room sy).trans (by rw [← sq]; omega)
    have cover : ∀ y ∈ S, ∃ p ∈ T, y ∈ S ∧ y.1 = p := by
      intro y hy
      obtain ⟨gt,_,pp,_⟩ := pr y hy
      have h := span x hx y hy
      have d : y.1-x.1+1 ≤ N := by
        apply (Nat.le_div_iff_mul_le sp).mpr
        rw [mul_comm,mul_add,mul_one,Nat.mul_sub]
        omega
      exact ⟨y.1,in_box pp (a.z.trans_lt gt) (low y hy) (by omega),hy,rfl⟩
    have mp : 0 < m := lt_of_lt_of_le (by decide) a.large
    calc
      _ ≤ ∑ _p ∈ T, 24*(128*(Y:ℝ)*D)/m := by
        apply by_labels _ (fun y p => y ∈ S ∧ y.1 = p) _ cover
        intro p _ A h
        exact partners a (fun y hy => pr y (h y hy).1) (fun y hy => (h y hy).2)
          (fun y hy z hz => close y (h y hy).1 z (h z hz).1)
      _ ≤ 24*N/(m:ℝ)*(24*(128*(Y:ℝ)*D)/m) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (box_count _ _ _ a.large size) (by positivity)
      _ ≤ 24*(4194304*(Y:ℝ)^2/s)/m*(24*(128*(Y:ℝ)*D)/m) := by
        have le : (N:ℝ) ≤ ((4194304*Y^2:ℕ):ℝ)/s := Nat.cast_div_le
        push_cast at le
        gcongr
      _ = _ := by field_simp; ring
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

theorem at_exponent (a : Scale M D Y m) (eq : M+1 = 2^(k+1))
    (ok : ∀ x ∈ S, Counting.ValidPair k x ∧ Band M D x.2)
    (close : ∀ x ∈ S, ∀ y ∈ S, Close M D Y x y) :
    (S.card:ℝ) ≤ 3092376453120*(Y:ℝ)^3/m^2 := by
  have dp := a.dp
  have mp : 0 < m := lt_of_lt_of_le (by decide) a.large
  have pr : ∀ x ∈ S, Primes M x := fun x hx => first_prime eq (ok x hx).1
  let A (x : ℕ × ℕ) := x ∈ S ∧ Small M D Y x
  let B (x : ℕ × ℕ) (l : ℕ) := x ∈ S ∧ Large M D Y l x
  let f (s : ℕ) : ℝ := 309237645312*(Y:ℝ)^3*D/((s:ℝ)*m^2)
  calc
    _ ≤ f D + ∑ _l ∈ Icc 1 (9*D), f (D^2) := by
      apply split_cost A (fun x => ∃ l ∈ Icc 1 (9*D), B x l)
      · rintro ⟨p,q⟩ hx
        obtain ⟨v,h⟩ := ok _ hx
        rcases alternatives a eq v h with t|⟨l,hl,t⟩
        · exact .inl ⟨hx,t⟩
        exact .inr ⟨l,hl,hx,t⟩
      · intro T h
        exact strip a dp (Nat.le_self_pow (by decide) _)
          (fun x hx => pr x (h x hx).1)
          (fun x hx y hy => close x (h x hx).1 y (h y hy).1)
          (fun x hx y hy => small_span a (h x hx).2 (h y hy).2
            (close x (h x hx).1 y (h y hy).1))
      · intro T h
        apply by_labels _ B _ h
        intro l _ U u
        exact strip a (pow_pos dp 2) le_rfl (fun x hx => pr x (u x hx).1)
          (fun x hx y hy => close x (u x hx).1 y (u y hy).1)
          (fun x hx y hy => large_span a (u x hx).2 (u y hy).2)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      unfold f
      push_cast
      field_simp
      ring

end Erdos470.Critical

#print axioms Erdos470.Critical.at_exponent
