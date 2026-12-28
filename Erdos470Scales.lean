/-
Erdős 470(ii). Combine pair counts across disjoint dyadic scales.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Counting

@[expose] public section

namespace Erdos470.Counting
open Finset Wide470 Fold470 Local470 Filter

/-- The factor controlling the distance of q from the center. -/
def offset (j n : ℕ) := V (H (j/3+n)) * U j (j/3+n)

lemma offset_pos (j n : ℕ) : 0 < offset j n := by
  unfold offset V H U
  positivity

lemma offset_double {j n t : ℕ} (a : n < t) (b : 3*2^64*t ≤ j) :
    2 * offset j t ≤ offset j n := by
  unfold offset V H U
  rw [show (2048:ℕ) = 2^11 by decide,← pow_add,← pow_add,← pow_add,← pow_add,
    mul_comm 2,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def InBand (j n q : ℕ) : Prop :=
  8000*offset j n ≤ q-2*S₀ j ∧ q-2*S₀ j ≤ 9000*offset j n

lemma incompatible {j n t q : ℕ} (a : n < t) (b : 3*2^64*t ≤ j)
    (l : InBand j n q) (r : InBand j t q) : False := by
  have := offset_double a b
  have := offset_pos j t
  unfold InBand at l r
  omega

/-- A witness on one of the eligible scales, before forgetting its position. -/
def Located (k : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ n : ℕ, 5 ≤ n ∧ 3*2^64*n ≤ k ∧
    InWindows (S₀ k) (U k (k/3+n)) (H (k/3+n)) x

/-- Keep the actual index set in the location of each witness. -/
def Indexed (I : Finset ℕ) (j : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ n ∈ I, 5 ≤ n ∧ 3*2^64*n ≤ j ∧
    InWindows (S₀ j) (U j (j/3+n)) (H (j/3+n)) x

/-- Combine scales while recording an index in the given set and rectangle for every pair. -/
theorem sum_scales_indexed {j : ℕ} (I : Finset ℕ)
    (ok : ∀ n ∈ I, 5 ≤ n ∧ 3*2^64*n ≤ j ∧ AtScale j n) :
    ∃ T : Finset (ℕ × ℕ), I.card * 2^j ≤ T.card * (2^38*(j+3)^2) ∧
      ∀ x ∈ T, ValidPair j x ∧ Indexed I j x := by
  classical
  have get : ∀ n, ∃ T : Finset (ℕ × ℕ), n ∈ I →
      2^j ≤ T.card * (2^38*(j+3)^2) ∧ ∀ x ∈ T, ValidPair j x ∧ InBand j n x.2 ∧ Indexed I j x := by
    intro n
    by_cases hn : n ∈ I
    · obtain ⟨age,lo,small⟩ := ok n hn
      have g := automatic (show valid j (j/3+n) by unfold valid; omega)
      obtain ⟨T,sz,p⟩ := one_scale_located g (S₀_eq j) small
      refine ⟨T,fun _ => ⟨sz,fun x hx => ?_⟩⟩
      obtain ⟨v,l,r,b⟩ := p x hx
      exact ⟨v,⟨l,r⟩,n,hn,age,lo,b⟩
    exact ⟨∅,fun z => (hn z).elim⟩
  let T := fun n => Classical.choose (get n)
  have spec (n : ℕ) (hn : n ∈ I) : 2^j ≤ (T n).card * (2^38*(j+3)^2) ∧
      ∀ x ∈ T n, ValidPair j x ∧ InBand j n x.2 ∧ Indexed I j x := Classical.choose_spec (get n) hn
  have dis : Set.PairwiseDisjoint (I : Set ℕ) T := by
    intro n hn t ht ne
    apply disjoint_left.mpr
    intro x h g
    have l := ((spec n hn).2 x h).2.1
    have r := ((spec t ht).2 x g).2.1
    rcases lt_or_gt_of_ne ne with a|a
    · exact incompatible a (ok t ht).2.1 l r
    exact incompatible a (ok n hn).2.1 r l
  refine ⟨I.biUnion T,?_,?_⟩
  · rw [card_biUnion dis,sum_mul,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun n hn => (spec n hn).1
  intro x hx
  obtain ⟨n,hn,h⟩ := mem_biUnion.mp hx
  have pair := (spec n hn).2 x h
  exact ⟨pair.1,pair.2.2⟩

/-- Combine scales while recording an eligible index and rectangle for every pair. -/
theorem sum_scales_located {j : ℕ} (I : Finset ℕ)
    (ok : ∀ n ∈ I, 5 ≤ n ∧ 3*2^64*n ≤ j ∧ AtScale j n) :
    ∃ T : Finset (ℕ × ℕ), I.card * 2^j ≤ T.card * (2^38*(j+3)^2) ∧
      ∀ x ∈ T, ValidPair j x ∧ Located j x := by
  obtain ⟨T,sz,p⟩ := sum_scales_indexed I ok
  refine ⟨T,sz,fun x hx => ?_⟩
  obtain ⟨v,n,_,a,l,b⟩ := p x hx
  exact ⟨v,n,a,l,b⟩

/-- Combine an arbitrary finite collection of verified scales. -/
theorem sum_scales {j : ℕ} (I : Finset ℕ)
    (ok : ∀ n ∈ I, 5 ≤ n ∧ 3*2^64*n ≤ j ∧ AtScale j n) :
    ∃ T : Finset (ℕ × ℕ), I.card * 2^j ≤ T.card * (2^38*(j+3)^2) ∧
      ∀ x ∈ T, ValidPair j x := by
  obtain ⟨T,sz,p⟩ := sum_scales_located I ok
  exact ⟨T,sz,fun x hx => (p x hx).1⟩

/-- A natural-number version of the lower bound c · 2^j / j.
Each pair has its smaller prime first. -/
def ManyPairs (j : ℕ) : Prop :=
  ∃ T : Finset (ℕ × ℕ), 2^j ≤ 2^108 * j * T.card ∧ ∀ x ∈ T, ValidPair j x

/-- The selected exponent registers failures anywhere in its block.
In particular the same threshold works for every exponent in each block. -/
theorem uniform_of_variance (analytic : LocalMeanSquare) :
    ∀ᶠ n in atTop, ∀ j : ℕ, 3*2^64*n ≤ j → j ≤ 6*2^64*n → AtScale j n := by
  filter_upwards [witness analytic] with n ok
  intro j lo hi
  by_contra fail
  exact no_miss ok ⟨j,lo,hi.trans (le_max_left _ _),.inr fail⟩

/-- An exponent j lies in the block for every n in (d, 2d], where
d = ⌊j/(6 · 2^64)⌋. Apply the uniform bound at all d such scales. -/
theorem many_located
    (uniform : ∀ᶠ n in atTop, ∀ j : ℕ, 3*2^64*n ≤ j → j ≤ 6*2^64*n → AtScale j n) :
    ∀ᶠ j in atTop, ∃ T : Finset (ℕ × ℕ), 2^j ≤ 2^108 * j * T.card ∧
      ∀ x ∈ T, ValidPair j x ∧ Located j x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 uniform
  filter_upwards [eventually_ge_atTop (6*2^64*(N+5))] with j hj
  let d := j/(6*2^64)
  have hd : N+5 ≤ d := by unfold d; omega
  have low : 6*2^64*d ≤ j := by unfold d; omega
  have high : j ≤ 12*2^64*d := by unfold d; omega
  let I := Ioc d (2*d)
  have card : I.card = d := by rw [show I = Ioc d (2*d) from rfl,Nat.card_Ioc]; omega
  have ok : ∀ n ∈ I, 5 ≤ n ∧ 3*2^64*n ≤ j ∧ AtScale j n := by
    intro n hn
    obtain ⟨l,r⟩ := mem_Ioc.mp hn
    exact ⟨by omega,by omega,hN n (by omega) j (by omega) (by omega)⟩
  obtain ⟨T,b,p⟩ := sum_scales_located I ok
  rw [card] at b
  refine ⟨T,?_,p⟩
  have cmp : (j+3)^2 ≤ 4*j^2 := by
    have a := Nat.pow_le_pow_left (show j+3 ≤ 2*j by omega) 2
    rwa [mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
  calc
    d*2^j ≤ T.card * (2^38*(j+3)^2) := b
    _ ≤ T.card * (2^38*(4*j^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cmp)
    _ = (2^40*j*T.card)*j := by ring
    _ ≤ (2^40*j*T.card)*(16*2^64*d) := Nat.mul_le_mul_left _ (by omega)
    _ = d*(2^108*j*T.card) := by ring

theorem many_of_uniform_variance
    (uniform : ∀ᶠ n in atTop, ∀ j : ℕ, 3*2^64*n ≤ j → j ≤ 6*2^64*n → AtScale j n) :
    ∀ᶠ j in atTop, ManyPairs j := by
  filter_upwards [many_located uniform] with j hj
  obtain ⟨T,b,p⟩ := hj
  exact ⟨T,b,fun x hx => (p x hx).1⟩

theorem many_of_variance (analytic : LocalMeanSquare) :
    ∀ᶠ j in atTop, ManyPairs j :=
  many_of_uniform_variance (uniform_of_variance analytic)

end Erdos470.Counting

#print axioms Erdos470.Counting.many_of_variance
