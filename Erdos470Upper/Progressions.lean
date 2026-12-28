/-
Erdős 470(ii). Progression sieve, endpoint constraint and summability of the sieve loss.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.Reduction

@[expose] public section

namespace Erdos470.Upper
open Finset Local470.Rough

variable {a b N m z : ℕ}

/-- Translate the index instead of changing the sieve weights. For primes
dividing the step, prescribe the shift modulo the step separately. -/
lemma translate_indices (bp : 0 < b) (a z j : ℕ) :
    ∃ w : ℕ, ∀ i : ℕ, (a+b*i).Prime → z < a+b*i → b.Coprime (i+j) → z < (w+i).minFac := by
  let T := (Icc 2 z).filter (fun p => p.Prime ∧ ¬ p ∣ b)
  let D := ∏ p ∈ T, p
  have dp : 0 < D := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have co : D.Coprime b := by
    refine prod_induction (fun p => p) (fun d => Nat.Coprime d b)
      (fun _ _ h h' => h.mul_left h') (by simp) ?_
    exact fun p hp => (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2
  obtain ⟨v,hv,dv⟩ := Nat.chineseRemainder co a 0
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp dv
  obtain ⟨w,hw,hj⟩ := Nat.chineseRemainder co u j
  let c := w+2*(D*b)
  have hc : c ≡ w [MOD D*b] := Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have eq : b*c ≡ a [MOD D] :=
    (((hc.of_dvd (Nat.dvd_mul_right _ _)).trans hw).mul_left b).trans hv
  have eq' : c ≡ j [MOD b] := (hc.of_dvd (Nat.dvd_mul_left _ _)).trans hj
  refine ⟨c,?_⟩
  intro i pr lt good
  by_contra! h
  let p := (c+i).minFac
  have pos := Nat.mul_pos dp bp
  have pp : p.Prime := Nat.minFac_prime (by unfold c; omega)
  have d : p ∣ c+i := Nat.minFac_dvd _
  by_cases bad : p ∣ b
  · have t : p ∣ i+j := by
      rw [add_comm]
      exact ((eq'.add_right i).dvd_iff bad).mp d
    exact pp.not_dvd_one (good.gcd_eq_one ▸ Nat.dvd_gcd bad t)
  have mem : p ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,h⟩,pp,bad⟩
  have pd : p ∣ D := dvd_prod_of_mem (fun p => p) mem
  have div : p ∣ a+b*i := by
    apply ((eq.add_right (b*i)).dvd_iff pd).mp
    rw [← mul_add]
    exact dvd_mul_of_dvd_right d b
  have id := (Nat.prime_dvd_prime_iff_eq pp pr).mp div
  exact lt.not_ge (id ▸ (show p ≤ z from h))

lemma shifts (i b : ℕ) :
    ((range b).filter (fun j => b.Coprime (i+j))).card = b.totient := by
  let S := (range b).filter (fun j => b.Coprime (i+j))
  have e : S.image (fun j => i+j) = (Ico i (i+b)).filter (fun n => b.Coprime n) := by
    ext x
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨r,c⟩ := mem_filter.mp hj
      rw [mem_range] at r
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,c⟩
    · intro h
      obtain ⟨r,c⟩ := mem_filter.mp h
      rw [mem_Ico] at r
      exact mem_image.mpr ⟨x-i,mem_filter.mpr
        ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le r.1]⟩,by omega⟩
  have inj : Function.Injective (fun j : ℕ => i+j) := fun _ _ h => Nat.add_left_cancel h
  rw [← Nat.filter_coprime_Ico_eq_totient b i,← e,card_image_of_injective _ inj]

lemma shift_sum (S : Finset ℕ) (b : ℕ) :
    ∑ j ∈ range b, (S.filter (fun i => b.Coprime (i+j))).card = S.card*b.totient := by
  calc
    _ = ∑ j ∈ range b, ∑ i ∈ S, if b.Coprime (i+j) then 1 else 0 := by
      simp only [← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter,sum_const,smul_eq_mul,mul_one,shifts]

/-- Brun–Titchmarsh type estimate with a divisor-count loss in the step.
The exact relative loss before the last inequality is b / φ(b). -/
theorem progression {S : Finset ℕ} (bp : 0 < b) (large : 8 ≤ m) (room : (8^m)^4 ≤ N)
    (ok : ∀ i ∈ S, i < N ∧ (a+b*i).Prime ∧ 8^m < a+b*i) :
    (S.card:ℝ) ≤ (b.divisors.card:ℝ)*(24*N/(m:ℝ)) := by
  have bound (j : ℕ) :
      ((S.filter (fun i => b.Coprime (i+j))).card:ℝ) ≤ 24*N/(m:ℝ) := by
    obtain ⟨w,good⟩ := translate_indices bp a (8^m) j
    refine le_trans ?_ (Local470.Rough.upper w N m large room)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨h,c⟩ := mem_filter.mp hi
    obtain ⟨le,pr,gt⟩ := ok i h
    exact mem_filter.mpr ⟨mem_range.mpr le,good i pr gt c⟩
  have h := sum_le_sum (s:=range b) (fun j _ => bound j)
  rw [← Nat.cast_sum,shift_sum,Nat.cast_mul,sum_const,nsmul_eq_mul,card_range] at h
  have charge : b ≤ b.divisors.card*b.totient := by
    calc
      _ = ∑ d ∈ b.divisors, d.totient := (Nat.sum_totient b).symm
      _ ≤ ∑ _d ∈ b.divisors, b.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr bp) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have tp : (0:ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr bp
  apply le_of_mul_le_mul_right _ tp
  exact h.trans ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast charge : (b:ℝ) ≤ b.divisors.card*(b.totient:ℝ))
    (by positivity)).trans_eq (by ring))

end Erdos470.Upper

#print axioms Erdos470.Upper.progression

/-! ## Geometric constraints from the two endpoints of a long run -/

namespace Erdos470.Upper
open Finset

variable {M p q l J r L b U : ℕ}

lemma Long.lower (a : Long M p q r L b l J U) : M ≤ 3*l*r := by
  have jr := a.jr
  have lp := a.lp
  have gap := a.gap
  have near := a.near
  have le : q ≤ 2*(l*p) := by have := Nat.le_mul_of_pos_left p lp; omega
  have hl : L+1 ≤ l*r := by
    rw [mul_comm]
    exact a.right.trans_le (Nat.mul_le_mul_right _ jr)
  apply le_of_mul_le_mul_right _ a.prime.pos
  calc
    _ = r*q+L*p+b := a.eq
    _ ≤ r*(2*(l*p))+(L+1)*p := by
      have mul := Nat.mul_le_mul_left r le
      have := a.br
      rw [add_mul,one_mul]
      omega
    _ ≤ r*(2*(l*p))+(l*r)*p := Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hl)
    _ = _ := by ring

/-- An integral multiple of p cannot switch between the two sides of the
open interval (0,p) as the perturbation changes sign. -/
lemma no_crossing {p t s w d b c : ℤ} (tp : 0 ≤ t) (sn : s ≤ 0)
    (bp : 0 < b) (bl : b < p) (cp : 0 < c) (cl : c < p)
    (e : b = w*p+t*d) (f : c = w*p+s*d) : False := by
  rcases le_or_gt w 0 with h|h
  · have u := mul_nonpos_of_nonpos_of_nonneg h (bp.trans bl).le
    rcases le_total d 0 with a|a
    · linarith only [e,bp,u,mul_nonpos_of_nonneg_of_nonpos tp a]
    · linarith only [f,cp,u,mul_nonpos_of_nonpos_of_nonneg sn a]
  · have u := le_mul_of_one_le_left (bp.trans bl).le (show 1 ≤ w by omega)
    rcases le_total d 0 with a|a
    · linarith only [f,cl,u,mul_nonneg_of_nonpos_of_nonpos sn a]
    · linarith only [e,bl,u,mul_nonneg tp a]

lemma Long.endpoint (a : Long M p q r L b l J U) :
    J ≤ l+(M-U+(U-M)) := by
  by_contra! h
  have jp := a.jp
  have lp := a.lp
  have lo := a.left
  have hi := a.right
  have coord := a.coord
  have gap := a.gap
  rw [add_mul,one_mul] at hi
  have low : l*r ≤ M := by have := Nat.le_mul_of_pos_right J lp; omega
  have up : M ≤ l*r+(l+1)*J := by rw [add_mul,one_mul,mul_comm l J]; omega
  obtain ⟨c,cp,cr,rel⟩ := a.last
  have bl : (l+1)*b < p := by
    have := Nat.mul_lt_mul_of_pos_left a.br (show 0 < l+1 by omega)
    rw [add_mul l 1 r,one_mul] at this
    omega
  have cl : (l+1)*c < p := by
    have := Nat.mul_lt_mul_of_pos_left cr (show 0 < l+1 by omega)
    rw [add_mul l 1 r,one_mul] at this
    omega
  have bp := a.bp
  have eq := a.eq
  zify at low up bl cl rel eq gap coord
  let d : ℤ := q-(l:ℤ)*p
  let t : ℤ := M-(l:ℤ)*r
  let w : ℤ := ((l:ℤ)+1)*((M:ℤ)-U)-d
  have e : ((l:ℤ)+1)*b = w*p+t*d := by
    unfold w t d
    rw [coord]
    linear_combination - ((l:ℤ)+1)*eq + ((q:ℤ)-l*p)*gap
  apply no_crossing (s:=t-((l:ℤ)+1)*J) (by unfold t; linarith only [low])
    (by unfold t; linarith only [up]) (by positivity) bl (by positivity) cl e
  unfold d at e ⊢
  linear_combination e + ((l:ℤ)+1)*rel

lemma Long.square (a : Long M p q r L b l J U) (small : l^4 ≤ M) :
    J^2*l^2 ≤ 16*M := by
  have e := a.endpoint
  by_cases h : J ≤ 2*l
  · calc
      _ ≤ (2*l)^2*l^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
      _ = 4*l^4 := by ring
      _ ≤ _ := by omega
  · have bound : J ≤ 2*(M-U+(U-M)) := by omega
    calc
      _ = J*l^2*J := by ring
      _ ≤ J*l^2*(2*(M-U+(U-M))) := Nat.mul_le_mul_left _ bound
      _ = 2*(J*l^2*(M-U+(U-M))) := by ring
      _ ≤ 2*(8*M) := Nat.mul_le_mul_left _ a.size
      _ = _ := by ring

end Erdos470.Upper

#print axioms Erdos470.Upper.Long.endpoint

/-! ## Summability of the loss in the progression sieve -/

namespace Erdos470.Upper
open Finset

noncomputable def loss (l : ℕ) : ℝ := ((l+1).divisors.card:ℝ)

lemma loss_pos (l : ℕ) : 1 ≤ loss l := by
  have h : (l+1).divisors.Nonempty := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  unfold loss
  exact_mod_cast h.card_pos

lemma loss_sum {n : ℕ} (h : 0 < n) :
    ∑ l ∈ Icc 1 n, loss l*(1/(l:ℝ)^2) ≤ 16 := by
  let T := Icc 1 (n+1)
  let f (l a b : ℕ) := if l+1 = a*b then 4*(1/(a:ℝ)^2)*(1/(b:ℝ)^2) else 0
  have nn (l a b : ℕ) : 0 ≤ f l a b := by unfold f; split <;> positivity
  have main (l : ℕ) (hl : l ∈ Icc 1 n) :
      loss l*(1/(l:ℝ)^2) ≤ ∑ a ∈ T, ∑ b ∈ T, f l a b := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hl
    have sub : (l+1).divisors ⊆ T := by
      intro a ha
      have := Nat.le_of_dvd (show 0 < l+1 by omega) (Nat.dvd_of_mem_divisors ha)
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,by omega⟩
    rw [loss,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => sum_nonneg fun b _ => nn l a b))
    apply sum_le_sum
    intro a ha
    obtain ⟨b,e⟩ := Nat.dvd_of_mem_divisors ha
    have hb : b ∈ T := sub (Nat.mem_divisors.mpr ⟨⟨a,by rw [e,mul_comm]⟩,by omega⟩)
    apply le_trans _ (single_le_sum (f:=f l a) (fun b _ => nn _ _ _) hb)
    unfold f
    rw [ite_eq_left e,show 4*(1/(a:ℝ)^2)*(1/(b:ℝ)^2) = 4/((a:ℝ)*b)^2 by
      simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]; ring,← Nat.cast_mul,← e,Nat.cast_succ]
    have ll : (1:ℝ) ≤ l := by exact_mod_cast lo
    field_simp
    nlinarith
  apply (sum_le_sum main).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ T, ∑ b ∈ T, 4*(1/(a:ℝ)^2)*(1/(b:ℝ)^2) := by
      apply sum_le_sum
      intro a _
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      let A := (Icc 1 n).filter (fun l => l+1 = a*b)
      have card : A.card ≤ 1 := card_le_one.mpr (by
        intro x hx y hy
        exact Nat.add_right_cancel ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
      unfold f
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast card)
    _ = 4*(∑ a ∈ T, 1/(a:ℝ)^2)*(∑ b ∈ T, 1/(b:ℝ)^2) := by
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
    _ ≤ 4*2*2 := by
      have aux : ∑ a ∈ T, 1/(a:ℝ)^2 ≤ 2 := squares _ (by omega)
      gcongr
    _ = _ := by norm_num

end Erdos470.Upper
