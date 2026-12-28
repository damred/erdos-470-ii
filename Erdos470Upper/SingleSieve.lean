/-
Erdős 470(ii). The cutoff for single rows and one prime saving for longer runs.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.Elementary

@[expose] public section

namespace Erdos470.Upper
open Finset Local470.Rough

variable {M k K r p q L b : ℕ} {x : ℝ}

/-- The one-row case forces a large product when the gap is small. -/
lemma Entry.cutoff (a : Entry M p q r L b) (h : L*p < q)
    (defM : M+1 = 2^(k+1)) (size : ((2^k*p*q:ℕ):ℝ) ≤ x)
    (hi : x < 8^(K+1)) (le : k ≤ K) :
    2^k ≤ r*2^(3*(K-k)+5) := by
  have eq := a.eq
  have rp := a.pos
  have bp := a.br
  have gap := a.gap
  have pq := a.lt
  rw [pow_succ] at defM
  have mk : 2^k ≤ M := by have : 1 ≤ 2^k := Nat.one_le_two_pow; omega
  have cost : M*p ≤ 3*r*q := by
    have := Nat.le_mul_of_pos_left q rp
    rw [mul_assoc]
    omega
  have small : 2^k*p*q ≤ 8^(K+1) := by exact_mod_cast (size.trans hi.le)
  apply le_of_mul_le_mul_left _ (show (0:ℕ) < 8^k by positivity)
  calc
    _ = 2^k*2^k*(2^k*2^k) := by rw [show (8:ℕ) = 2*2*2 by rfl,mul_pow,mul_pow]; ring
    _ ≤ 2^k*p*(M*p) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul mk (by omega))
    _ ≤ 2^k*p*(3*r*q) := Nat.mul_le_mul_left _ cost
    _ = 3*r*(2^k*p*q) := by ring
    _ ≤ 4*r*8^(K+1) := Nat.mul_le_mul (by omega) small
    _ = _ := by
      conv_lhs => rw [show K+1 = k+(K-k)+1 by omega,pow_succ,pow_add]
      rw [pow_add 2 _ 5,pow_mul,show (2:ℕ)^3 = 8 by rfl]
      ring

/-- Primes above the detector threshold in an arbitrary interval. -/
def primeBox (v N m : ℕ) : Finset ℕ :=
  (clean v N (8^m)).image (fun i => v+i)

lemma in_box {v N m : ℕ} (a : p.Prime) (big : 8^m < p)
    (lo : v ≤ p) (hi : p < v+N) : p ∈ primeBox v N m := by
  refine mem_image.mpr ⟨p-v,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  rw [Nat.add_sub_of_le lo,a.minFac_eq]
  exact big

lemma box_count (v N m : ℕ) (large : 8 ≤ m) (room : (8^m)^4 ≤ N) :
    ((primeBox v N m).card:ℝ) ≤ 24*N/(m:ℝ) :=
  (Nat.cast_le.mpr card_image_le).trans (Local470.Rough.upper v N m large room)

/-- Only a bounded number of dyadic gaps are relevant near the top exponent. -/
lemma dyadic_gap (a : Entry M p q r L b) (h : L*p < q)
    (defM : M+1 = 2^(k+1)) (size : ((2^k*p*q:ℕ):ℝ) ≤ x)
    (hi : x < 8^(K+1)) (le : k ≤ K) :
    ∃ j ∈ Icc (k-(3*(K-k)+5)) k, 2^j ≤ r ∧ r < 2^j+2^j := by
  obtain ⟨j,l,u⟩ := exists_nat_pow_near a.pos (by decide : (1:ℕ) < 2)
  have cut := a.cutoff h defM size hi le
  have sm := a.small
  have b1 : j ≤ k := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) h'
    omega
  have b2 : k < j+1+(3*(K-k)+5) := by
    by_contra! h'
    have t := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) h'
    rw [pow_add] at t
    exact (Nat.mul_lt_mul_of_pos_right u (show 0 < 2^(3*(K-k)+5) by positivity)).not_ge
      (t.trans cut)
  rw [pow_succ] at u
  exact ⟨j,mem_Icc.mpr ⟨by omega,b1⟩,l,by omega⟩

lemma short_box {S : Finset (ℕ × ℕ)} {m R : ℕ} (large : 8 ≤ m)
    (room : (8^m)^4 ≤ R)
    (ok : ∀ t ∈ S, ∃ r L b, Entry M t.1 t.2 r L b ∧ L*t.1 < t.2 ∧ R ≤ r ∧ r < R+R) :
    (S.card:ℝ) ≤ 48*M/(m:ℝ) := by
  let R' (t : ℕ × ℕ) (p : ℕ) := t.1 = p ∧
    ∃ r L b, Entry M t.1 t.2 r L b ∧ L*t.1 < t.2 ∧ R ≤ r ∧ r < R+R
  have big : 8^m ≤ R := by
    have h := Nat.pow_le_pow_right (by positivity : 0 < 8^m) (by decide : 1 ≤ 4)
    rw [pow_one] at h
    exact h.trans room
  have rp : 0 < R := lt_of_lt_of_le (by positivity : 0 < 8^m) big
  calc
    _ ≤ ∑ _p ∈ primeBox (M+R) R m, 2*(M:ℝ)/R := by
      apply by_labels _ R'
      · intro t ht
        obtain ⟨r,L,b,a,h,lo,hi⟩ := ok t ht
        have sm := a.small
        have gap := a.gap
        exact ⟨t.1,in_box a.prime (by omega) (by omega) (by omega),rfl,ok t ht⟩
      intro p hp A hA
      have c : A.card ≤ (range (2*M/R)).card := by
        apply unique_label _ (fun t L => t.1 = p ∧ ∃ r b, Entry M t.1 t.2 r L b)
        · intro t ht
          obtain ⟨e,r,L,b,a,h,lo,_⟩ := hA t ht
          have u := (Nat.le_div_iff_mul_le a.pos).mp (a.single h)
          have v := (Nat.le_div_iff_mul_le rp).mpr ((Nat.mul_le_mul_left _ lo).trans u)
          exact ⟨L,mem_range.mpr v,e,r,b,a⟩
        rintro L _ ⟨s,t⟩ ⟨s',t'⟩ ⟨e,r,b,a⟩ ⟨e',r',b',a'⟩
        change s = p at e
        change s' = p at e'
        subst s s'
        have id : r = r' := Nat.add_left_cancel (a.gap.symm.trans a'.gap)
        subst r'
        exact Prod.ext rfl (a.unique a')
      rw [card_range] at c
      have le : (((2*M/R:ℕ)):ℝ) ≤ ((2*M:ℕ):ℝ)/R := Nat.cast_div_le
      push_cast at le
      exact (Nat.cast_le.mpr c).trans le
    _ ≤ 24*R/(m:ℝ)*(2*(M:ℝ)/R) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_count _ _ _ large room) (by positivity)
    _ = _ := by
      have : 0 < m := by omega
      field_simp
      ring

theorem short_sieved {S : Finset (ℕ × ℕ)} {m : ℕ} (large : 8 ≤ m)
    (near : 12*m + 3*(K-k) + 5 ≤ k)
    (defM : M+1 = 2^(k+1)) (hi : x < 8^(K+1)) (le : k ≤ K)
    (ok : ∀ t ∈ S, Short M t ∧ ((2^k*t.1*t.2:ℕ):ℝ) ≤ x) :
    (S.card:ℝ) ≤ (3*(K-k : ℕ)+6:ℝ)*(48*M/(m:ℝ)) := by
  let T := Icc (k-(3*(K-k)+5)) k
  let R (t : ℕ × ℕ) (j : ℕ) := ∃ r L b, Entry M t.1 t.2 r L b ∧
    L*t.1 < t.2 ∧ 2^j ≤ r ∧ r < 2^j+2^j
  calc
    _ ≤ ∑ _j ∈ T, (48*(M:ℝ)/m) := by
      apply by_labels _ R
      · intro t ht
        obtain ⟨⟨r,L,b,a,h⟩,s⟩ := ok t ht
        obtain ⟨j,hj,low,up⟩ := dyadic_gap a h defM s hi le
        exact ⟨j,hj,r,L,b,a,h,low,up⟩
      intro j hj A hA
      have jl := (mem_Icc.mp hj).1
      apply short_box large (R:=2^j) _ hA
      rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by
      have e : T.card = 3*(K-k)+6 := by unfold T; rw [Nat.card_Icc]; omega
      rw [sum_const,nsmul_eq_mul,e]
      push_cast
      rfl

end Erdos470.Upper

#print axioms Erdos470.Upper.short_sieved

/-! ## Prime savings on the two halves of the hyperbola of long runs -/

namespace Erdos470.Upper
open Finset

variable {m M N l t p q r L b J U : ℕ}

/-- Sieve the first coordinate in an interval of diameter at most 3N/s.
The factor s is a bound on the number of partners for each first prime. -/
lemma sieve_strip {S : Finset (ℕ × ℕ)} {s : ℕ} (large : 8 ≤ m) (sp : 0 < s)
    (room : s*(8^m)^4 ≤ N)
    (prime : ∀ a ∈ S, a.1.Prime ∧ 8^m < a.1)
    (width : ∀ a ∈ S, ∀ b ∈ S, s*b.1 ≤ s*a.1+3*N)
    (fibres : ∀ p : ℕ, ∀ T : Finset (ℕ × ℕ), T ⊆ S → (∀ a ∈ T, a.1 = p) → T.card ≤ s) :
    (S.card:ℝ) ≤ 96*N/(m:ℝ) := by
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha,low⟩ := S.exists_min_image Prod.fst ne
    let B := 4*N/s
    have ns : s ≤ N := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (8^m)^4)).trans room
    have rb : (8^m)^4 ≤ B := by
      apply (Nat.le_div_iff_mul_le sp).mpr
      rw [mul_comm]
      omega
    let box := primeBox a.1 B m
    calc
      _ ≤ ∑ _p ∈ box, (s:ℝ) := by
        apply by_labels _ (fun x p => x ∈ S ∧ x.1 = p)
        · intro x hx
          have w := width a ha x hx
          have d : x.1-a.1+1 ≤ B := by
            apply (Nat.le_div_iff_mul_le sp).mpr
            rw [mul_comm,mul_add,mul_one,Nat.mul_sub]
            omega
          exact ⟨x.1,in_box (prime x hx).1 (prime x hx).2 (low x hx) (by omega),hx,rfl⟩
        intro p _ T hT
        exact Nat.cast_le.mpr (fibres p T (fun x hx => (hT x hx).1) (fun x hx => (hT x hx).2))
      _ ≤ 24*B/(m:ℝ)*s := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (box_count _ _ _ large rb) (by positivity)
      _ = 24*((B:ℝ)*s)/m := by ring
      _ ≤ 24*(4*(N:ℝ))/m := by
        have h : (B:ℝ)*s ≤ 4*N := by exact_mod_cast Nat.div_mul_le_self (4*N) s
        gcongr
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

lemma Long.span (a : Long M p q r L b l J U) :
    l*p + J*l ≤ l*M+U ∧ l*M+U < l*p + J*l+l := by
  have h := a.right
  rw [add_mul,one_mul] at h
  have low := a.left
  rw [a.coord,a.gap,mul_add]
  omega

/-- Hold J fixed. The coordinate U varies over a band of width 2N. -/
lemma sieve_J {S : Finset (ℕ × ℕ)} (large : 8 ≤ m) (lp : 0 < l)
    (room : l*(8^m)^4 ≤ N) (big : 8^m ≤ M)
    (ok : ∀ a ∈ S, ∃ r L b U, Long M a.1 a.2 r L b l J U ∧ M-U+(U-M) ≤ N) :
    (S.card:ℝ) ≤ 96*N/(m:ℝ) := by
  apply sieve_strip large lp room
  · intro a ha
    obtain ⟨r,L,b,U,h,_⟩ := ok a ha
    exact ⟨h.prime,by rw [h.gap]; exact big.trans_lt (Nat.lt_add_of_pos_right h.pos)⟩
  · intro a ha a' ha'
    obtain ⟨r,L,b,U,h,w⟩ := ok a ha
    obtain ⟨r',L',b',U',h',w'⟩ := ok a' ha'
    have one := h.span.2
    have two := h'.span.1
    have small : l ≤ N := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (8^m)^4)).trans room
    omega
  · intro p T sub same
    have c : T.card ≤ (Ico (J*l) ((J+1)*l)).card := by
      apply unique_label _ (fun x L => x.1 = p ∧ ∃ r b, Entry M p x.2 r L b)
      · intro x hx
        obtain ⟨r,L,b,U,h,_⟩ := ok x (sub hx)
        refine ⟨L,mem_Ico.mpr ⟨h.left,h.right⟩,same x hx,r,b,?_⟩
        rw [← same x hx]
        exact h.toEntry
      rintro L _ ⟨x,y⟩ ⟨x',y'⟩ ⟨hx,r,b,h⟩ ⟨hx',r',b',h'⟩
      have e : r = r' := Nat.add_left_cancel (h.gap.symm.trans h'.gap)
      subst r'
      exact Prod.ext (hx.trans hx'.symm) (h.unique h')
    rwa [Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left] at c

/-- Hold U fixed. The first prime now identifies the entire pair. -/
lemma sieve_U {S : Finset (ℕ × ℕ)} (large : 8 ≤ m) (_lp : 0 < l)
    (room : (8^m)^4 ≤ N) (big : 8^m ≤ M)
    (ok : ∀ a ∈ S, ∃ r L b J, Long M a.1 a.2 r L b l J U ∧ J ≤ N) :
    (S.card:ℝ) ≤ 96*N/(m:ℝ) := by
  apply sieve_strip large (s:=1) (by decide) (by simpa)
  · intro a ha
    obtain ⟨r,L,b,J,h,_⟩ := ok a ha
    exact ⟨h.prime,by rw [h.gap]; exact big.trans_lt (Nat.lt_add_of_pos_right h.pos)⟩
  · intro a ha a' ha'
    obtain ⟨r,L,b,J,h,w⟩ := ok a ha
    obtain ⟨r',L',b',J',h',w'⟩ := ok a' ha'
    have one := h.span.2
    have two := h'.span.1
    have := Nat.mul_le_mul_right l w
    have e : a'.1 < a.1+N+1 := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le l)
      rw [mul_add,mul_one,mul_add,mul_comm l N]
      omega
    omega
  · intro p T sub same
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨r,L,b,J,h,_⟩ := ok x (sub hx)
    obtain ⟨r',L',b',J',h',_⟩ := ok y (sub hy)
    have e := (same x hx).trans (same y hy).symm
    have re : r = r' := Nat.add_left_cancel (h.gap.symm.trans (e.trans h'.gap))
    subst r'
    have ll : L = L' := Nat.add_left_cancel (h.coord.symm.trans h'.coord)
    subst L'
    have entry : Entry M x.1 y.2 r L b' := e.symm ▸ h'.toEntry
    exact Prod.ext e (h.toEntry.unique entry)

end Erdos470.Upper

/-! ## Sum over the smaller hyperbola coordinate and the common step -/

namespace Erdos470.Upper
open Finset

lemma split_cost {α : Type} {S : Finset α} (P Q : α → Prop) {a b : ℝ}
    (cover : ∀ x ∈ S, P x ∨ Q x)
    (left : ∀ A : Finset α, (∀ x ∈ A, P x) → (A.card:ℝ) ≤ a)
    (right : ∀ A : Finset α, (∀ x ∈ A, Q x) → (A.card:ℝ) ≤ b) :
    (S.card:ℝ) ≤ a+b := by
  classical
  have h := add_le_add (left (S.filter P) (fun _ hx => (mem_filter.mp hx).2))
    (right (S.filter (fun x => ¬P x)) (by
      intro x hx
      obtain ⟨hs,hn⟩ := mem_filter.mp hx
      exact (cover x hs).resolve_left hn))
  rwa [← Nat.cast_add,card_filter_add_card_filter_not] at h

variable {m M N l t p q r L b J U k : ℕ}

lemma hyperbola_room (big : (m*m*(8^m)^4)^2 ≤ M)
    (small : l ≤ m) (tl : t^2*l^2 ≤ 8*M) (lp : 0 < l) (tp : 0 < t) :
    l*(8^m)^4 ≤ 8*M/(t*l^2) := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have e : l*(8^m)^4*(t*l^2) = t*l*(l*l*(8^m)^4) := by ring
  rw [e]
  have h : (l*l*(8^m)^4)^2 ≤ 8*M :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul small small)) _).trans
      (big.trans (by omega))
  rw [← mul_pow] at tl
  rcases le_total (t*l) (l*l*(8^m)^4) with le|le
  · rw [sq] at h
    exact (Nat.mul_le_mul_right _ le).trans h
  · rw [sq] at tl
    exact (Nat.mul_le_mul_left _ le).trans tl

/-- At fixed step use the smaller of J and the distance from U to M.
This keeps the sieved interval long on either side of the hyperbola. -/
lemma min_count {S : Finset (ℕ × ℕ)} (large : 8 ≤ m) (lp : 0 < l) (tp : 0 < t)
    (big : (m*m*(8^m)^4)^2 ≤ M) (z : 8^m ≤ M) (small : l ≤ m)
    (ok : ∀ a ∈ S, ∃ r L b J U, Long M a.1 a.2 r L b l J U ∧ t = min J (M-U+(U-M))) :
    (S.card:ℝ) ≤ 2304*M/(m:ℝ)*(1/(l:ℝ)^2)*(1/(t:ℝ)) := by
  by_cases ne : S.Nonempty
  · let N := 8*M/(t*l^2)
    have room : l*(8^m)^4 ≤ N := by
      obtain ⟨a,ha⟩ := ne
      obtain ⟨r,L,b,J,U,h,e⟩ := ok a ha
      apply hyperbola_room big small _ lp tp
      have jt : t ≤ J := by omega
      have ut : t ≤ M-U+(U-M) := by omega
      calc
        _ = t*l^2*t := by ring
        _ ≤ J*l^2*(M-U+(U-M)) := Nat.mul_le_mul (Nat.mul_le_mul_right _ jt) ut
        _ ≤ _ := h.size
    let A (a : ℕ × ℕ) := ∃ r L b U, Long M a.1 a.2 r L b l t U ∧ M-U+(U-M) ≤ N
    let B (a : ℕ × ℕ) := ∃ U ∈ ({M-t,M+t} : Finset ℕ), ∃ r L b J,
      Long M a.1 a.2 r L b l J U ∧ J ≤ N
    calc
      _ ≤ 96*N/(m:ℝ) + 2*(96*N/(m:ℝ)) := by
        apply split_cost A B
        · intro a ha
          obtain ⟨r,L,b,J,U,h,e⟩ := ok a ha
          have size := h.size
          rcases le_total J (M-U+(U-M)) with hj|hj
          · rw [min_eq_left hj] at e
            subst J
            rw [mul_comm] at size
            exact .inl ⟨r,L,b,U,h,(Nat.le_div_iff_mul_le (by positivity)).mpr size⟩
          · rw [min_eq_right hj] at e
            have u : U ∈ ({M-t,M+t} : Finset ℕ) := by
              simp only [mem_insert,mem_singleton]
              omega
            refine .inr ⟨U,u,r,L,b,J,h,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
            rw [e]
            exact le_trans (le_of_eq (by ring)) size
        · exact fun _ h => sieve_J large lp room z h
        intro T hT
        calc
          _ ≤ ∑ _U ∈ ({M-t,M+t} : Finset ℕ), 96*N/(m:ℝ) := by
            apply by_labels _ (fun a U => ∃ r L b J, Long M a.1 a.2 r L b l J U ∧ J ≤ N) _ hT
            intro U _ C hC
            exact sieve_U large lp ((Nat.le_mul_of_pos_left _ lp).trans room) z hC
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            have c : ({M-t,M+t} : Finset ℕ).card ≤ 2 :=
              (card_insert_le _ _).trans (by simp)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
      _ = 288*(N:ℝ)/m := by ring
      _ ≤ 288*(8*(M:ℝ)/(t*l^2:ℝ))/m := by
        have h : (N:ℝ) ≤ ((8*M:ℕ):ℝ)/((t*l^2:ℕ):ℝ) := Nat.cast_div_le
        push_cast at h
        gcongr
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

lemma square_tail (m N : ℕ) (mp : 0 < m) (mn : m ≤ N) :
    ∑ i ∈ Ioc m N, 1/(i:ℝ)^2 ≤ 1/(m:ℝ)-1/(N:ℝ) := by
  induction N, mn using Nat.le_induction with
  | base => simp
  | succ N mn ih =>
    have h : Ioc m (N+1) = insert (N+1) (Ioc m N) := by
      ext
      simp only [mem_insert,mem_Ioc]
      omega
    rw [h,sum_insert (by simp),add_comm]
    refine (add_le_add ih le_rfl).trans ?_
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    rw [Nat.cast_succ]
    field_simp
    nlinarith

def AtStep (M l : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ r L b J U, Long M x.1 x.2 r L b l J U

lemma at_step {S : Finset (ℕ × ℕ)} (bound : M ≤ 2^k)
    (ok : ∀ a ∈ S, AtStep M l a) :
    (S.card:ℝ) ≤ (16*M*((k:ℝ)+1))*(1/(l:ℝ)^2) := by
  calc
    _ ≤ ∑ J ∈ Icc 1 ((2:ℕ)^k), 16*(M:ℝ)*(1/(J:ℝ))*(1/(l:ℝ)^2) := by
      apply by_labels _ (fun x J => ∃ r L b U, Long M x.1 x.2 r L b l J U)
      · intro x hx
        obtain ⟨r,L,b,J,U,a⟩ := ok x hx
        exact ⟨J,mem_Icc.mpr ⟨a.jp,(a.jr.trans a.small).le.trans bound⟩,r,L,b,U,a⟩
      exact fun _ _ _ h => cell_count h
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (harmonic k) (by positivity)) (by positivity)

lemma at_step_sieved {S : Finset (ℕ × ℕ)} (bound : M ≤ 2^k)
    (large : 8 ≤ m) (big : (m*m*(8^m)^4)^2 ≤ M) (z : 8^m ≤ M)
    (lp : 0 < l) (small : l ≤ m) (ok : ∀ a ∈ S, AtStep M l a) :
    (S.card:ℝ) ≤ (2304*M/(m:ℝ)*(1/(l:ℝ)^2))*((k:ℝ)+1) := by
  calc
    _ ≤ ∑ t ∈ Icc 1 ((2:ℕ)^k), 2304*M/(m:ℝ)*(1/(l:ℝ)^2)*(1/(t:ℝ)) := by
      apply by_labels _ (fun x t => ∃ r L b J U, Long M x.1 x.2 r L b l J U ∧
        t = min J (M-U+(U-M)))
      · intro x hx
        obtain ⟨r,L,b,J,U,a⟩ := ok x hx
        have ne := a.ne
        have := a.jp
        have ju := (a.jr.trans a.small).le.trans bound
        exact ⟨min J (M-U+(U-M)),mem_Icc.mpr ⟨by omega,by omega⟩,r,L,b,J,U,a,rfl⟩
      exact fun t ht _ h => min_count large lp (mem_Icc.mp ht).1 big z small h
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic k) (by positivity)

theorem many_sieved {S : Finset (ℕ × ℕ)} (bound : M ≤ 2^k)
    (large : 8 ≤ m) (big : (m*m*(8^m)^4)^2 ≤ M) (z : 8^m ≤ M)
    (ok : ∀ x ∈ S, Many M x) :
    (S.card:ℝ) ≤ 4624*M*((k:ℝ)+1)/m := by
  have mp : 0 < m := by omega
  have mm : m ≤ 2*M := by
    have le : m ≤ 8^m := (Nat.lt_two_pow_self (n:=m)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 8) m)
    omega
  let R (x : ℕ × ℕ) (l : ℕ) := AtStep M l x
  let A (x : ℕ × ℕ) := ∃ l ∈ Icc 1 m, R x l
  let B (x : ℕ × ℕ) := ∃ l ∈ Ioc m (2*M), R x l
  calc
    _ ≤ (2304*M/(m:ℝ)*2)*((k:ℝ)+1) + (16*M*((k:ℝ)+1))*(1/(m:ℝ)) := by
      apply split_cost A B
      · intro x hx
        obtain ⟨r,L,b,l,J,U,h⟩ := ok x hx
        have ub := (Nat.le_mul_of_pos_right _ h.pos).trans h.bound
        rcases le_or_gt l m with t|t
        · exact .inl ⟨l,mem_Icc.mpr ⟨h.lp,t⟩,r,L,b,J,U,h⟩
        · exact .inr ⟨l,mem_Ioc.mpr ⟨t,ub⟩,r,L,b,J,U,h⟩
      · intro S h
        calc
          _ ≤ ∑ l ∈ Icc 1 m, (2304*M/(m:ℝ)*(1/(l:ℝ)^2))*((k:ℝ)+1) :=
            by_labels _ R _ h fun l hl T t =>
              at_step_sieved bound large big z (mem_Icc.mp hl).1 (mem_Icc.mp hl).2 t
          _ ≤ _ := by
            rw [← sum_mul,← mul_sum]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (squares _ (by omega)) (by positivity)) (by positivity)
      · intro S h
        calc
          _ ≤ ∑ l ∈ Ioc m (2*M), (16*M*((k:ℝ)+1))*(1/(l:ℝ)^2) :=
            by_labels _ R _ h fun _ _ _ t => at_step bound t
          _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left
              ((square_tail m (2*M) mp mm).trans (sub_le_self _ (by positivity))) (by positivity)
    _ = _ := by ring

end Erdos470.Upper

#print axioms Erdos470.Upper.many_sieved
