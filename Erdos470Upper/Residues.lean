/-
Erdős 470(ii). The residue obstruction, constant step and unique coordinates.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Growth

@[expose] public section

namespace Erdos470.Upper
open Finset OMA.PrimitiveWeirdDivisors

/-- Binary expansion with the divisibility information retained. -/
lemma binary (k c : ℕ) (h : c < 2^(k+1)) :
    ∃ S : Finset ℕ, S ⊆ (2^k).divisors ∧ ∑ t ∈ S, t = c := by
  induction k generalizing c with
  | zero =>
    norm_num at h
    interval_cases c
    · exact ⟨∅, empty_subset _, sum_empty⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    rw [pow_succ 2 (k+1)] at h
    obtain ⟨S,sub,eq⟩ := ih (c % 2^(k+1)) (Nat.mod_lt _ (by positivity))
    have liftS : S ⊆ (2^(k+1)).divisors := by
      intro t ht
      exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors (sub ht))
        (pow_dvd_pow _ (by omega : k ≤ k+1)), by positivity⟩
    by_cases small : c < 2^(k+1)
    · exact ⟨S,liftS,eq.trans (Nat.mod_eq_of_lt small)⟩
    have fresh : 2^(k+1) ∉ S := by
      intro ht
      have le := Nat.le_of_dvd (by positivity : 0 < 2^k) (Nat.dvd_of_mem_divisors (sub ht))
      rw [pow_succ] at le
      have : 0 < 2^k := by positivity
      omega
    refine ⟨insert (2^(k+1)) S, insert_subset (Nat.mem_divisors.mpr
      ⟨dvd_refl _, by positivity⟩) liftS, ?_⟩
    rw [sum_insert fresh,eq,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

lemma scale_sum (S : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ t ∈ S.image (fun i => i*p), t) = (∑ i ∈ S, i)*p := by
  have inj : Function.Injective (fun i : ℕ => i*p) := fun _ _ e => Nat.mul_right_cancel hp e
  rw [sum_image inj.injOn,← sum_mul]

/-- Three independent binary expansions give distinct proper divisors. -/
lemma attainable {k p q a i c : ℕ} (hq : q.Prime) (hp : 2^k < p) (pq : p < q)
    (ha : a < 2^(k+1)) (hi : i < 2^(k+1)) (hc : c < 2^(k+1)) :
    ∃ S : Finset ℕ, S ⊆ (2^k*p*q).properDivisors ∧ ∑ t ∈ S, t = i*q+a*p+c := by
  obtain ⟨A,sA,eA⟩ := binary _ _ ha
  obtain ⟨I,sI,eI⟩ := binary _ _ hi
  obtain ⟨C,sC,eC⟩ := binary _ _ hc
  have one : 1 ≤ 2^k := Nat.one_le_two_pow
  have pp : 1 < p := one.trans_lt hp
  have pk : 0 < 2^k := one
  have bounds : ∀ t ∈ (2^k).divisors, 0 < t ∧ t ≤ 2^k :=
    fun t ht => ⟨Nat.pos_of_mem_divisors ht,Nat.le_of_dvd pk (Nat.dvd_of_mem_divisors ht)⟩
  let U := I.image (fun t => t*q)
  let V := A.image (fun t => t*p)
  have uv : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro z hu hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨s,_,e⟩ := mem_image.mp hu
    obtain ⟨pos,le⟩ := bounds t (sA ht)
    have div : q ∣ t*p := ⟨s,by rw [← e,mul_comm]⟩
    rcases hq.dvd_mul.mp div with d|d
    · have := Nat.le_of_dvd pos d
      omega
    · exact pq.not_ge (Nat.le_of_dvd (by omega) d)
  have uc : Disjoint (U ∪ V) C := by
    refine disjoint_left.mpr ?_
    intro z hz hc'
    have lt := (bounds z (sC hc')).2.trans_lt hp
    rcases mem_union.mp hz with h|h
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (lt.trans pq).not_ge (Nat.le_mul_of_pos_left _ (bounds t (sI ht)).1)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact lt.not_ge (Nat.le_mul_of_pos_left _ (bounds t (sA ht)).1)
  have big := lt_mul_of_one_lt_right pk pp
  have bigger := lt_mul_of_one_lt_right (Nat.mul_pos pk (by omega : 0 < p)) hq.one_lt
  refine ⟨(U ∪ V) ∪ C,?_,?_⟩
  · intro z hz
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hz with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        exact ⟨Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left
          (Nat.dvd_of_mem_divisors (sI ht)) p) q,
          Nat.mul_lt_mul_of_pos_right ((bounds t (sI ht)).2.trans_lt big) hq.pos⟩
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        exact ⟨dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right
          (Nat.dvd_of_mem_divisors (sA ht)) p) q,
          (Nat.mul_le_mul_right _ (bounds t (sA ht)).2).trans_lt bigger⟩
    · exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Nat.dvd_of_mem_divisors (sC h)) p) q,
        (bounds z (sC h)).2.trans_lt (big.trans bigger)⟩
  · rw [sum_union uc,sum_union uv,scale_sum I hq.pos,scale_sum A (by omega : 0 < p),eI,eA,eC]

/-- The gap condition needed in the upper bound. Each row is a division with
remainder in the short interval strictly between M and p. -/
structure Run (M p q r E : ℕ) : Prop where
  prime : p.Prime
  prime' : q.Prime
  lt : p < q
  gap : p = M+r
  pos : 0 < r
  small : r < M
  excess : r*q + E = M*p + M
  rows : ∀ i : ℕ, i*q ≤ E → ∃ a b : ℕ,
    E = i*q+a*p+M+b ∧ 0 < b ∧ b < r

theorem necessary {k M p q : ℕ} (defM : M+1 = 2^(k+1))
    (h : Counting.ValidPair k (p,q)) :
    ∃ r E : ℕ, Run M p q r E := by
  change p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ PrimitiveWeird (2^k*p*q) at h
  obtain ⟨hp,hq,gt,lt,w⟩ := h
  have pow : M+1 = 2*2^k := by rw [defM,pow_succ,mul_comm]
  have small : 2^k ≤ M := by have : 1 ≤ 2^k := Nat.one_le_two_pow; omega
  have sig : (∑ t ∈ (2^k).divisors, t) = M := by have := sig_two_pow k; omega
  have sp : (∑ t ∈ (2^k*p).divisors, t) = M*(p+1) := by
    rw [sig_mul (cop_two_pow hp gt k),sig_prime hp,sig]
  have defic := Counting.cofactor_deficient (Nat.mul_pos (by positivity) hp.pos) hq.one_lt w
  rw [sp,← mul_assoc,← pow,add_mul,mul_add,mul_one,one_mul] at defic
  have mp : M < p := by omega
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le mp.le
  have rp : 0 < r := by omega
  have cq : (2^k*p).Coprime q :=
    Nat.Coprime.mul_left (cop_two_pow hq (gt.trans lt) k)
      ((Nat.coprime_primes hp hq).2 lt.ne)
  set n := 2^k*p*q with en
  have sn : (∑ t ∈ n.divisors, t) = M*(p+1)*(q+1) := by
    rw [en,sig_mul cq,sp,sig_prime hq]
  have ab := Nat.abundant_iff_sum_divisors.mp w.1.1
  obtain ⟨E,eE⟩ := Nat.exists_eq_add_of_le ab.le
  have excess : r*q + E = M*p + M := by
    have two : 2*n = (M+1)*p*q := by rw [pow,en]; ring
    rw [sn,two] at eE
    have f := congrArg (fun t => t*q) er
    nlinarith only [eE,f]
  have ban : ∀ i a c : ℕ, i ≤ M → a ≤ M → c ≤ M → E ≠ i*q+a*p+c := by
    intro i a c hi ha hc bad
    obtain ⟨T,sub,eq⟩ := attainable hq (small.trans_lt mp) lt
      (a:=a) (i:=i) (c:=c) (by omega) (by omega) (by omega)
    apply w.1.2
    refine ⟨Nat.mul_pos (Nat.mul_pos (by positivity) hp.pos) hq.pos,n.properDivisors \ T,sdiff_subset,?_⟩
    subst n
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,← sum_sdiff sub,eq] at eE
    omega
  have low : M < E := by
    by_contra! h
    exact ban 0 0 E (by omega) (by omega) h (by simp)
  have high : E < M*p := by have := Nat.le_mul_of_pos_left q rp; omega
  have rm : r < M := by
    by_contra! h
    have := Nat.mul_le_mul h lt.le
    omega
  refine ⟨r,E,hp,hq,lt,er,rp,rm,excess,?_⟩
  intro i hi
  let a := (E-i*q)/p
  let c := (E-i*q)%p
  have eq : E = i*q+a*p+c := by
    have e : c+p*a = E-i*q := Nat.mod_add_div _ _
    rw [mul_comm p] at e
    omega
  have im : i ≤ M := by
    by_contra! h
    have := Nat.mul_le_mul h.le lt.le
    omega
  have am : a ≤ M := by
    by_contra! h
    have := Nat.mul_le_mul_right p h.le
    omega
  have cm : M < c := by
    by_contra! h
    exact ban i a c im am h eq
  have cp : c < p := Nat.mod_lt _ hp.pos
  exact ⟨a,c-M,by omega,by omega,by omega⟩

end Erdos470.Upper

#print axioms Erdos470.Upper.necessary

/-! ## A short run of residues has constant step -/

namespace Erdos470.Upper
open Finset

/-- The first quotient L and remainder M+b determine q from p. -/
structure Entry (M p q r L b : ℕ) : Prop where
  prime : p.Prime
  prime' : q.Prime
  lt : p < q
  gap : p = M+r
  pos : 0 < r
  small : r < M
  eq : M*p = r*q+L*p+b
  bp : 0 < b
  br : b < r

variable {M p q r E L b : ℕ}

lemma Entry.unique {q' b' : ℕ} (a : Entry M p q r L b) (a' : Entry M p q' r L b') :
    q = q' := by
  have cmp : ∀ x y c d : ℕ, M*p = r*x+L*p+c → M*p = r*y+L*p+d → c < r → x < y → False := by
    intro x y c d e f h lt
    have le := Nat.mul_le_mul_left r (show x+1 ≤ y from lt)
    rw [mul_add,mul_one] at le
    omega
  exact le_antisymm (le_of_not_gt (cmp _ _ _ _ a'.eq a.eq a'.br))
    (le_of_not_gt (cmp _ _ _ _ a.eq a'.eq a.br))

lemma Entry.single {M p q r L b : ℕ} (a : Entry M p q r L b) (h : L*p < q) :
    L+1 ≤ 2*M/r := by
  have t := (Nat.mul_lt_mul_of_pos_left h a.pos).trans_le
    (show r*q ≤ M*p by have := a.eq; omega)
  rw [← mul_assoc,mul_comm r L] at t
  have le : L*r < M := lt_of_mul_lt_mul_right t (Nat.zero_le p)
  rw [Nat.le_div_iff_mul_le a.pos,add_mul,one_mul]
  have := a.small
  omega

/-- Recover the common step from the first two rows. -/
lemma Run.step (a : Run M p q r E) (one : q ≤ E)
    (first : E = L*p+M+b) (bp : 0 < b) (br : b < r) :
    ∃ l : ℕ, 0 < l ∧ q < l*p+r ∧ l*p < q+r ∧
      ∀ i : ℕ, i*q ≤ E → ∀ u c : ℕ, E = i*q+u*p+M+c → 0 < c → c < r →
        L = i*l+u ∧ i*q+c = i*l*p+b := by
  obtain ⟨u,c,ec,cp,cr⟩ := a.rows 1 (by simpa)
  rw [one_mul] at ec
  have lt := a.lt
  have gap := a.gap
  have rm := a.small
  have ul : u < L := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le ul.le
  have lp : 0 < l := by omega
  have ep : L*p = u*p+l*p := by rw [el,add_mul]
  have ql : q < l*p+r := by omega
  have lq : l*p < q+r := by omega
  refine ⟨l,lp,ql,lq,?_⟩
  intro i
  induction i with
  | zero =>
    intro _ v d ed dp dr
    simp only [zero_mul,zero_add] at ed ⊢
    have id : L = v := by
      rcases lt_trichotomy L v with h|h|h
      · have := Nat.mul_le_mul_right p (show L+1 ≤ v from h)
        rw [add_mul,one_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right p (show v+1 ≤ L from h)
        rw [add_mul,one_mul] at this
        omega
    subst v
    exact ⟨rfl,by omega⟩
  | succ i ih =>
    intro hi v d ed dp dr
    rw [Nat.succ_mul] at hi ed
    obtain ⟨w,e,ew,we,er⟩ := a.rows i (by omega)
    obtain ⟨iw,ie⟩ := ih (by omega) w e ew we er
    have id : w = l+v := by
      rcases lt_trichotomy w (l+v) with h|h|h
      · have := Nat.mul_le_mul_right p (show w+1 ≤ l+v from h)
        rw [add_mul,one_mul,add_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right p (show l+v+1 ≤ w from h)
        rw [add_mul,one_mul,add_mul] at this
        omega
    have t : w*p = l*p+v*p := by rw [id,add_mul]
    rw [Nat.succ_mul,Nat.succ_mul,add_mul]
    constructor <;> omega

/-- Multiplicity-free coordinates for a run with at least two rows.
For fixed l and J, the variable U stays close to M. -/
structure Long (M p q r L b l J U : ℕ) : Prop extends Entry M p q r L b where
  lp : 0 < l
  jp : 0 < J
  jr : J < r
  bound : l*r ≤ 2*M
  left : J*l ≤ L
  right : L < (J+1)*l
  coord : U = l*r+L
  ne : U ≠ M
  near : q < l*p+r
  last : ∃ c : ℕ, 0 < c ∧ c < r ∧ J*q+c = J*l*p+b
  size : J*l^2*(M-U+(U-M)) ≤ 8*M

lemma Entry.width {l J c : ℕ} (a : Entry M p q r L b)
    (lr : l*r ≤ 2*M) (rel : J*q+c = J*l*p+b) (cr : c < r) :
    J < r ∧ l*r+L ≠ M ∧ J*l^2*(M-(l*r+L)+(l*r+L-M)) ≤ 8*M := by
  have br := a.br
  have bp := a.bp
  have rp := a.pos
  have rm := a.small
  have eq := a.eq
  have gap := a.gap
  have diff : q ≠ l*p := by
    intro e
    have d : p ∣ q := by rw [e]; exact Nat.dvd_mul_left _ _
    exact a.lt.ne ((Nat.prime_dvd_prime_iff_eq a.prime a.prime').mp d)
  have jr : J < r := by
    rcases lt_or_gt_of_ne diff with h|h
    · have t := Nat.mul_le_mul_left J (show q+1 ≤ l*p from h)
      rw [mul_add,mul_one,← mul_assoc] at t
      omega
    · have t := Nat.mul_le_mul_left J (show l*p+1 ≤ q from h)
      rw [mul_add,mul_one,← mul_assoc] at t
      omega
  have ne : l*r+L ≠ M := by
    intro h
    have e : r*(l*p) = r*q+b := by
      rw [← h,add_mul,mul_comm l r,mul_assoc r] at eq
      omega
    rcases lt_or_gt_of_ne diff with t|t
    · have := Nat.mul_le_mul_left r (show q+1 ≤ l*p from t)
      rw [mul_add,mul_one] at this
      omega
    · have := Nat.mul_le_mul_left r t.le
      omega
  refine ⟨jr,ne,?_⟩
  let U := l*r+L
  have id : J*M*p + r*c = J*U*p + (r+J)*b := by
    unfold U
    have h := congrArg (fun t => J*t) eq
    have h' := congrArg (fun t => r*t) rel
    nlinarith only [h,h']
  have e1 : r*c ≤ 2*r^2 := by
    have := Nat.mul_le_mul_left r cr.le
    rw [sq]
    omega
  have e2 : (r+J)*b ≤ 2*r^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul (by omega) br.le
  have e : J*(M-U+(U-M))*p ≤ 2*r^2 := by
    rcases le_total U M with h|h
    · have t : J*M*p = J*U*p + J*(M-U)*p := by
        rw [← add_mul,← mul_add,Nat.add_sub_of_le h]
      rw [Nat.sub_eq_zero_of_le h,add_zero]
      omega
    · have t : J*U*p = J*M*p + J*(U-M)*p := by
        rw [← add_mul,← mul_add,Nat.add_sub_of_le h]
      rw [Nat.sub_eq_zero_of_le h,zero_add]
      omega
  apply le_of_mul_le_mul_right _ (show 0 < M by omega)
  calc
    _ ≤ J*l^2*(M-U+(U-M))*p := Nat.mul_le_mul_left _ (by omega)
    _ = J*(M-U+(U-M))*p*l^2 := by ring
    _ ≤ 2*r^2*l^2 := Nat.mul_le_mul_right _ e
    _ = 2*(l*r)^2 := by ring
    _ ≤ 2*(2*M)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lr 2)
    _ = _ := by ring

/-- The two alternatives used for counting. -/
theorem Run.classify (a : Run M p q r E) :
    ∃ L b, (Entry M p q r L b ∧ L*p < q) ∨ ∃ l J U, Long M p q r L b l J U := by
  obtain ⟨L,b,eq,bp,br⟩ := a.rows 0 (by simp)
  simp only [zero_mul,zero_add] at eq
  have ex := a.excess
  have le : M*p = r*q+L*p+b := by omega
  have en : Entry M p q r L b :=
    ⟨a.prime,a.prime',a.lt,a.gap,a.pos,a.small,le,bp,br⟩
  refine ⟨L,b,?_⟩
  by_cases h : q ≤ E
  · right
    obtain ⟨l,lp,ql,lq,step⟩ := a.step h eq bp br
    let J := E/q
    have low : J*q ≤ E := Nat.div_mul_le_self E q
    have high : E < (J+1)*q := (Nat.div_lt_iff_lt_mul a.prime'.pos).mp (Nat.lt_succ_self J)
    have jp : 0 < J := (Nat.le_div_iff_mul_le a.prime'.pos).2 (by simpa)
    obtain ⟨u,c,ec,cp,cr⟩ := a.rows J low
    obtain ⟨lu,rel⟩ := step J low u c ec cp cr
    have rm := a.small
    have gap := a.gap
    have ul : u < l := by
      by_contra! h'
      have := Nat.mul_le_mul_right p h'
      rw [add_mul,one_mul] at high
      omega
    have lr : l*r ≤ 2*M := by
      have h' := Nat.mul_le_mul_left r lq.le
      have rr := Nat.mul_le_mul rm.le (show r ≤ p by omega)
      rw [mul_add,← mul_assoc,mul_comm r l] at h'
      apply le_of_mul_le_mul_right _ a.prime.pos
      rw [mul_assoc 2 M p]
      omega
    obtain ⟨jr,ne,bd⟩ := en.width lr rel cr
    exact ⟨l,J,l*r+L,en,lp,jp,jr,lr,by omega,by rw [add_mul,one_mul]; omega,rfl,ne,ql,⟨c,cp,cr,rel⟩,bd⟩
  · exact Or.inl ⟨en,by omega⟩

/-- At fixed l, J, U the gap and first quotient are recovered by division. -/
lemma Long.unique {p' q' r' L' b' l J U : ℕ} (a : Long M p q r L b l J U)
    (a' : Long M p' q' r' L' b' l J U) : (p,q) = (p',q') := by
  have id : r = r' := by
    have le := a.left
    have hi := a.right
    have le' := a'.left
    have hi' := a'.right
    rw [add_mul,one_mul] at hi hi'
    have h := a.coord
    have h' := a'.coord
    rcases lt_trichotomy r r' with t|t|t
    · have := Nat.mul_le_mul_left l (show r+1 ≤ r' from t)
      rw [mul_add,mul_one] at this
      omega
    · exact t
    · have := Nat.mul_le_mul_left l (show r'+1 ≤ r from t)
      rw [mul_add,mul_one] at this
      omega
  subst r'
  have pe : p = p' := a.gap.trans a'.gap.symm
  have e : L = L' := Nat.add_left_cancel (a.coord.symm.trans a'.coord)
  subst p' L'
  exact Prod.ext rfl (a.toEntry.unique a'.toEntry)

end Erdos470.Upper

#print axioms Erdos470.Upper.Run.classify
#print axioms Erdos470.Upper.Long.unique
