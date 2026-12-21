/-
Erdős 470(ii). A stopped sieve for the weighted prime sum.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

Sift.prime_upper combines Type I and Type II estimates by an exact
least-prime-factor decomposition. The only remaining counting error is
the set thin, where the least prime factor is between two cutoffs.
The third Gowers energy bound is still a hypothesis.
-/
import Erdos470Linear

/-! ## Smallest-prime cancellation -/

namespace Local470.Sift
open Finset

def primes (y : ℕ) := (Icc 1 y).filter Nat.Prime
def value (s : Finset ℕ) := ∏ p ∈ s, p
def available (y m : ℕ) := (primes y).filter (fun p => p ∣ m)
noncomputable def sign (s : Finset ℕ) := (-1:ℝ)^s.card
noncomputable def rough (y m : ℕ) : ℝ := if y < m.minFac then 1 else 0

lemma members {s : Finset ℕ} {y : ℕ} (h : s ⊆ primes y) :
    ∀ p ∈ s, Nat.Prime p := fun _ hp => (mem_filter.mp (h hp)).2

lemma positive {s : Finset ℕ} {y : ℕ} (h : s ⊆ primes y) : 0<value s :=
  prod_pos (fun p hp => (members h p hp).pos)

lemma available_iff {s : Finset ℕ} {y m : ℕ} (h : s ⊆ primes y) :
    s ⊆ available y m ↔ value s ∣ m := by
  constructor
  · intro l
    exact prod_primes_dvd _ (fun p hp => (members h p hp).prime)
      (fun p hp => (mem_filter.mp (l hp)).2)
  intro dv p hp
  exact mem_filter.mpr ⟨h hp,dvd_trans (dvd_prod_of_mem (fun i => i) hp) dv⟩

lemma prime_min {y m : ℕ} (hm : 1<m) (small : m.minFac≤y) :
    m.minFac ∈ available y m := by
  have p := Nat.minFac_prime hm.ne'
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨p.pos,small⟩,p⟩,Nat.minFac_dvd _⟩

lemma without_min {y m : ℕ} (big : y<m.minFac) : available y m = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨a,dv⟩ := mem_filter.mp hp
  obtain ⟨b,pr⟩ := mem_filter.mp a
  exact big.not_ge ((Nat.minFac_le_of_dvd pr.two_le dv).trans (mem_Icc.mp b).2)

def pass (Y m d : ℕ) : Prop :=
  d<Y ∨ (d<Y*d.minFac ∧ d.minFac=m.minFac)

instance (Y m d : ℕ) : Decidable (pass Y m d) := by unfold pass; infer_instance

lemma value_factors {s : Finset ℕ} {y : ℕ} (h : s ⊆ primes y) :
    (value s).primeFactors=s := Nat.primeFactors_prod (members h)

lemma min_value {s : Finset ℕ} {y m : ℕ} (hm : 1<m) (hs : s ⊆ available y m) :
    (value s).minFac = m.minFac ↔ m.minFac ∈ s := by
  have sp : s ⊆ primes y := hs.trans (filter_subset _ _)
  have mp := Nat.minFac_prime hm.ne'
  have dv := (available_iff sp).mp hs
  have pos := positive sp
  constructor
  · intro e
    rw [← value_factors sp]
    exact Nat.mem_primeFactors.mpr ⟨mp,e ▸ Nat.minFac_dvd (value s),pos.ne'⟩
  intro hi
  have t : m.minFac ∣ value s := dvd_prod_of_mem (fun i => i) hi
  have big := Nat.le_of_dvd pos t
  have v := Nat.minFac_prime (show value s≠1 by have := mp.two_le; omega)
  exact le_antisymm (Nat.minFac_le_of_dvd mp.two_le t)
    (Nat.minFac_le_of_dvd v.two_le (dvd_trans (Nat.minFac_dvd _) dv))

/-- Toggling the smallest eligible prime pairs every term which survives the
cutoff with exactly one term of opposite sign. -/
lemma cancellation {y m Y : ℕ} (hm : 1<m) (small : m.minFac≤y) :
    ∑ s ∈ (available y m).powerset, (if pass Y m (value s) then sign s else 0) = 0 := by
  let p := m.minFac
  let T := (available y m).erase p
  have pT : p∉T := notMem_erase _ _
  have ins : insert p T = available y m := insert_erase (prime_min hm small)
  rw [← ins,sum_powerset_insert pT,← sum_add_distrib]
  apply sum_eq_zero
  intro s hs
  have sub := mem_powerset.mp hs
  have ne : p∉s := fun hp => pT (sub hp)
  have s1 : s ⊆ available y m := sub.trans (erase_subset _ _)
  have s2 : insert p s ⊆ available y m := insert_subset (prime_min hm small) s1
  have hi := (min_value hm s2).mpr (mem_insert_self _ _)
  have lo : (value s).minFac ≠ m.minFac := mt (min_value hm s1).mp ne
  have u : sign (insert p s) = -sign s := by simp [sign,ne,pow_succ]
  have ok : pass Y m (value (insert p s)) ↔ value s<Y := by
    have e : value (insert p s) = value s*m.minFac := by
      unfold value
      rw [prod_insert ne,mul_comm]
    unfold pass
    rw [hi,e,Nat.mul_lt_mul_right (Nat.minFac_pos m)]
    have t := Nat.le_mul_of_pos_right (value s) (Nat.minFac_pos m)
    omega
  have eq : pass Y m (value s) ↔ value s<Y := by simp [pass,lo]
  simp only [eq,ok,u]
  split_ifs <;> simp

end Local470.Sift
#print axioms Local470.Sift.cancellation

/-! ## The exact stopping rule -/

namespace Local470.Sift
open Finset

noncomputable def coeff (y Y d : ℕ) :=
  if d.primeFactors ⊆ primes y ∧ value d.primeFactors=d ∧ d<Y*d.minFac
  then sign d.primeFactors else 0

noncomputable def piece (y Y m d : ℕ) : ℝ :=
  if d ∣ m ∧ (d<Y ∨ d.minFac ≤ (m/d).minFac) then coeff y Y d else 0

lemma coeff_bound (y Y d : ℕ) : |coeff y Y d|≤1 := by
  unfold coeff sign
  split_ifs <;> simp [abs_pow]

lemma min_split {m d : ℕ} (dv : d∣m) (l : 1<d) (u : d<m) :
    d.minFac=m.minFac ↔ d.minFac ≤ (m/d).minFac := by
  have pm := Nat.minFac_prime (show m≠1 by omega)
  have pd := Nat.minFac_prime l.ne'
  have e := Nat.mul_div_cancel' dv
  have pq := Nat.minFac_prime (show m/d≠1 by
    intro eq
    rw [eq,mul_one] at e
    omega)
  constructor
  · intro h
    rw [h]
    exact Nat.minFac_le_of_dvd pq.two_le (dvd_trans (Nat.minFac_dvd _)
      (Dvd.intro_left d e))
  intro h
  apply le_antisymm _ (Nat.minFac_le_of_dvd pd.two_le (dvd_trans (Nat.minFac_dvd _) dv))
  have g : m.minFac ∣ d*(m/d) := by rw [e]; exact Nat.minFac_dvd _
  rcases pm.dvd_mul.mp g with a|a
  · exact Nat.minFac_le_of_dvd pm.two_le a
  exact h.trans (Nat.minFac_le_of_dvd pm.two_le a)

lemma bounded {y Y m : ℕ} {s : Finset ℕ} (yp : 1≤y) (sub : s⊆primes y)
    (ok : pass Y m (value s)) : value s<Y*y := by
  rcases ok with l|⟨l,_⟩
  · exact l.trans_le (Nat.le_mul_of_pos_right _ yp)
  have u : (value s).minFac ≤ y := by
    by_cases one : value s=1
    · simpa [one] using yp
    have mem : (value s).minFac ∈ (value s).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime one,Nat.minFac_dvd _,(positive sub).ne'⟩
    rw [value_factors sub] at mem
    exact (mem_Icc.mp (mem_filter.mp (sub mem)).1).2
  exact l.trans_le (Nat.mul_le_mul_left _ u)

/-- Express each alternating coefficient using a comparison between the
least prime factors of the two complementary divisors. -/
lemma evaluate {y Y m : ℕ} (yp : 1≤y) (cut : 1<Y) (big : Y*y<m)
    {s : Finset ℕ} (hs : s⊆available y m) :
    (if pass Y m (value s) then sign s else 0) =
      if value s < Y*y then piece y Y m (value s) else 0 := by
  have sub : s⊆primes y := hs.trans (filter_subset _ _)
  have dv := (available_iff sub).mp hs
  by_cases small : value s<Y*y
  · rw [if_pos small,piece,coeff,value_factors sub]
    by_cases h : value s<Y
    · have h' := h.trans_le (Nat.le_mul_of_pos_right Y (Nat.minFac_pos (value s)))
      simp [pass,dv,sub,h,h']
    have lo : 1<value s := by omega
    simp [pass,dv,sub,h,min_split dv lo (small.trans big)]
    split_ifs <;> simp_all
  rw [if_neg small,if_neg (mt (bounded yp sub) small)]

lemma identity {y m Y : ℕ} (cut : 1<Y) (hm : 1<m) :
    rough y m =
      ∑ s ∈ (available y m).powerset, (if pass Y m (value s) then sign s else 0) := by
  unfold rough
  split_ifs with b
  · simp [without_min b,value,sign,pass,cut]
  exact (cancellation hm (le_of_not_gt b)).symm

theorem stopped {y Y m : ℕ} (yp : 1≤y) (cut : 1<Y) (big : Y*y<m) :
    rough y m = ∑ d ∈ Ico 1 (Y*y), piece y Y m d := by
  have hm := (cut.trans_le (Nat.le_mul_of_pos_right _ yp)).trans big
  rw [identity cut hm]
  let T := (available y m).powerset
  have sub (s : Finset ℕ) (h : s∈T) : s⊆primes y :=
    (mem_powerset.mp h).trans (filter_subset _ _)
  have e : ∑ s ∈ T, (if pass Y m (value s) then sign s else 0) =
      ∑ s ∈ T.filter (fun s => value s<Y*y), piece y Y m (value s) := by
    rw [sum_filter]
    exact sum_congr rfl (fun s hs => evaluate yp cut big (mem_powerset.mp hs))
  let V := T.filter (fun s => value s<Y*y)
  have inj : Set.InjOn value (V:Set (Finset ℕ)) := by
    intro s hs t ht he
    rw [← value_factors (sub s (mem_filter.mp hs).1),he,value_factors (sub t (mem_filter.mp ht).1)]
  have l : V.image value ⊆ Ico 1 (Y*y) := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    obtain ⟨h,a⟩ := mem_filter.mp hs
    exact mem_Ico.mpr ⟨positive (sub s h),a⟩
  rw [e,← sum_image inj]
  apply sum_subset l
  intro d hd miss
  unfold piece coeff
  split_ifs with h g
  · have hs : d.primeFactors ∈ T :=
      mem_powerset.mpr ((available_iff g.1).mpr (by rw [g.2.1]; exact h.1))
    have lt : value d.primeFactors < Y*y := by rw [g.2.1]; exact (mem_Ico.mp hd).2
    exact False.elim (miss (mem_image.mpr ⟨_,mem_filter.mpr ⟨hs,lt⟩,g.2.1⟩))
  all_goals rfl

end Local470.Sift
#print axioms Local470.Sift.stopped

/-! ## Comparison of two independent labels -/

namespace Local470.Cut
open Finset

noncomputable def flip (s : Finset ℕ) (u : ℕ) : ℝ := if u∈s then -1 else 1

lemma abs_flip (s : Finset ℕ) (u : ℕ) : |flip s u| = 1 := by
  unfold flip
  split_ifs <;> simp

lemma orth (T : Finset ℕ) {u : ℕ} (hu : u∈T) (v : ℕ) :
    ∑ s ∈ T.powerset, flip s u * flip s v =
      if u=v then (T.powerset.card:ℝ) else 0 := by
  by_cases e : u=v
  · have g (s : Finset ℕ) : flip s u * flip s v = 1 := by
      rw [e]
      unfold flip
      split_ifs <;> norm_num
    simp only [g,if_pos e,sum_const,nsmul_eq_mul,mul_one]
  rw [if_neg e,← insert_erase hu,sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro s hs
  have ne : u∉s := fun h => notMem_erase u T (mem_powerset.mp hs h)
  simp [flip,ne,Ne.symm e]
  split_ifs <;> norm_num

noncomputable def form (I J : Finset ℕ) (F : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ J, a i*b j*F i j

def Bound (I J : Finset ℕ) (F : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ i, |a i|≤1) → (∀ j, |b j|≤1) → |form I J F a b|≤C

variable {I J : Finset ℕ} {F : ℕ → ℕ → ℝ} {a b : ℕ → ℝ} {C : ℝ}

/-- The restriction to matching labels is a finite average over signs.
Its cost in the bilinear norm is one, even for arbitrarily many labels. -/
theorem equal (h : Bound I J F C) (ha : ∀ i, |a i|≤1) (hb : ∀ j, |b j|≤1)
    (u v : ℕ → ℕ) :
    |∑ i ∈ I, ∑ j ∈ J, if u i=v j then a i*b j*F i j else 0| ≤ C := by
  let T := I.image u
  let G (s : Finset ℕ) :=
    form I J F (fun i => a i*flip s (u i)) (fun j => b j*flip s (v j))
  have ok (s : Finset ℕ) : |G s|≤C := by
    exact h _ _ (fun i => by rw [abs_mul,abs_flip,mul_one]; exact ha _)
      (fun j => by rw [abs_mul,abs_flip,mul_one]; exact hb _)
  have e : ∑ s ∈ T.powerset, G s = (T.powerset.card:ℝ)*
      ∑ i ∈ I, ∑ j ∈ J, if u i=v j then a i*b j*F i j else 0 := by
    unfold G form
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    have ht : u i∈T := mem_image_of_mem u hi
    calc
      _ = (∑ s ∈ T.powerset, flip s (u i)*flip s (v j))*(a i*b j*F i j) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [orth T ht]; split_ifs <;> simp
  have p : 0<(T.powerset.card:ℝ) := by rw [card_powerset]; positivity
  have z := Rotation.abs_sum_bound T.powerset G (fun s _ => ok s)
  rw [e,abs_mul,abs_of_pos p] at z
  exact le_of_mul_le_mul_left z p

noncomputable def tri (k : ℕ) (u v : ℕ → ℕ) (I J : Finset ℕ)
    (F : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ J, if u i≤v j ∧ u i/2^k=v j/2^k then a i*b j*F i j else 0

lemma cut_step (x y k : ℕ) (z : ℝ) :
    (if x≤y ∧ x/2^(k+1)=y/2^(k+1) then z else 0) =
      (if x≤y ∧ x/2^k=y/2^k then z else 0) +
      (if x/2^k+1=y/2^k then (if (x/2^k)%2=0 then z else 0) else 0) := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  have mono : y<x → y/2^k ≤ x/2^k := fun h => Nat.div_le_div_right h.le
  have mono' : x≤y → x/2^k ≤ y/2^k := fun h => Nat.div_le_div_right h
  split_ifs <;> first | omega | simp

theorem tri_bound (h : Bound I J F C) (ha : ∀ i, |a i|≤1) (hb : ∀ j, |b j|≤1)
    (u v : ℕ → ℕ) (k : ℕ) : |tri k u v I J F a b| ≤ ((k:ℝ)+1)*C := by
  induction k with
  | zero =>
    have equiv (i j : ℕ) : (u i≤v j ∧ u i=v j) ↔ u i=v j := by omega
    simpa only [tri,pow_zero,Nat.div_one,equiv,Nat.cast_zero,zero_add,one_mul] using
      equal h ha hb u v
  | succ k ih =>
    let a' (i : ℕ) := if (u i/2^k)%2=0 then a i else 0
    have sup (i : ℕ) : |a' i|≤1 := by unfold a'; split_ifs <;> simp [ha]
    have plus := equal h sup hb (fun i => u i/2^k+1) (fun j => v j/2^k)
    simp only [a',ite_mul,zero_mul] at plus
    unfold tri at ih ⊢
    simp_rw [cut_step _ _ k,sum_add_distrib]
    apply (abs_add_le _ _).trans
    exact (add_le_add ih plus).trans_eq (by push_cast; ring)

theorem comparison (h : Bound I J F C) (ha : ∀ i, |a i|≤1) (hb : ∀ j, |b j|≤1)
    {u v : ℕ → ℕ} {k : ℕ} (hu : ∀ i ∈ I, u i<2^k) (hv : ∀ j ∈ J, v j<2^k) :
    |∑ i ∈ I, ∑ j ∈ J, if u i≤v j then a i*b j*F i j else 0| ≤ ((k:ℝ)+1)*C := by
  apply le_trans _ (tri_bound h ha hb u v k)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp [Nat.div_eq_of_lt (hu i hi),Nat.div_eq_of_lt (hv j hj)]

end Local470.Cut
#print axioms Local470.Cut.comparison

/-! ## Bilinear bounds on individual dyadic intervals -/

namespace Local470.Cut
open Finset Smooth Block Bilinear

noncomputable def kernel (n i j : ℕ) := weight n ((i:ℝ)*j)

/-- A bound for each dyadic row interval. Only intervals containing
an index at least Y and at most √(2X) need to be tested. -/
def Blocks (n Y : ℕ) (C : ℝ) : Prop :=
  ∀ r : ℕ, Y≤2*(2^r) → (2^r)^2≤2*X n →
    ∀ a : ℕ → ℝ, ∀ b : ℤ → ℝ, (∀ m, |a m|≤1) → (∀ i, |b i|≤1) →
    |∑ m ∈ Ico (2^r) (2^r+2^r), Bilinear.form (weight n) a b m| ≤ C

theorem blocks_of_energy :
    ∀ᶠ n in Filter.atTop, ∀ (P Q : ℝ) (Y : ℕ),
      0<Q → 72000*Q^4*overhead n ≤ P → 72000*Q^4 ≤ (11/10:ℝ)^n →
      20≤P → 2*P*(side n:ℝ)≤Y → P^2*(2*X n)≤(D n:ℝ)^2 →
      ThirdEnergy n P → Blocks n Y ((D n:ℝ)/Q) := by
  filter_upwards [saving] with n save
  intro P Q Y q budget tail p y high input r ry rx a b ha hb
  have hp : (0:ℝ)<side n := by unfold side Fold470.H; positivity
  have mp : (0:ℝ)<↑(2^r:ℕ) := by positivity
  have pa : P≤(↑(2^r:ℕ):ℝ)/side n := by
    rw [le_div_iff₀ hp]
    linarith only [y,(show (Y:ℝ)≤2*↑(2^r:ℕ) by exact_mod_cast ry)]
  have scale : (↑(2^r:ℕ):ℝ)^2 ≤ 2*X n := by exact_mod_cast rx
  have pb : P≤(D n:ℝ)/↑(2^r:ℕ) := by
    rw [le_div_iff₀ mp]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left scale (sq_nonneg _)).trans high
  exact save _ _ _ (2^r) (2^r) a b q budget tail p pa pb
    (by linarith only [scale,Nat.cast_nonneg (α:=ℝ) (X n)]) le_rfl
    (by linarith) (by linarith) ha hb input

lemma restrict_cols (J : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ j, |b j|≤1) :
    ∃ b' : ℤ → ℝ, (∀ j, |b' j|≤1) ∧ ∀ g : ℝ → ℝ, ∀ m : ℕ,
      (∑ᶠ j : ℤ, b' j * entry g m j) = ∑ j ∈ J, b j * g ((m:ℝ)*j) := by
  let T := J.image (fun i : ℕ => (i:ℤ))
  let b' (j : ℤ) := if j∈T then b j.toNat else 0
  refine ⟨b',fun j => ?_,?_⟩
  · unfold b'
    split_ifs <;> simp [hb]
  intro g m
  rw [finsum_eq_sum_of_support_subset _ (s:=T) (by
    intro j hj
    by_contra miss
    change j∉T at miss
    exact hj (by simp [b',miss]))]
  unfold T
  rw [sum_image (by intro i _ j _ e; exact Int.ofNat_injective e)]
  apply sum_congr rfl
  intro j hj
  have e : (j:ℤ) ∈ T := mem_image_of_mem _ hj
  simp only [b',if_pos e,Int.toNat_natCast,entry,Int.cast_natCast]

lemma rows_dyadic {n Y : ℕ} {C : ℝ} (blocks : Blocks n Y C) (cp : 0≤C)
    (I J : Finset ℕ) (good : ∀ m ∈ I, Y≤m ∧ m^2≤2*X n) (r : ℕ) :
    Bound (I ∩ Ico (2^r) (2^r+2^r)) J (kernel n) C := by
  intro a b ha hb
  rcases (I ∩ Ico (2^r) (2^r+2^r)).eq_empty_or_nonempty with z|⟨m,hm⟩
  · simpa [form,z]
  obtain ⟨inI,inR⟩ := mem_inter.mp hm
  obtain ⟨l,u⟩ := mem_Ico.mp inR
  obtain ⟨lo,hi⟩ := good m inI
  obtain ⟨b',hb',e⟩ := restrict_cols J b hb
  let a' (i : ℕ) := if i∈I then a i else 0
  have ha' (i : ℕ) : |a' i|≤1 := by unfold a'; split_ifs <;> simp [ha]
  have z := blocks r (by omega) ((Nat.pow_le_pow_left l 2).trans hi) a' b' ha' hb'
  unfold Bilinear.form at z
  simp_rw [e] at z
  apply le_trans _ z
  apply le_of_eq
  congr 1
  unfold form
  rw [inter_comm,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  unfold a' kernel
  split_ifs <;> simp [mul_sum,mul_assoc]

end Local470.Cut
#print axioms Local470.Cut.blocks_of_energy

/-! ## Summation over the smaller factor -/

namespace Local470.Cut
open Finset Smooth Block Bilinear

lemma rows {n Y : ℕ} {C : ℝ} (blocks : Blocks n Y C) (cp : 0≤C)
    (I J : Finset ℕ) (good : ∀ m ∈ I, Y≤m ∧ m^2≤2*X n) (r : ℕ) :
    Bound (I ∩ Ico 1 (2^r)) J (kernel n) (r*C) := by
  intro a b ha hb
  induction r with
  | zero => simp [form]
  | succ r ih =>
    have p : 0 < (2:ℕ)^r := by positivity
    have e : I ∩ Ico 1 (2^(r+1)) =
        (I ∩ Ico 1 (2^r)) ∪ (I ∩ Ico (2^r) (2^r+2^r)) := by
      rw [pow_succ]
      ext i
      by_cases hi : i∈I <;> simp [hi,mem_Ico]; omega
    have dis : Disjoint (I ∩ Ico 1 (2^r)) (I ∩ Ico (2^r) (2^r+2^r)) := by
      apply disjoint_left.mpr
      intro i l u
      exact (mem_Ico.mp (mem_inter.mp l).2).2.not_ge (mem_Ico.mp (mem_inter.mp u).2).1
    rw [e,form,sum_union dis]
    exact (abs_add_le _ _).trans ((add_le_add ih
      (rows_dyadic blocks cp I J good r a b ha hb)).trans_eq (by push_cast; ring))

lemma kernel_symm (n i j : ℕ) : kernel n i j=kernel n j i := by
  rw [kernel,kernel,mul_comm]

lemma transpose (n : ℕ) (I J : Finset ℕ) (a b : ℕ → ℝ) :
    form I J (kernel n) a b = form J I (kernel n) b a := by
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [kernel_symm n i j,mul_comm (a i)]

lemma kernel_range {n i j : ℕ} (a : 5≤n) (nz : kernel n i j≠0) :
    X n-2*D n ≤ i*j ∧ i*j ≤ X n+2*D n := by
  have b := abs_le.mp ((weight_window a).1 _ nz)
  have l : (X n:ℝ) ≤ (i:ℝ)*j+2*D n := by linarith only [b.1]
  have r : (i:ℝ)*j ≤ X n+2*D n := by linarith only [b.2]
  exact ⟨Nat.sub_le_iff_le_add.mpr (by exact_mod_cast l),by exact_mod_cast r⟩

lemma high {n : ℕ} (age : 5≤n) : 2*D n < X n := by
  obtain ⟨p,_,eq,_⟩ := dyadic age
  have dp : 0<(D n:ℝ) := by exact_mod_cast (Mean.scale_basic age).1
  have e := mul_lt_mul_of_pos_right p dp
  exact_mod_cast (show 2*(D n:ℝ) < X n by linarith only [eq,e])

lemma small_side {n i j : ℕ} (age : 5≤n) (nz : kernel n i j≠0) (large : ¬ i^2≤2*X n) :
    j^2≤2*X n := by
  have u := (kernel_range age nz).2
  have p := high age
  rcases le_total j i with ji|ij
  · rw [sq]
    exact (Nat.mul_le_mul_right _ ji).trans (by omega)
  rw [sq] at large
  have := Nat.mul_le_mul_left i ij
  omega

/-- Split once at the square root, then cover the smaller variable by
dyadic blocks. Both variables may be restricted to arbitrary finite sets. -/
theorem whole {n Y r : ℕ} {C : ℝ} (age : 5≤n) (blocks : Blocks n Y C)
    (cp : 0≤C) (yp : 0<Y)
    {I J : Finset ℕ} (left : ∀ i∈I, Y ≤ i ∧ i<2^r) (right : ∀ j∈J, Y≤j ∧ j<2^r) :
    Bound I J (kernel n) (2*((r:ℝ)*C)) := by
  intro a b ha hb
  let small (i : ℕ) := i^2≤2*X n
  let A := I.filter small
  let B := I.filter (fun i => ¬small i)
  let H := J.filter small
  have hA := rows blocks cp A J (fun i hi =>
    ⟨(left i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩) r a b ha hb
  have hH := rows blocks cp H B (fun j hj =>
    ⟨(right j (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩) r b a hb ha
  have subA : A⊆Ico 1 (2^r) := by
    intro i hi
    have t := left i (mem_filter.mp hi).1
    exact mem_Ico.mpr ⟨yp.trans_le t.1,t.2⟩
  have subH : H⊆Ico 1 (2^r) := by
    intro j hj
    have t := right j (mem_filter.mp hj).1
    exact mem_Ico.mpr ⟨yp.trans_le t.1,t.2⟩
  rw [inter_eq_left.mpr subA] at hA
  rw [inter_eq_left.mpr subH] at hH
  have eq : form B J (kernel n) a b = form H B (kernel n) b a := by
    rw [transpose]
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj miss
    apply sum_eq_zero
    intro i hi
    have zero : kernel n i j=0 := by
      by_contra nz
      exact miss (mem_filter.mpr ⟨hj,small_side age nz (mem_filter.mp hi).2⟩)
    rw [kernel_symm,zero,mul_zero]
  have split : form I J (kernel n) a b = form A J (kernel n) a b + form B J (kernel n) a b :=
    (sum_filter_add_sum_filter_not I small _).symm
  rw [split,eq,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hA hH)

end Local470.Cut
#print axioms Local470.Cut.whole

/-! ## Separating the linear part from the stopping boundary -/

namespace Local470.Sift
open Finset Smooth Cut
open scoped Classical

noncomputable def stop (n : ℕ) := X n+D n+side n
noncomputable def bits (n : ℕ) := k n+3

lemma support {n m : ℕ} (a : 5≤n) (nz : weight n m ≠ 0) :
    X n-2*D n ≤ m ∧ m < stop n := by
  have g : kernel n 1 m ≠ 0 := by simpa [kernel] using nz
  have l := (kernel_range a g).1
  have b := Mean.inside n (m:ℤ) (by simpa using nz)
  rw [Mean.band,mem_Ico] at b
  rw [one_mul] at l
  unfold stop
  omega

lemma stop_bound {n : ℕ} (a : 5≤n) : stop n ≤ 2^bits n := by
  have d := high a
  have h := (Mean.scale_basic a).2.2
  rw [stop,bits,show k n+3=k n+2+1 by omega,pow_succ]
  unfold X at *
  omega

lemma kernel_nat (n i j : ℕ) : kernel n i j = weight n (↑(i*j:ℕ):ℝ) := by
  rw [Nat.cast_mul,kernel]

lemma factor {n d Y : ℕ} (a : 5≤n) (dp : 0<d) (lo : d*Y≤X n-2*D n) (g : ℕ → ℝ) :
    (∑ m ∈ range (stop n), if d ∣ m then g (m/d)*weight n m else 0) =
      ∑ j ∈ Ico Y (stop n), g j * kernel n d j := by
  have left {m : ℕ} (h : (if d ∣ m then g (m/d)*weight n m else 0) ≠ 0) :
      d ∣ m ∧ weight n m ≠ 0 := by
    split_ifs at h with hd
    · exact ⟨hd,right_ne_zero_of_mul h⟩
    exact False.elim (h rfl)
  apply sum_bij_ne_zero (fun m _ _ => m/d)
  · intro m hm hn
    have low := lo.trans (support a (left hn).2).1
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le dp).mpr (by rwa [mul_comm]),
      (Nat.div_le_self _ _).trans_lt (mem_range.mp hm)⟩
  · intro i _ hi j _ hj e
    simpa only [Nat.div_mul_cancel (left hi).1,Nat.div_mul_cancel (left hj).1] using
      congrArg (fun t => t*d) e
  · intro j _ nz
    rw [kernel_nat] at nz
    refine ⟨d*j,mem_range.mpr (support a (right_ne_zero_of_mul nz)).2,?_,Nat.mul_div_cancel_left _ dp⟩
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ dp]
    exact nz
  intro m _ hn
  rw [if_pos (left hn).1,kernel_nat,Nat.mul_div_cancel' (left hn).1]

noncomputable def bulk (n y Y : ℕ) :=
  ∑ d ∈ Ico 1 Y, coeff y Y d * Linear.multiple (X n) (D n) (side n) d
noncomputable def boundary (n y Y : ℕ) :=
  ∑ d ∈ Ico Y (Y*y), ∑ j ∈ Ico Y (stop n),
    if d.minFac ≤ j.minFac then coeff y Y d * kernel n d j else 0
noncomputable def sifted (n y : ℕ) :=
  ∑ m ∈ range (stop n), rough y m * weight n m

lemma split_sum {n y Y : ℕ} (a : 5≤n) (yp : 1≤y) (cut : 1<Y)
    (room : Y*y*Y ≤ X n-2*D n) : sifted n y = bulk n y Y + boundary n y Y := by
  let G (d m : ℕ) := piece y Y m d * weight n m
  have first : sifted n y = ∑ d ∈ Ico 1 (Y*y), ∑ m ∈ range (stop n), G d m := by
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    unfold G
    by_cases nz : weight n m=0
    · simp [nz]
    have gt : Y*y<m := lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity : 0<Y*y) cut)
      (room.trans (support a nz).1)
    rw [stopped yp cut gt,sum_mul]
  have sub : Ico 1 (Y*y) = Ico 1 Y ∪ Ico Y (Y*y) := by
    have le := Nat.le_mul_of_pos_right Y yp
    ext d
    simp only [mem_union,mem_Ico]
    omega
  rw [first,sub,sum_union (by
    apply disjoint_left.mpr
    intro i h z
    exact (mem_Ico.mp h).2.not_ge (mem_Ico.mp z).1)]
  congr 1
  · unfold bulk
    apply sum_congr rfl
    intro d hd
    rw [Linear.multiple,Linear.test,mul_sum]
    apply sum_congr rfl
    intro m _
    unfold G
    rw [piece,Linear.spike]
    have sm := (mem_Ico.mp hd).2
    change (if _ then _ else _) * weight n m = coeff y Y d * (weight n m * _)
    by_cases dv : d ∣ m <;> simp [sm,dv]
  unfold boundary
  apply sum_congr rfl
  intro d hd
  obtain ⟨ge,lt⟩ := mem_Ico.mp hd
  have lo := (Nat.mul_le_mul_right Y lt.le).trans room
  have dp : 0<d := by omega
  let b (j : ℕ) := if d.minFac ≤ j.minFac then coeff y Y d else 0
  apply Eq.trans _ ((factor a dp lo b).trans ?_)
  · apply sum_congr rfl
    intro m _
    unfold G piece b
    split_ifs <;> simp_all only [not_lt.mpr ge, false_or,zero_mul] <;> tauto
  apply sum_congr rfl
  intro j _
  simp [b,ite_mul]

end Local470.Sift
#print axioms Local470.Sift.split_sum

/-! ## Estimating the sifted sum -/

namespace Local470.Sift
open Finset Smooth Cut Bilinear

noncomputable def linearCost (n : ℕ) (Q : ℝ) :=
  (D n:ℝ)*Linear.L n*(14/Linear.gain n + 9/Q)
noncomputable def blockCost (n : ℕ) (C : ℝ) :=
  ((bits n:ℝ)+1)*(2*((bits n:ℝ)*C))

lemma controlled {n Y : ℕ} {C : ℝ} (age : 5≤n) (blocks : Blocks n Y C)
    (cp : 0≤C) (yp : 0<Y) {I J : Finset ℕ}
    (left : ∀ i∈I, Y ≤ i ∧ i<stop n) (right : ∀ j∈J, Y ≤ j ∧ j<stop n)
    (a b : ℕ → ℝ) (ha : ∀ i, |a i|≤1) (hb : ∀ j, |b j|≤1) :
    |∑ i ∈ I, ∑ j ∈ J,
      if i.minFac≤j.minFac then a i*b j*kernel n i j else 0| ≤ blockCost n C := by
  have large (S : Finset ℕ) (h : ∀ i∈S, Y ≤ i ∧ i<stop n) (i : ℕ) (hi : i∈S) :
      Y ≤ i ∧ i<2^bits n := ⟨(h i hi).1,(h i hi).2.trans_le (stop_bound age)⟩
  have key (S : Finset ℕ) (h : ∀ i∈S, Y ≤ i ∧ i<stop n) (i : ℕ) (hi : i∈S) :
      i.minFac<2^bits n := (Nat.minFac_le (yp.trans_le (h i hi).1)).trans_lt (large S h i hi).2
  exact comparison (whole age blocks cp yp (large I left) (large J right)) ha hb
    (key I left) (key J right)

lemma bulk_bound {n y Y : ℕ} {P Q : ℝ} (a : 5≤n) (p : 0<P) (q : 0<Q)
    (budget : Q^8 ≤ P^5) (input : ThirdEnergy n P) (yl : Y≤Linear.level n) :
    |bulk n y Y| ≤ linearCost n Q := by
  have s : Ico 1 Y ⊆ Icc 1 (Linear.level n) :=
    fun d hd => mem_Icc.mpr ⟨(mem_Ico.mp hd).1,(mem_Ico.mp hd).2.le.trans yl⟩
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (Linear.typeI a p q budget input)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => abs_nonneg _))
  apply sum_le_sum
  intro d _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (coeff_bound _ _ _)

lemma boundary_bound {n y Y : ℕ} {C : ℝ} (age : 5≤n) (blocks : Blocks n Y C) (cp : 0≤C)
    (cut : 1<Y) (room : Y*y*Y ≤ X n-2*D n) : |boundary n y Y| ≤ blockCost n C := by
  have left (i : ℕ) (hi : i∈Ico Y (Y*y)) : Y ≤ i ∧ i<stop n := by
    have le := Nat.le_mul_of_pos_right (Y*y) (by omega : 0<Y)
    have h := mem_Ico.mp hi
    unfold stop
    omega
  simpa only [one_mul,mul_one,boundary] using controlled age blocks cp
    (by omega : 0<Y) left (J:=Ico Y (stop n)) (fun _ h => mem_Ico.mp h)
    (coeff y Y) (fun _ => 1) (coeff_bound _ _) (by simp)

theorem sift_bound {n y Y : ℕ} {C P Q : ℝ} (age : 5≤n) (blocks : Blocks n Y C)
    (cp : 0≤C) (p : 0<P) (q : 0<Q) (budget : Q^8≤P^5) (input : ThirdEnergy n P)
    (yp : 1≤y) (cut : 1<Y) (room : Y*y*Y ≤ X n-2*D n) (yl : Y≤Linear.level n) :
    |sifted n y| ≤ linearCost n Q + blockCost n C := by
  rw [split_sum age yp cut room]
  exact (abs_add_le _ _).trans
    (add_le_add (bulk_bound age p q budget input yl) (boundary_bound age blocks cp cut room))

end Local470.Sift
#print axioms Local470.Sift.sift_bound

/-! ## Removing composites by their least prime factor -/

namespace Local470.Sift
open Finset Smooth Cut Bilinear Wide470

noncomputable def composites (n Y : ℕ) :=
  (range (stop n)).filter (fun t => ¬t.Prime ∧ Y ≤ t.minFac)

noncomputable def indicator (d : ℕ) : ℝ := if d.Prime then 1 else 0
noncomputable def largeSum (n Y : ℕ) := ∑ m ∈ composites n Y, weight n m

lemma large_eq {n Y : ℕ} (a : 5≤n) (cut : 1<Y) :
    largeSum n Y = ∑ z ∈ Ico Y (stop n) ×ˢ Ico Y (stop n),
      if z.1.minFac ≤ z.2.minFac then indicator z.1 * kernel n z.1 z.2 else 0 := by
  have data (m : ℕ) (hm : m∈composites n Y) (nz : weight n m ≠ 0) :
      0<m ∧ Y ≤ m.minFac ∧ m.minFac≤m/m.minFac ∧
        m.minFac≤(m/m.minFac).minFac ∧ m<stop n := by
    obtain ⟨h,npr,ge⟩ := mem_filter.mp hm
    have low := (support a nz).1
    have hi := high a
    have mp : 0<m := by omega
    have le := Nat.minFac_le_div mp npr
    have tp := Nat.minFac_prime (show m/m.minFac≠1 by omega)
    have dv : m/m.minFac ∣ m := Dvd.intro_left _ (Nat.mul_div_cancel' (Nat.minFac_dvd m))
    exact ⟨mp,ge,le,Nat.minFac_le_of_dvd tp.two_le
      (dvd_trans (Nat.minFac_dvd _) dv),mem_range.mp h⟩
  apply sum_bij_ne_zero (fun m _ _ => (m.minFac,m/m.minFac))
  · intro m hm nz
    obtain ⟨mp,ge,le,_,lt⟩ := data m hm nz
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨ge,(Nat.minFac_le mp).trans_lt lt⟩,
      mem_Ico.mpr ⟨ge.trans le,(Nat.div_le_self _ _).trans_lt lt⟩⟩
  · intro i _ _ j _ _ e
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd _)] using
      congrArg (fun z : ℕ × ℕ => z.1*z.2) e
  · rintro ⟨p,q⟩ hz nz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    obtain ⟨pl,pu⟩ := mem_Ico.mp hp
    obtain ⟨ql,qu⟩ := mem_Ico.mp hq
    have lp : 1<p := cut.trans_le pl
    have lq : 1<q := cut.trans_le ql
    simp only [indicator,kernel_nat] at nz
    split_ifs at nz with le pr <;> try exact False.elim (nz rfl)
    case neg => exact False.elim (nz (zero_mul _))
    have wm := right_ne_zero_of_mul nz
    have gt : p<p*q := lt_mul_of_one_lt_right (by omega) lq
    have dv : p ∣ p*q := dvd_mul_right _ _
    have eq : (p*q).minFac = p := by
      have g := (min_split dv lp gt).mpr (by rwa [Nat.mul_div_cancel_left _ pr.pos])
      exact g.symm.trans pr.minFac_eq
    refine ⟨p*q,mem_filter.mpr ⟨mem_range.mpr (support a wm).2,?_,by rwa [eq]⟩,wm,?_⟩
    · intro prime
      have h := prime.minFac_eq
      omega
    rw [eq,Nat.mul_div_cancel_left _ pr.pos]
  intro m hm nz
  obtain ⟨mp,ge,_,le,_⟩ := data m hm nz
  have ne : m≠1 := by intro h; rw [h,Nat.minFac_one] at ge; omega
  have pr := Nat.minFac_prime ne
  simp only [pr.minFac_eq,if_pos le,indicator,if_pos pr,kernel_nat,
    Nat.mul_div_cancel' (Nat.minFac_dvd _),one_mul]

lemma large_bound {n Y : ℕ} {C : ℝ} (age : 5≤n) (blocks : Blocks n Y C)
    (cp : 0≤C) (cut : 1<Y) : |largeSum n Y| ≤ blockCost n C := by
  rw [large_eq age cut,sum_product]
  have ok (i : ℕ) : |indicator i|≤1 := by unfold indicator; split_ifs <;> norm_num
  have sub : ∀ i∈Ico Y (stop n), Y ≤ i ∧ i<stop n := fun i h => mem_Ico.mp h
  simpa only [mul_one] using controlled age blocks cp (by omega : 0<Y)
    sub sub indicator (fun _ => 1) ok (by simp)

end Local470.Sift
#print axioms Local470.Sift.large_bound

/-! ## The one-sided cost of the missing range -/

namespace Local470.Sift
open Finset Wide470 Smooth Cut Bilinear

lemma lower_center (X D i : ℕ) : -1≤centered X D i := by
  unfold centered
  split_ifs with h p
  · have g := Real.log_nonneg (show 1≤(i:ℝ) by exact_mod_cast p.one_lt.le)
    linarith
  all_goals norm_num

lemma lower_weight (n i : ℕ) : -1 ≤ weight n i := by
  have hp : (0:ℝ)<side n := by unfold side Fold470.H; positivity
  have h (m : ℕ) : -(side n:ℝ) ≤ error (X n) (D n) (side n) m := by
    have e := sum_le_sum (s:=box m (side n))
      (fun j _ => lower_center (X n) (D n) j)
    simpa only [error,box,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,
      nsmul_eq_mul,mul_neg_one] using e
  have size := active_size (X n) (D n) (side n) (i:ℤ)
  have f := sum_le_sum (s:=active (X n) (D n) (side n) (i:ℤ)) (fun m _ => h m)
  rw [sum_const,nsmul_eq_mul] at f
  rw [weight,W,← Int.cast_natCast,at_int,le_div_iff₀ (by positivity)]
  apply le_trans _ f
  rw [neg_one_mul,sq,mul_neg,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) hp.le

noncomputable def thin (n y Y : ℕ) := (range (stop n)).filter (fun t =>
  X n-2*D n ≤ t ∧ y<t.minFac ∧ t.minFac<Y)

noncomputable def unweighted (n : ℕ) :=
  ∑ t ∈ range (stop n), indicator t * weight n t

/-- Only the least prime factor in the short interval (y,Y) needs counting.
For these integers a one-sided estimate uses W ≥ -1, with no logarithmic loss. -/
theorem remove_composites {n y Y : ℕ} (a : 5≤n) (yy : y<Y) (lower : Y ≤ X n-2*D n) :
    unweighted n ≤ sifted n y - largeSum n Y + ((thin n y Y).card:ℝ) := by
  unfold unweighted sifted largeSum thin composites
  rw [← sum_boole (R:=ℝ),sum_filter,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases z : weight n t=0
  · simp only [z,mul_zero,ite_self,sub_zero,zero_add]
    split_ifs <;> norm_num
  have lo := (support a z).1
  have ty := lower.trans lo
  by_cases pr : t.Prime
  · have hi := yy.trans_le ty
    simp [indicator,pr,rough,hi,not_lt.mpr ty]
  by_cases large : Y ≤ t.minFac
  · have hi := yy.trans_le large
    simp [indicator,pr,rough,hi,large,not_lt.mpr large]
  by_cases g : y<t.minFac
  · have h := lower_weight n t
    simp [indicator,pr,rough,g,large,lt_of_not_ge large,lo]
    linarith
  simp [indicator,pr,rough,g,large]

theorem unweighted_bound {n y Y : ℕ} {C P Q : ℝ} (age : 5≤n) (blocks : Blocks n Y C)
    (cp : 0≤C) (p : 0<P) (q : 0<Q) (budget : Q^8≤P^5) (input : ThirdEnergy n P)
    (yp : 1≤y) (yy : y<Y) (room : Y*y*Y ≤ X n-2*D n) (yl : Y≤Linear.level n) :
    unweighted n ≤ linearCost n Q + 2*blockCost n C + ((thin n y Y).card:ℝ) := by
  have cut := yp.trans_lt yy
  have yp' : 0<Y*y := by positivity
  have lower := (Nat.le_mul_of_pos_left Y yp').trans room
  have hi := (abs_le.mp (sift_bound age blocks cp p q budget input yp cut room yl)).2
  have lo := (abs_le.mp (large_bound age blocks cp cut)).1
  linarith only [hi,lo,remove_composites age yy lower]

end Local470.Sift
#print axioms Local470.Sift.unweighted_bound

/-! ## Endpoints and the logarithmic weight -/

namespace Local470.Sift
open Finset Smooth Cut Bilinear

noncomputable def interior (n : ℕ) :=
  ∑ t ∈ region (X n) (D n), indicator t * weight n t

lemma trim {n : ℕ} (a : 5≤n) :
    interior n ≤ unweighted n + 2*(side n:ℝ) := by
  let I := Ico (X n-D n-side n) (stop n)
  let J := region (X n) (D n)
  let f (t : ℕ) := indicator t * weight n t
  have g : unweighted n = ∑ t ∈ I, f t := by
    symm
    apply sum_subset (fun t ht => mem_range.mpr (mem_Ico.mp ht).2)
    intro t ht miss
    have zero : weight n t=0 := by
      by_contra nz
      have h := Mean.inside n (t:ℤ) (by simpa using nz)
      rw [(Linear.support_band a).2] at h
      obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact miss ((show i=t from Int.ofNat_injective e) ▸ hi)
    exact mul_eq_zero_of_right _ zero
  have sub : J⊆I := by
    intro t ht
    simp only [I,J,stop,region,mem_Ico] at ht ⊢
    omega
  have cnt : (I \ J).card = 2*side n := by
    rw [card_sdiff_of_subset sub]
    unfold I J region stop
    rw [Nat.card_Ico,Nat.card_Ico]
    have := (Linear.support_band a).1
    omega
  have small : ∑ _t ∈ I \ J, (-1:ℝ) ≤ ∑ t ∈ I \ J, f t := by
    apply sum_le_sum
    intro t _
    unfold f indicator
    split_ifs
    · simpa only [one_mul] using lower_weight n t
    norm_num
  rw [sum_const,cnt,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,sum_sdiff_eq_sub sub] at small
  rw [g]
  change ∑ t ∈ J, f t ≤ _
  linarith only [small]

lemma log_gap {x d t : ℝ} (p : 0<d) (big : 2*d<x) (lo : x≤t+d) (hi : t≤x+d) :
    |Real.log t - Real.log x| ≤ 2*d/x := by
  have tp : 0<t := by linarith
  have xp : 0<x := by linarith
  have one := Real.log_le_sub_one_of_pos (div_pos tp xp)
  have two := Real.log_le_sub_one_of_pos (div_pos xp tp)
  rw [Real.log_div tp.ne' xp.ne'] at one
  rw [Real.log_div xp.ne' tp.ne'] at two
  rw [abs_le]
  constructor
  · have g : x/t-1 ≤ 2*d/x := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right lo xp.le,
        mul_le_mul_of_nonneg_right (by linarith : x≤2*t) p.le]
    linarith
  apply one.trans
  field_simp
  linarith

noncomputable def edgeCost (n : ℕ) :=
  (2*(D n:ℝ))*(2*(D n:ℝ)/X n*amplitude n) + Real.log (X n)*(2*side n)

lemma restore {n : ℕ} (age : 5≤n) :
    primeSum n ≤ Real.log (X n)*unweighted n + edgeCost n := by
  have pos : 1≤(D n:ℝ) := by exact_mod_cast (Mean.scale_basic age).1
  have xp : 2*(D n:ℝ)<X n := by exact_mod_cast high age
  have dp : (0:ℝ)<D n := by linarith
  have diff : primeSum n - Real.log (X n)*interior n ≤
      (2*(D n:ℝ))*(2*(D n:ℝ)/X n*amplitude n) := by
    rw [primeSum,sum_filter,interior,mul_sum,← sum_sub_distrib]
    apply (le_abs_self _).trans
    apply (Rotation.abs_sum_bound _ _ (C:=2*(D n:ℝ)/X n*amplitude n) ?_).trans_eq
    · have c : (region (X n) (D n)).card = 2*D n := by
        have := (Mean.scale_basic age).2.1
        rw [region,Nat.card_Ico]
        omega
      rw [c,Nat.cast_mul,Nat.cast_ofNat]
    intro t ht
    have l := Nat.sub_le_iff_le_add.mp (mem_Ico.mp ht).1
    have r := (mem_Ico.mp ht).2.le
    have e := log_gap (t:=(t:ℝ)) dp xp (by exact_mod_cast l) (by exact_mod_cast r)
    unfold indicator
    split_ifs
    · rw [one_mul,← sub_mul,abs_mul]
      exact mul_le_mul e ((weight_window age).2.1 _) (abs_nonneg _) (by positivity)
    simp only [zero_mul,mul_zero,sub_zero,abs_zero]
    unfold amplitude
    positivity
  have nn := Real.log_nonneg (show 1≤(X n:ℝ) by linarith)
  unfold edgeCost
  linarith only [diff,mul_le_mul_of_nonneg_left (trim age) nn]

end Local470.Sift
#print axioms Local470.Sift.restore

/-! ## An upper bound in terms of the energy and the missing range -/

namespace Local470.Sift
open Finset Smooth Cut Bilinear Filter

noncomputable def sieveCost (n : ℕ) (Q : ℝ) :=
  linearCost n Q + 2*blockCost n ((D n:ℝ)/Q)

theorem prime_upper :
    ∀ᶠ n in atTop, ∀ (P Q : ℝ) (y Y : ℕ),
      0<Q → 72000*Q^4*overhead n ≤ P → 72000*Q^4 ≤ (11/10:ℝ)^n →
      20≤P → 2*P*(side n:ℝ)≤Y → P^2*(2*X n)≤(D n:ℝ)^2 →
      Q^8≤P^5 → 1≤y → y<Y → Y*y*Y ≤ X n-2*D n → Y≤Linear.level n →
      ThirdEnergy n P →
      primeSum n ≤ Real.log (X n)*(sieveCost n Q + ((thin n y Y).card:ℝ)) + edgeCost n := by
  filter_upwards [blocks_of_energy,eventually_ge_atTop 5] with n blocks age
  intro P Q y Y q budget tail p ybig scale pay yp yy room yl input
  have b := blocks P Q Y q budget tail p ybig scale input
  have u := unweighted_bound age b (by positivity) (by linarith : 0<P)
    q pay input yp yy room yl
  have xp : 1≤(X n:ℝ) := by
    exact_mod_cast (Mean.scale_basic age).1.trans (Mean.scale_basic age).2.1
  exact (restore age).trans (add_le_add (mul_le_mul_of_nonneg_left u
    (Real.log_nonneg xp)) le_rfl)

end Local470.Sift
#print axioms Local470.Sift.prime_upper
