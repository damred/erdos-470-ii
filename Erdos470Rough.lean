/-
Erdős 470(ii). An elementary upper sieve for the least-factor range.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

Rough.thin_bound counts integers whose least prime factor is between
y and y * 2^j. Apply the same upper sieve to the prime factor and the
cofactor, counting each integer by its least prime divisor.
-/
import Erdos470Sieve

/-! ## Divisibility indicators with mean zero -/

namespace Local470.Rough
open Finset Sift Linear

noncomputable def atom (p t : ℕ) := 1/(p:ℝ) - spike p t
noncomputable def wave (s : Finset ℕ) (t : ℕ) := ∏ p ∈ s, atom p t

def Good (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

lemma good_pos {s : Finset ℕ} (h : Good s) : 0<value s :=
  prod_pos (fun p hp => (h p hp).pos)

lemma cop {s : Finset ℕ} {p : ℕ} (h : Good s) (pr : p.Prime) (miss : p∉s) :
    p.Coprime (value s) := by
  apply pr.coprime_iff_not_dvd.mpr
  intro dv
  have g : p∈(value s).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,dv,(good_pos h).ne'⟩
  rw [value,Nat.primeFactors_prod h] at g
  exact miss g

lemma wave_le {s : Finset ℕ} (h : Good s) (t : ℕ) : |wave s t|≤1 := by
  unfold wave
  refine prod_induction (fun p => atom p t) (fun x : ℝ => |x| ≤ 1) ?_ (by simp) ?_
  · intro a b ha hb
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  intro p hp
  have a : (1:ℝ)≤p := by exact_mod_cast (h _ hp).pos
  have l := one_div_le_one_div_of_le zero_lt_one a
  have u : 0≤1/(p:ℝ) := by positivity
  unfold atom spike
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma wave_period {s : Finset ℕ} {D : ℕ} (dv : value s ∣ D) (t : ℕ) :
    wave s (t+D) = wave s t := by
  apply prod_congr rfl
  intro p hp
  have pd := dvd_trans (dvd_prod_of_mem (fun i => i) hp) dv
  simp only [atom,spike,Nat.dvd_add_left pd]

lemma single_hit {p D : ℕ} (hp : 0<p) (co : p.Coprime D) (t : ℕ) :
    ∑ i ∈ range p, spike p (t+i*D) = 1 := by
  let f (i : ℕ) := (t+i*D)%p
  have inj : Set.InjOn f (range p:Set ℕ) := by
    intro i hi j hj e
    have r : i*D ≡ j*D [MOD p] := Nat.ModEq.add_left_cancel' t e
    rw [mul_comm i,mul_comm j] at r
    have a : i ≡ j [MOD p] := Nat.ModEq.cancel_left_of_coprime co r
    change i%p=j%p at a
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at a
  have sub : (range p).image f ⊆ range p := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have eq := eq_of_subset_of_card_le sub (card_image_iff.mpr inj).ge
  have h : ∑ i ∈ (range p).image f, (if i=0 then (1:ℝ) else 0) = 1 := by
    rw [eq,sum_ite_eq',if_pos (mem_range.mpr hp)]
  rw [sum_image inj] at h
  simpa only [f,spike,Nat.dvd_iff_mod_eq_zero] using h

lemma atom_zero {p D : ℕ} (hp : 0<p) (co : p.Coprime D) (t : ℕ) :
    ∑ i ∈ range p, atom p (t+i*D) = 0 := by
  unfold atom
  rw [sum_sub_distrib,single_hit hp co,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

lemma atom_square {p D : ℕ} (hp : 0<p) (co : p.Coprime D) (t : ℕ) :
    ∑ i ∈ range p, atom p (t+i*D)^2 ≤ 1 := by
  have e (k : ℕ) : atom p k ^ 2 = (1/(p:ℝ))^2 + (1-2/(p:ℝ))*spike p k := by
    unfold atom spike
    split_ifs <;> ring
  simp_rw [e]
  rw [sum_add_distrib,← mul_sum,single_hit hp co,sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith

end Local470.Rough

/-! ## Orthogonality over a full period -/

namespace Local470.Rough
open Finset Sift Linear

lemma diag {s : Finset ℕ} (h : Good s) (t : ℕ) :
    ∑ i ∈ range (value s), wave s (t+i)^2 ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [value,wave]
  | @insert p s miss ih =>
    have g : Good s := fun i hi => h i (mem_insert_of_mem hi)
    have pr := h p (mem_insert_self _ _)
    have e : value (insert p s) = p * value s := prod_insert miss
    rw [e,Block.by_blocks,sum_comm]
    apply le_trans _ (ih g)
    apply sum_le_sum
    intro j _
    have expand (i : ℕ) :
        wave (insert p s) (t+(i*value s+j))^2 = atom p (t+j+i*value s)^2*wave s (t+j)^2 := by
      rw [show t+(i*value s+j)=t+j+i*value s by omega,
        show wave (insert p s) (t+j+i*value s) =
          atom p (t+j+i*value s)*wave s (t+j+i*value s) by unfold wave; rw [prod_insert miss],
        wave_period (dvd_mul_left _ _),mul_pow]
    simp_rw [expand]
    rw [← sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (atom_square pr.pos (cop g pr miss) _)

lemma off {s u : Finset ℕ} {p : ℕ} (hs : Good s) (hu : Good u)
    (ps : p∈s) (pu : p∉u) (t : ℕ) :
    ∑ i ∈ range (value s*value u), wave s (t+i)*wave u (t+i) = 0 := by
  let V := s.erase p
  let D := value V * value u
  have g : Good V := fun i hi => hs i (mem_erase.mp hi).2
  have pr := hs p ps
  have miss : p∉V := notMem_erase _ _
  have ins : insert p V=s := insert_erase ps
  have e : value s*value u=p*D := by
    have r : value s=p*value V := by rw [← ins]; exact prod_insert miss
    rw [r,mul_assoc]
  have co : p.Coprime D := (cop g pr miss).mul_right (cop hu pr pu)
  rw [e,Block.by_blocks,sum_comm]
  apply sum_eq_zero
  intro j _
  have expand (i : ℕ) :
      wave s (t+(i*D+j))*wave u (t+(i*D+j)) =
      atom p (t+j+i*D)*(wave V (t+j)*wave u (t+j)) := by
    have v : value V ∣ i*D := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have w : value u ∣ i*D := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have id (x : ℕ) : wave s x = atom p x * wave V x := by
      rw [← ins]
      unfold wave
      rw [prod_insert miss]
    rw [show t+(i*D+j)=t+j+i*D by omega,id,wave_period v,wave_period w,mul_assoc]
  simp_rw [expand]
  rw [← sum_mul,atom_zero pr.pos co,zero_mul]

lemma orthogonal {s u : Finset ℕ} (hs : Good s) (hu : Good u) (ne : s≠u) (t : ℕ) :
    ∑ i ∈ range (value s*value u), wave s (t+i)*wave u (t+i) = 0 := by
  by_cases sub : s ⊆ u
  · have g : ¬u⊆s := fun h => ne (Subset.antisymm sub h)
    obtain ⟨p,pu,ps⟩ := not_subset.mp g
    simp_rw [mul_comm (value s),mul_comm (wave s _)]
    exact off hu hs pu ps t
  obtain ⟨p,ps,pu⟩ := not_subset.mp sub
  exact off hs hu ps pu t

/-- Average over translations at a cost of two incomplete periods. -/
lemma periods {L N : ℕ} (lp : 0<L) (f : ℕ → ℝ) (sup : ∀ i, |f i|≤1)
    {A : ℝ} (ave : ∀ j, ∑ i ∈ range L, f (j+i) ≤ A) :
    ∑ i ∈ range N, f i ≤ (N:ℝ)*(A/L)+2*L := by
  have a (k : ℕ) (hk : k∈range L) :
      (∑ i ∈ range N, f i) - 2*L ≤ ∑ i ∈ range N, f (k+i) := by
    have e := (abs_le.mp (Rotation.remove_ends (U:=N) f sup (mem_range.mp hk).le)).1
    linarith
  have r := sum_le_sum a
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at r
  have y (i : ℕ) (_ : i∈range N) : ∑ k ∈ range L, f (k+i)≤A := by
    simp_rw [Nat.add_comm _ i]
    exact ave i
  have b := r.trans (sum_le_card_nsmul _ _ _ y)
  rw [card_range,nsmul_eq_mul] at b
  rw [← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact b

end Local470.Rough
#print axioms Local470.Rough.orthogonal

/-! ## A second moment upper bound on an arbitrary interval -/

namespace Local470.Rough
open Finset Sift
open scoped Classical

def pool (z : ℕ) := (Icc 1 z).filter Squarefree
noncomputable def mass (z : ℕ) := ∑ d ∈ pool z, (1:ℝ)/d
noncomputable def detector (z t : ℕ) := ∑ d ∈ pool z, wave d.primeFactors t
def clean (v N z : ℕ) := (range N).filter (fun i => z<(v+i).minFac)

lemma factor_good (d : ℕ) : Good d.primeFactors :=
  fun _ h => Nat.prime_of_mem_primeFactors h

lemma hit {z t : ℕ} (h : z<t.minFac) : detector z t=mass z := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨le,sq⟩ := mem_filter.mp hd
  have eq (p : ℕ) (hp : p∈d.primeFactors) : atom p t=1/(p:ℝ) := by
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
    have low := (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv).trans (mem_Icc.mp le).2
    have bad : ¬p∣t := fun g => h.not_ge ((Nat.minFac_le_of_dvd pr.two_le g).trans low)
    simp [atom,Linear.spike,bad]
  rw [wave,prod_congr rfl eq,prod_div_distrib,prod_const_one,← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree sq]

lemma pair {z d e : ℕ} (hd : d∈pool z) (he : e∈pool z) (v N : ℕ) :
    ∑ i ∈ range N, wave d.primeFactors (v+i)*wave e.primeFactors (v+i) ≤
      (if d=e then (N:ℝ)*(1/d) else 0)+2*(z:ℝ)^2 := by
  have xd : value d.primeFactors=d := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  have xe : value e.primeFactors=e := Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2
  have ad := mem_Icc.mp (mem_filter.mp hd).1
  have ae := mem_Icc.mp (mem_filter.mp he).1
  let f (i : ℕ) := wave d.primeFactors (v+i)*wave e.primeFactors (v+i)
  have sup (i : ℕ) : |f i|≤1 := by
    unfold f
    rw [abs_mul]
    exact mul_le_one₀ (wave_le (factor_good _) _) (abs_nonneg _) (wave_le (factor_good _) _)
  by_cases same : d=e
  · subst e
    rw [if_pos rfl]
    have ave (j : ℕ) : ∑ i ∈ range d, f (j+i) ≤ 1 := by
      have u := diag (factor_good d) (v+j)
      rw [xd] at u
      simpa only [f,Nat.add_assoc,sq] using u
    apply (periods (N:=N) ad.1 f sup ave).trans
    have l : d≤z^2 := ad.2.trans (Nat.le_self_pow (by decide) _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by norm_num))
  rw [if_neg same]
  have ne : d.primeFactors≠e.primeFactors := fun h => same (xd.symm.trans ((congrArg value h).trans xe))
  have ave (j : ℕ) : ∑ i ∈ range (d*e), f (j+i) ≤ 0 := by
    have u := orthogonal (factor_good d) (factor_good e) ne (v+j)
    rw [xd,xe] at u
    simpa only [f,Nat.add_assoc] using u.le
  apply (periods (N:=N) (Nat.mul_pos ad.1 ae.1) f sup ave).trans
  rw [zero_div,mul_zero]
  have l : d*e≤z^2 := by rw [sq]; exact Nat.mul_le_mul ad.2 ae.2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by norm_num))

lemma square_sum (v N z : ℕ) :
    ∑ i ∈ range N, detector z (v+i)^2 ≤ N*mass z+2*(z:ℝ)^4 := by
  have main (d : ℕ) (hd : d∈pool z) :
      ∑ e ∈ pool z, ∑ i ∈ range N, wave d.primeFactors (v+i)*wave e.primeFactors (v+i) ≤
      (N:ℝ)*(1/d)+(pool z).card*(2*(z:ℝ)^2) := by
    apply (sum_le_sum (fun _ he => pair hd he v N)).trans_eq
    rw [sum_add_distrib,sum_ite_eq,if_pos hd,sum_const,nsmul_eq_mul]
  have c : (pool z).card ≤ z := by
    simpa [pool,Nat.card_Icc] using card_filter_le (Icc 1 z) Squarefree
  unfold detector
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply le_trans (b:=∑ d ∈ pool z, ((N:ℝ)*(1/d)+(pool z).card*(2*(z:ℝ)^2)))
  · apply sum_le_sum
    intro d hd
    rw [sum_comm]
    exact main d hd
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have cc : ((pool z).card:ℝ)≤z := by exact_mod_cast c
  apply le_trans (b:=(z:ℝ)*(z*(2*(z:ℝ)^2)))
  · gcongr
  exact le_of_eq (by ring)

theorem clean_bound (v N z : ℕ) (large : z^4≤N) (positive : 1≤mass z) :
    ((clean v N z).card:ℝ)*mass z ≤ 3*N := by
  have mp : 0<mass z := by linarith
  apply le_of_mul_le_mul_right _ mp
  rw [mul_assoc,← sq,← nsmul_eq_mul,← sum_const]
  have e : ∑ _i ∈ clean v N z, mass z^2 =
      ∑ i ∈ clean v N z, detector z (v+i)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [hit (mem_filter.mp hi).2]
  rw [e]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  apply (square_sum v N z).trans
  have x : (z:ℝ)^4≤N := by exact_mod_cast large
  linarith only [x,mul_le_mul_of_nonneg_left positive (Nat.cast_nonneg N)]

end Local470.Rough
#print axioms Local470.Rough.clean_bound

/-! ## Reciprocals of squarefree moduli -/

namespace Local470.Rough
open Finset
open scoped Classical

lemma tail (z : ℕ) (p : 2≤z) :
    ∑ i ∈ Icc 2 z, 1/(i:ℝ)^2 ≤ 3/4-1/(z:ℝ) := by
  induction z, p using Nat.le_induction with
  | base => norm_num
  | succ z hz ih =>
    have zp : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
    have e : Icc 2 (z+1) = insert (z+1) (Icc 2 z) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [e,sum_insert (by simp),add_comm]
    apply (add_le_add ih le_rfl).trans
    push_cast
    field_simp
    nlinarith

lemma density (z : ℕ) (p : 2≤z) : (z:ℝ)/4 ≤ (pool z).card := by
  let T := (Icc 1 z).filter (fun n => ¬Squarefree n)
  let A (i : ℕ) := (Icc 1 (z/(i*i))).image (fun j => (i*i)*j)
  have sub : T ⊆ (Icc 2 z).biUnion A := by
    intro n hn
    obtain ⟨le,miss⟩ := mem_filter.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at miss
    push Not at miss
    obtain ⟨i,pr,dv⟩ := miss
    have d := Nat.le_of_dvd (show 0<n from (mem_Icc.mp le).1) dv
    have ip := pr.pos
    have upper := (mem_Icc.mp le).2
    have u := Nat.le_mul_of_pos_right i ip
    exact mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨pr.two_le,by omega⟩,
      mem_image.mpr ⟨n/(i*i),mem_Icc.mpr ⟨Nat.div_pos d (by positivity),Nat.div_le_div_right upper⟩,
        Nat.mul_div_cancel' dv⟩⟩
  have sm : (T.card:ℝ) ≤ (z:ℝ)*(3/4) := by
    apply le_trans (b:=∑ i ∈ Icc 2 z, ((A i).card:ℝ))
    · exact_mod_cast (card_le_card sub).trans card_biUnion_le
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((tail z p).trans (sub_le_self _ (by positivity))) (Nat.cast_nonneg z))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have c : (A i).card≤z/(i*i) := by
      unfold A
      exact card_image_le.trans (by simp [Nat.card_Icc])
    rw [mul_one_div,sq,← Nat.cast_mul]
    exact (Nat.cast_le.mpr c).trans Nat.cast_div_le
  have total : (pool z).card+T.card=z := by
    unfold pool T
    rw [card_filter_add_card_filter_not,Nat.card_Icc,Nat.add_sub_cancel]
  have e : ((pool z).card:ℝ)+T.card=z := by exact_mod_cast total
  linarith

lemma lower_mass (k : ℕ) : (k:ℝ)/8≤mass (8^k) := by
  induction k with
  | zero => unfold mass; rw [Nat.cast_zero,zero_div]; positivity
  | succ k ih =>
    let z := 8^k
    have zp : 0<z := by unfold z; positivity
    have sub : pool z ⊆ pool (z*8) := by
      intro i hi
      obtain ⟨h,s⟩ := mem_filter.mp hi
      rw [mem_Icc] at h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,by omega⟩,s⟩
    have c : (pool z).card≤z := by simpa [pool,Nat.card_Icc] using card_filter_le (Icc 1 z) Squarefree
    have g := density (z*8) (by omega)
    have num : z≤(pool (z*8) \ pool z).card := by
      have d : 2*z≤(pool (z*8)).card := by
        push_cast at g
        exact_mod_cast (show 2*(z:ℝ)≤(pool (z*8)).card by linarith)
      rw [card_sdiff_of_subset sub]
      omega
    have pay : (1:ℝ)/8 ≤ ∑ i ∈ pool (z*8) \ pool z, (1:ℝ)/i := by
      apply le_trans (b:=∑ _i ∈ pool (z*8) \ pool z, 1/((z:ℝ)*8))
      · rw [sum_const,nsmul_eq_mul]
        apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr num) (by positivity))
        field_simp
        norm_num
      apply sum_le_sum
      intro i hi
      obtain ⟨l,r⟩ := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
      exact one_div_le_one_div_of_le (by exact_mod_cast l : (0:ℝ) < i) (by exact_mod_cast r)
    rw [sum_sdiff_eq_sub sub] at pay
    rw [pow_succ,Nat.cast_succ]
    change _ ≤ mass (z*8)
    change (1:ℝ)/8 ≤ mass (z*8)-mass z at pay
    change (k:ℝ)/8≤mass z at ih
    linarith

theorem upper (v N k : ℕ) (enough : 8≤k) (size : (8^k)^4 ≤ N) :
    ((clean v N (8^k)).card:ℝ) ≤ 24*N/(k:ℝ) := by
  have p : (8:ℝ) ≤ k := by exact_mod_cast enough
  have mp := lower_mass k
  have h := clean_bound v N (8^k) size (by linarith)
  rw [le_div_iff₀ (by linarith : 0<(k:ℝ))]
  linarith only [h,mul_le_mul_of_nonneg_left mp (Nat.cast_nonneg (clean v N (8^k)).card)]

end Local470.Rough
#print axioms Local470.Rough.upper

/-! ## Counting both factors -/

namespace Local470.Rough
open Finset Sift

noncomputable def slice (n y Y M : ℕ) :=
  (thin n y Y).filter (fun t => M≤t.minFac ∧ t.minFac<2*M)

lemma cofactor {n y Y M t : ℕ} (a : 5≤n) (room : Y≤X n-2*D n)
    (ht : t∈slice n y Y M) :
    let p := t.minFac
    let m := t/p
    let v := (X n-2*D n)/p
    v≤m ∧ m-v<4*D n/M+2 ∧ y<m.minFac := by
  obtain ⟨hs,l,r⟩ := mem_filter.mp ht
  obtain ⟨h,lt,big,sm⟩ := mem_filter.mp hs
  have up : t≤X n+2*D n := by
    have := (Mean.scale_basic a).2.2
    rw [mem_range,stop] at h
    omega
  have tp := Nat.minFac_pos t
  have e := Nat.div_mul_cancel (Nat.minFac_dvd t)
  have c : (X n-2*D n)/t.minFac ≤ t/t.minFac := Nat.div_le_div_right lt
  have h1 := Nat.lt_div_mul_add (a:=X n-2*D n) tp
  have mp : 0<M := by omega
  have z : 4*D n < (4*D n/M+1)*t.minFac := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ l)
    rw [add_mul,one_mul]
    exact Nat.lt_div_mul_add mp
  refine ⟨c,?_,?_⟩
  · have g : t/t.minFac < (X n-2*D n)/t.minFac+(4*D n/M+1)+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=t.minFac)
      rw [add_mul,one_mul,add_mul]
      omega
    omega
  have ne : t/t.minFac≠1 := by
    intro eq
    rw [eq,one_mul] at e
    omega
  have dv : t/t.minFac ∣ t := ⟨_,e.symm⟩
  exact big.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime ne).two_le
    (dvd_trans (Nat.minFac_dvd _) dv))

theorem slice_bound {n y Y M k : ℕ} (a : 5≤n) (room : Y≤X n-2*D n)
    (enough : 8≤k) (low : 8^k≤y) (large : (8^k)^4≤M)
    (length : (8^k)^4*M ≤ D n) :
    ((slice n y Y M).card:ℝ) ≤ 3456*D n/(k:ℝ)^2 := by
  let z := 8^k
  let N := 4*D n/M+2
  let T := clean M M z
  let v (i : ℕ) := (X n-2*D n)/(M+i)
  let A (i : ℕ) := (clean (v i) N z).image (fun j => (v i+j)*(M+i))
  have sub : slice n y Y M ⊆ T.biUnion A := by
    intro t ht
    obtain ⟨hs,l,r⟩ := mem_filter.mp ht
    obtain ⟨_,lt,big,sm⟩ := mem_filter.mp hs
    have pr := Nat.minFac_prime (show t≠1 by
      intro e
      rw [e,Nat.minFac_one] at big
      have u : 0<8^k := by positivity
      omega)
    have h : t.minFac-M ∈ T := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega),?_⟩
      rw [Nat.add_sub_of_le l,pr.minFac_eq]
      exact low.trans_lt big
    obtain ⟨u,w,b⟩ := cofactor a room ht
    refine mem_biUnion.mpr ⟨t.minFac-M,h,?_⟩
    unfold A v
    rw [Nat.add_sub_of_le l]
    refine mem_image.mpr ⟨t/t.minFac-(X n-2*D n)/t.minFac,mem_filter.mpr
      ⟨mem_range.mpr w,?_⟩,?_⟩
    · rw [Nat.add_sub_of_le u]
      exact low.trans_lt b
    rw [Nat.add_sub_of_le u,Nat.div_mul_cancel (Nat.minFac_dvd t)]
  have mp : 0<M := lt_of_lt_of_le (by positivity) large
  have size : z^4≤N := by
    have d := (Nat.le_div_iff_mul_le mp).mpr length
    unfold N
    exact d.trans ((Nat.div_le_div_right (by omega : D n≤4*D n)).trans (by omega))
  have hM : M≤D n := (Nat.le_mul_of_pos_left _ (by positivity : 0<(8^k:ℕ)^4)).trans length
  have mn : (M:ℝ)*N≤6*D n := by
    have l := Nat.div_mul_le_self (4*D n) M
    have h : M*N ≤ 6*D n := by unfold N; rw [mul_add,mul_comm M]; omega
    exact_mod_cast h
  apply le_trans (b:=∑ i ∈ T, ((A i).card:ℝ))
  · exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have one (i : ℕ) (_ : i∈T) : ((A i).card:ℝ)≤24*N/(k:ℝ) :=
    (Nat.cast_le.mpr card_image_le).trans (upper _ _ _ enough size)
  apply (sum_le_card_nsmul _ _ _ one).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (upper _ _ _ enough large)
    (by positivity : 0≤24*N/(k:ℝ))).trans
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  field_simp
  linarith

/-- Count by least prime factor. The cofactor has no smaller prime divisor,
so both sides admit the elementary upper sieve even for three prime factors. -/
theorem thin_bound {n y k : ℕ} (a : 5≤n) (enough : 8≤k) (low : 8^k≤y)
    (large : (8^k)^4≤y) (j : ℕ) (room : y*2^j≤X n-2*D n)
    (length : (8^k)^4*(y*2^j) ≤ D n) :
    ((thin n y (y*2^j)).card:ℝ) ≤ j*(3456*D n/(k:ℝ)^2) := by
  induction j with
  | zero =>
    have e : thin n y (y*2^0)=∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have g := (mem_filter.mp ht).2
      simp only [pow_zero,mul_one] at g
      omega
    rw [e]; simp
  | succ j ih =>
    let M := y*2^j
    have e : y*2^(j+1) = 2*M := by unfold M; rw [pow_succ]; ring
    have le : M≤y*2^(j+1) := by rw [e]; omega
    have ml := (Nat.mul_le_mul_left ((8^k)^4) le).trans length
    have b := ih (le.trans room) ml
    have c := slice_bound a room enough low
      (large.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<(2:ℕ)^j))) ml
    have sub : thin n y (y*2^(j+1)) ⊆ thin n y M ∪ slice n y (y*2^(j+1)) M := by
      intro t ht
      by_cases l : t.minFac<M
      · obtain ⟨u,v,w,_⟩ := mem_filter.mp ht
        exact mem_union_left _ (mem_filter.mpr ⟨u,v,w,l⟩)
      have hi := (mem_filter.mp ht).2.2.2
      rw [e] at hi
      exact mem_union_right _ (mem_filter.mpr ⟨ht,le_of_not_gt l,hi⟩)
    apply le_trans _ ((add_le_add b c).trans_eq (by push_cast; ring :
      (j:ℝ)*(3456*D n/(k:ℝ)^2) + 3456*D n/(k:ℝ)^2 = ↑(j+1:ℕ)*(3456*D n/(k:ℝ)^2)))
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

end Local470.Rough
#print axioms Local470.Rough.thin_bound
