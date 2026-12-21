/-
Erdős 470(ii). The bilinear estimate for the actual prime weights.
Lean v4.35.0. SPDX-License-Identifier: Apache-2.0

Bilinear.saving deduces a quantitative form of (3) from a bound on the
third Gowers energy. A fixed partition suffices because the inner row
correlations are squared before the summation region is enlarged.
Mean.infinite_of_prime_upper uses the same energy input at a fixed
threshold together with a one-sided upper bound for the weighted prime
sum. Both analytic bounds remain hypotheses.
-/
import Erdos470Shifts

/-! ## Column differences and finite support -/

namespace Local470.Bilinear
open Finset Block Smooth

noncomputable def entry (W : ℝ → ℝ) (m : ℕ) (i : ℤ) := W (m*(i:ℝ))
noncomputable def dotSq (W : ℝ → ℝ) (m k : ℕ) :=
  (∑ᶠ i : ℤ, entry W m i * entry W k i)^2
noncomputable def form (W : ℝ → ℝ) (a : ℕ → ℝ) (b : ℤ → ℝ) (m : ℕ) :=
  a m * ∑ᶠ i : ℤ, b i * entry W m i

lemma dot_symm (W : ℝ → ℝ) (m k : ℕ) : dotSq W m k = dotSq W k m := by
  unfold dotSq
  simp_rw [mul_comm (entry W m _)]

lemma entry_near {W : ℝ → ℝ} {M D X : ℝ} (s : Supported W X D) (p : 0<M) (d : 0≤D)
    {m : ℕ} (hm : M≤m) {i : ℤ} (hi : entry W m i ≠ 0) :
    |(i:ℝ)-X/m|≤2*(D/M) := by
  simpa only [sub_zero] using support_close p d hm s (i:=i) (t:=0) (by simpa [entry] using hi)

noncomputable def offsets (B : ℝ) :=
  (near 0 (2*B)).filter (fun i : ℤ => |(i:ℝ)| ≤ 4*B)

/-- Expand a row correlation into the signed column differences. -/
lemma expand {W : ℝ → ℝ} {M D X : ℝ} (s : Supported W X D) (p : 0<M) (d : 0≤D)
    {m : ℕ} (hm : M≤m) (r : ℕ) :
    dotSq W m (m+r) = ∑ e ∈ offsets (D/M), ∑ᶠ i : ℤ, rectangle W r e m i := by
  let f (i : ℤ) := entry W m i * entry W (m+r) i
  let I := near (X/m) (D/M)
  let E := offsets (D/M)
  have sub (i : ℤ) (hi : f i≠0) : i∈I := by
    have h := abs_le.mp (entry_near s p d hm (i:=i) (left_ne_zero_of_mul hi))
    apply mem_Icc.mpr
    refine ⟨?_,Int.le_floor.mpr (by linarith only [h.2])⟩
    apply Int.cast_le (R:=ℝ) |>.mp
    linarith only [Int.floor_le (X/m-2*(D/M)),h.1]
  have eq (i : ℤ) (hi : f i≠0) : ∑ e ∈ E, f (i+e) = ∑ j ∈ I, f j := by
    have localize (j : ℤ) (hj : f j≠0) : j-i∈E := by
      have a := entry_near s p d hm (i:=i) (left_ne_zero_of_mul hi)
      have b := entry_near s p d hm (i:=j) (left_ne_zero_of_mul hj)
      apply mem_filter.mpr
      suffices h : |((j-i:ℤ):ℝ)| ≤ 4*(D/M) from ⟨in_near_zero (by linarith),h⟩
      rw [Int.cast_sub]
      have h := abs_sub_le (j:ℝ) (X/m) (i:ℝ)
      rw [abs_sub_comm (X/m)] at h
      linarith
    have lhs : ∑ᶠ e : ℤ, f (i+e) = ∑ e ∈ E, f (i+e) := by
      apply finsum_eq_sum_of_support_subset
      intro e he
      simpa using localize (i+e) he
    rw [← lhs,← finsum_eq_sum_of_support_subset f (s:=I) (fun j hj => sub j hj)]
    exact finsum_comp_equiv (Equiv.addLeft i) (f:=f)
  have changeVars (e : ℤ) :
      ∑ᶠ i : ℤ, rectangle W r e m i = ∑ i ∈ I, f i * f (i+e) := by
    have id (i : ℤ) : rectangle W r e m i = f i * f (i+e) := by
      simp only [rectangle,corner,f,entry,Nat.cast_add,Int.cast_add]
    simp_rw [id]
    exact finsum_eq_sum_of_support_subset _ (fun i hi => sub i (left_ne_zero_of_mul hi))
  simp_rw [changeVars]
  rw [sum_comm]
  change (∑ᶠ i : ℤ, f i)^2 = _
  rw [finsum_eq_sum_of_support_subset f (s:=I) (fun j hj => sub j hj),sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  by_cases z : f i=0
  · rw [z,zero_mul,zero_mul]
  rw [eq i z]

end Local470.Bilinear

/-! ## Cauchy-Schwarz within a fixed block -/

namespace Local470.Bilinear
open Finset Block Smooth

lemma sq_count {α : Type} (I : Finset α) (a : α → ℝ) (ha : ∀ i, |a i|≤1) :
    ∑ i ∈ I, a i^2 ≤ (I.card:ℝ) := by
  simpa only [nsmul_eq_mul,mul_one] using sum_le_card_nsmul I (fun i => a i^2) (1:ℝ)
    (fun i _ => by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (ha i) 2)

lemma fourth_sum {α : Type} (I : Finset α) (a : α → ℝ) :
    (∑ i ∈ I, a i)^4 ≤ (I.card:ℝ)^3*(∑ i ∈ I, a i^4) := by
  have sqc (f : α → ℝ) : (∑ i ∈ I, f i)^2 ≤ (I.card:ℝ)*∑ i ∈ I, f i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) f
  have u := pow_le_pow_left₀ (sq_nonneg _) (sqc a) 2
  rw [← pow_mul,mul_pow] at u
  apply u.trans
  have t := sqc (fun i => a i^2)
  simp_rw [← pow_mul] at t
  exact (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans_eq (by ring)

lemma columns {W : ℝ → ℝ} {M D h : ℝ} (s : Supported W (D*h) D)
    (p : 0<M) (d : 0<D) (hp : 0<h)
    {m u : ℕ} (mu : M≤u) (l : u≤m) (r : (m:ℝ)-u ≤ M/h)
    {i : ℤ} (hi : entry W m i ≠ 0) : i∈near (D*h/u) (2*(D/M)) := by
  have mu' : (u:ℝ)≤m := by exact_mod_cast l
  have mm := mu.trans mu'
  have gap := reciprocal_gap p mm mu (U:=M/h)
    (by rwa [abs_of_nonneg (sub_nonneg.mpr mu')])
  have close : |D*h/m-D*h/u| ≤ D/M := by
    rw [div_eq_mul_inv,div_eq_mul_inv,← mul_sub,abs_mul,abs_of_pos (mul_pos d hp)]
    exact (mul_le_mul_of_nonneg_left gap (mul_pos d hp).le).trans_eq (by field_simp)
  have both := abs_le.mp ((abs_sub_le (i:ℝ) _ _).trans
    (add_le_add (entry_near s p d.le mm hi) close))
  have b : 0≤D/M := by positivity
  apply mem_Icc.mpr
  refine ⟨?_,Int.le_floor.mpr (by linarith only [both.2,b])⟩
  apply Int.cast_le (R:=ℝ) |>.mp
  linarith only [Int.floor_le (D*h/u-2*(2*(D/M))),both.1,b]

lemma fixed_block {W : ℝ → ℝ} {M D h : ℝ} (s : Supported W (D*h) D)
    (p : 0<M) (width : M≤D) (hp : 0<h) (I : Finset ℕ) {u : ℕ} (mu : M≤u)
    (inside : ∀ m ∈ I, u≤m ∧ (m:ℝ)-u ≤ M/h)
    (size : (I.card:ℝ)≤M/h) {a : ℕ → ℝ} {b : ℤ → ℝ}
    (ha : ∀ i, |a i|≤1) (hb : ∀ i, |b i|≤1) :
    (∑ m ∈ I, form W a b m)^4 ≤
      (12*(D/h))^2*(∑ m ∈ I, ∑ k ∈ I, dotSq W m k) := by
  let J := near (D*h/u) (2*(D/M))
  have d := p.trans_le width
  have sz : (J.card:ℝ) ≤ 12*(D/M) :=
    (near_card _ (by linarith only [(one_le_div p).mpr width] : 1≤2*(D/M))).trans_eq (by ring)
  have sub (m : ℕ) (hm : m∈I) (i : ℤ) (ne : entry W m i≠0) : i∈J :=
    columns s p d hp mu (inside m hm).1 (inside m hm).2 ne
  have eq : ∑ m ∈ I, form W a b m = ∑ j ∈ J, b j * ∑ m ∈ I, a m * entry W m j := by
    simp_rw [mul_sum]
    rw [sum_comm (s:=J)]
    apply sum_congr rfl
    intro m hm
    rw [form,finsum_eq_sum_of_support_subset _ (s:=J)
      (fun i hi => sub m hm i (right_ne_zero_of_mul hi)),mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  have dot : rectangles I J (entry W) = ∑ m ∈ I, ∑ k ∈ I, dotSq W m k := by
    rw [rect_expand]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro k _
    rw [dotSq,finsum_eq_sum_of_support_subset _ (s:=J)
      (fun i hi => sub m hm i (left_ne_zero_of_mul hi))]
  rw [eq]
  apply (bilinear_fourth I J (entry W) a b).trans
  rw [dot,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul ((sq_count J b hb).trans sz) ((sq_count I a ha).trans size)
    (by positivity) (by positivity)).trans_eq (by field_simp)

end Local470.Bilinear
#print axioms Local470.Bilinear.fixed_block

/-! ## Adding cross-block pairs and summing row differences -/

namespace Local470.Bilinear
open Finset Block Smooth

noncomputable def tails (W : ℝ → ℝ) (endpt r m : ℕ) :=
  ∑ j ∈ range r, if m+j<endpt then dotSq W m (m+j) else 0

/-- After applying Cauchy-Schwarz, we can add all nearby cross-block pairs
since their contributions are squares. No average over origins is needed. -/
lemma enlarge (W : ℝ → ℝ) (I : Finset ℕ) {u r endpt : ℕ}
    (inside : ∀ m ∈ I, u≤m ∧ m<u+r ∧ m<endpt) :
    (∑ m ∈ I, ∑ k ∈ I, dotSq W m k) ≤ 2*∑ m ∈ I, tails W endpt r m := by
  let upper := fun m k => if m≤k then dotSq W m k else 0
  have pos (m k : ℕ) : 0≤dotSq W m k := sq_nonneg _
  have both (m k : ℕ) : dotSq W m k ≤ upper m k + upper k m := by
    unfold upper
    rw [dot_symm W k m]
    split_ifs <;> first | omega | linarith only [pos m k]
  have first (m : ℕ) (hm : m∈I) :
      ∑ k ∈ I, upper m k ≤ tails W endpt r m := by
    let T := I.filter (fun k => m≤k)
    have sub : T.image (fun k => k-m) ⊆ range r := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have l := (inside m hm).1
      have mk := (mem_filter.mp hk).2
      have h := (inside k (mem_filter.mp hk).1).2.1
      exact mem_range.mpr (by omega)
    have inj : Set.InjOn (fun k => k-m) (T:Set ℕ) := by
      intro i hi j hj eq
      have l := (mem_filter.mp hi).2
      have h := (mem_filter.mp hj).2
      change i-m=j-m at eq
      omega
    unfold tails upper
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by
      split_ifs <;> first | exact pos _ _ | exact le_rfl))
    rw [← sum_filter,sum_image inj]
    apply sum_le_sum
    intro k hk
    obtain ⟨h,l⟩ := mem_filter.mp hk
    rw [Nat.add_sub_of_le l,if_pos (inside k h).2.2]
  apply (sum_le_sum (fun m _ => sum_le_sum (fun k _ => both m k))).trans
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun m k => upper k m),two_mul]
  exact add_le_add (sum_le_sum first) (sum_le_sum first)

lemma tails_sum (W : ℝ → ℝ) (v N r : ℕ) :
    ∑ m ∈ Ico v (v+N), tails W (v+N) r m =
      ∑ j ∈ range r, ∑ i ∈ range (N-j), dotSq W (v+i) (v+i+j) := by
  unfold tails
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,← sum_filter]
  have e : (range N).filter (fun i => v+i+j<v+N) = range (N-j) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]

lemma rectangle_identity {n : ℕ} (a : 5≤n) {M : ℝ} (p : 0<M) {v : ℕ}
    (low : M≤v) (N r : ℕ) :
    ∑ m ∈ Ico v (v+N), tails (weight n) (v+N) r m =
      ∑ t ∈ ((range r).image (fun j : ℕ => (j:ℤ))) ×ˢ offsets ((D n:ℝ)/M),
        products n v (N-t.1.toNat) t := by
  rw [tails_sum,sum_product,sum_image (by intro i _ j _ eq; exact Int.ofNat_injective eq)]
  apply sum_congr rfl
  intro j _
  simp only [Int.toNat_natCast,products]
  rw [sum_comm (s:=offsets _)]
  apply sum_congr rfl
  intro i _
  have h : M ≤ ((v+i:ℕ):ℝ) := by push_cast; exact low.trans (le_add_of_nonneg_right (by positivity))
  simpa only [Nat.cast_add,Int.cast_natCast] using expand (weight_window a).1 p
    (Nat.cast_nonneg _) h j

end Local470.Bilinear
#print axioms Local470.Bilinear.rectangle_identity

/-! ## Hölder across blocks -/

namespace Local470.Bilinear
open Finset Block Smooth

lemma blocks_count {M h : ℝ} (p : 1≤h) (small : h≤M) {N : ℕ} (size : (N:ℝ)≤2*M) :
    let r := ⌊M/h⌋₊
    0<r ∧ ((N/r+1:ℕ):ℝ) ≤ 5*h := by
  let r := ⌊M/h⌋₊
  have hp : 0<h := by linarith
  have rp : 1≤r := Nat.le_floor (by simpa using (one_le_div hp).mpr small)
  have real : (1:ℝ)≤r := by exact_mod_cast rp
  have low : M/h ≤ 2*r := by
    have e : M/h < (r:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have count : ((N/r:ℕ):ℝ) ≤ 4*h := by
    apply Nat.cast_div_le.trans
    rw [div_le_iff₀ (by linarith : 0<(r:ℝ))]
    linarith only [size,(div_le_iff₀ hp).mp low]
  refine ⟨rp,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  linarith

theorem partition {W : ℝ → ℝ} {M D h : ℝ} (s : Supported W (D*h) D)
    (hp : 1≤h) (small : h≤M) (width : M≤D)
    {v N : ℕ} (low : M≤v) (size : (N:ℝ)≤2*M)
    {a : ℕ → ℝ} {b : ℤ → ℝ} (ha : ∀ i, |a i|≤1) (hb : ∀ i, |b i|≤1) :
    (∑ m ∈ Ico v (v+N), form W a b m)^4 ≤
      (5*h)^3*((12*(D/h))^2*(2*∑ m ∈ Ico v (v+N), tails W (v+N) ⌊M/h⌋₊ m)) := by
  have h0 : 0<h := by linarith
  have mp := h0.trans_le small
  let r := ⌊M/h⌋₊
  let T := range (N/r+1)
  let I := Ico v (v+N)
  let g (m : ℕ) := (m-v)/r
  let J (i : ℕ) := I.filter fun m => g m=i
  obtain ⟨rp,tc⟩ := blocks_count hp small size
  have card : (T.card:ℝ)≤5*h := by unfold T; rw [card_range]; exact tc
  have inT (m : ℕ) (hm : m∈I) : g m∈T := by
    have t := mem_Ico.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : m-v ≤ N)))
  have inside (i m : ℕ) (hm : m∈J i) :
      v+i*r≤m ∧ m<v+i*r+r ∧ m<v+N := by
    obtain ⟨h,eq⟩ := mem_filter.mp hm
    obtain ⟨l,u⟩ := mem_Ico.mp h
    change (m-v)/r=i at eq
    have h1 := Nat.div_mul_le_self (m-v) r
    have h2 := Nat.lt_div_mul_add (a:=m-v) (b:=r) rp
    rw [eq] at h1 h2
    omega
  have block (i : ℕ) :
      (∑ m ∈ J i, form W a b m)^4 ≤
        (12*(D/h))^2*(2*∑ m ∈ J i, tails W (v+N) r m) := by
    have u : M ≤ ((v+i*r:ℕ):ℝ) := by
      push_cast
      exact low.trans (le_add_of_nonneg_right (by positivity))
    have range' (m : ℕ) (hm : m∈J i) : m ∈ Ico (v+i*r) (v+i*r+r) :=
      mem_Ico.mpr ⟨(inside i m hm).1,(inside i m hm).2.1⟩
    have sz : (J i).card≤r := by
      simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using
        (card_le_card (show J i ⊆ Ico (v+i*r) (v+i*r+r) from fun {m} => range' m))
    have rr : (r:ℝ)≤M/h := Nat.floor_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left (enlarge W (J i) (inside i)) (sq_nonneg _))
    apply fixed_block s mp width h0 (J i) u _ ((Nat.cast_le.mpr sz).trans rr) ha hb
    intro m hm
    obtain ⟨l,hi⟩ := mem_Ico.mp (range' m hm)
    exact ⟨l,(sub_le_iff_le_add'.mpr (by exact_mod_cast hi.le :
      (m:ℝ) ≤ ((v+i*r:ℕ):ℝ)+r)).trans rr⟩
  have total := sum_fiberwise_of_maps_to inT (form W a b)
  rw [← total]
  apply (fourth_sum _ _).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i (_ : i∈T) => block i))
    (by positivity : 0≤(T.card:ℝ)^3)).trans
  rw [← mul_sum,← mul_sum]
  unfold J
  rw [sum_fiberwise_of_maps_to inT]
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) card 3)
  apply mul_nonneg (sq_nonneg _)
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro m _
  unfold tails
  apply sum_nonneg
  intro j _
  unfold dotSq
  split_ifs <;> positivity

end Local470.Bilinear
#print axioms Local470.Bilinear.partition

/-! ## The fourth-power estimate -/

namespace Local470.Bilinear
open Finset Block Smooth Filter

/-- Fourth-power form of (3) on the dyadic sequence. The coefficients are
arbitrary real functions bounded by one, and the sum over columns is finite
by the support of the interpolated prime weight. -/
theorem estimate :
    ∀ᶠ n in atTop, ∀ (M P : ℝ) (v N : ℕ) (a : ℕ → ℝ) (b : ℤ → ℝ),
      20≤P → P≤M/side n → P≤(D n:ℝ)/M → M^2≤4*(X n:ℝ) →
      M≤v → (v:ℝ)≤2*M → (v:ℝ)+N≤2*M+1 →
      (∀ m, |a m|≤1) → (∀ i, |b i|≤1) → Uniform n P →
      (∑ m ∈ Ico v (v+N), form (weight n) a b m)^4 ≤
        36000*(D n:ℝ)^4*rectangleLoss n P := by
  filter_upwards [eventually_ge_atTop 5,rectangle_bound] with n age rect
  intro M P v N a b p pa pb scale low start last ha hb energy
  obtain ⟨hp,_,eq,tiny⟩ := dyadic age
  have pos : 0<(side n:ℝ) := by linarith
  have small : (side n:ℝ)≤M := (one_le_div pos).mp (by linarith)
  have mp := pos.trans_le small
  have width : M≤D n := (one_le_div mp).mp (by linarith)
  have ph : P≤side n := by
    apply pb.trans
    apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos small).trans
    rw [div_le_iff₀ pos,← sq]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤6/5)))).trans tiny
  have s := (weight_window age).1
  rw [eq] at s
  let r := ⌊M/side n⌋₊
  let T := ((range r).image (fun j : ℕ => (j:ℤ))) ×ˢ offsets ((D n:ℝ)/M)
  have shifts (t : ℤ × ℤ) (ht : t∈T) :
      |(t.1:ℝ)| ≤ M/side n ∧ |(t.2:ℝ)| ≤ 4*((D n:ℝ)/M) := by
    obtain ⟨l,u⟩ := mem_product.mp ht
    obtain ⟨j,hj,e⟩ := mem_image.mp l
    refine ⟨?_,(mem_filter.mp u).2⟩
    rw [← e,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (mem_range.mp hj).le).trans (Nat.floor_le (by positivity))
  have ranges (t : ℤ × ℤ) (_ : t∈T) :
      M≤(v:ℝ) ∧ (v:ℝ)≤2*M ∧ (v:ℝ)+((N-t.1.toNat:ℕ):ℝ)≤2*M+1 := by
    exact ⟨low,start,(add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le _ _))).trans last⟩
  have bound := rect M P T (fun _ => 1) (fun _ => v) (fun j => N-j.toNat) small width
    scale p ph pa pb shifts (by simp) ranges energy
  simp only [one_mul] at bound
  apply (partition s (by linarith : 1≤(side n:ℝ)) small width low
    (by linarith : (N:ℝ)≤2*M) ha hb).trans
  rw [rectangle_identity age mp low]
  apply le_trans (b:=(5*(side n:ℝ))^3*((12*((D n:ℝ)/side n))^2*
      (2*((D n:ℝ)*((D n:ℝ)/side n)*rectangleLoss n P))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans bound) (by norm_num)) (sq_nonneg _)) (by positivity)
  exact le_of_eq (by field_simp; ring)

end Local470.Bilinear
#print axioms Local470.Bilinear.estimate

/-! ## A prescribed saving from the third Gowers energy -/

namespace Local470.Bilinear
open Finset Block Smooth Filter

/-- An upper bound for the unnormalized eighth power of the third Gowers
norm. The correlation is signed, and the square is taken after summing. -/
def ThirdEnergy (n : ℕ) (P : ℝ) : Prop :=
  ∀ I : Finset (ℤ × ℤ), ∑ t ∈ I, correlation (weight n) t.1 t.2 ^ 2 ≤ (D n:ℝ)^4/P^5

lemma to_uniform {n : ℕ} {P : ℝ} (input : ThirdEnergy n P) : Uniform n P := by
  intro σ τ hs ht I
  have sign (x : ℝ) (hx : |x|=1) : ∃ z : ℤ, (z:ℝ)=x ∧ z≠0 := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hx with rfl|rfl
    · exact ⟨1,by norm_num,by norm_num⟩
    · exact ⟨-1,by norm_num,by norm_num⟩
  obtain ⟨s,rfl,ns⟩ := sign σ hs
  obtain ⟨t,rfl,nt⟩ := sign τ ht
  let f (z : ℕ × ℕ) := (s*(z.1:ℤ),t*(z.2:ℤ))
  have inj : Function.Injective f := by
    intro x y he
    exact Prod.ext (Int.ofNat_injective (mul_left_cancel₀ ns (Prod.mk.inj he).1))
      (Int.ofNat_injective (mul_left_cancel₀ nt (Prod.mk.inj he).2))
  have bound := input (I.image f)
  rw [sum_image inj.injOn] at bound
  simpa only [f,Int.cast_mul,Int.cast_natCast,Triple.signed] using bound

noncomputable def overhead (n : ℕ) :=
  12*loss n*amplitude n^4 + 4*(6+2160*amplitude n^4)

lemma absorb {n : ℕ} {Q P : ℝ} (q : 0<Q) (p : 0<P)
    (budget : 72000*Q^4*overhead n ≤ P) (tail : 72000*Q^4 ≤ (11/10:ℝ)^n) :
    36000*rectangleLoss n P ≤ 1/Q^4 := by
  have a : overhead n/P ≤ 1/(72000*Q^4) := by
    rw [div_le_div_iff₀ p (by positivity),one_mul,mul_comm]
    exact budget
  have b : 1/(11/10:ℝ)^n ≤ 1/(72000*Q^4) := one_div_le_one_div_of_le (by positivity) tail
  apply (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ)≤36000)).trans_eq
  field_simp
  ring

/-- Given a target saving Q, it suffices to pay a polynomial factor in n
and Q^4 in the energy parameter. All constants are explicit. -/
theorem saving :
    ∀ᶠ n in atTop, ∀ (M P Q : ℝ) (v N : ℕ) (a : ℕ → ℝ) (b : ℤ → ℝ),
      0<Q → 72000*Q^4*overhead n ≤ P → 72000*Q^4 ≤ (11/10:ℝ)^n →
      20≤P → P≤M/side n → P≤(D n:ℝ)/M → M^2≤4*(X n:ℝ) →
      M≤v → (v:ℝ)≤2*M → (v:ℝ)+N≤2*M+1 →
      (∀ m, |a m|≤1) → (∀ i, |b i|≤1) → ThirdEnergy n P →
      |∑ m ∈ Ico v (v+N), form (weight n) a b m| ≤ (D n:ℝ)/Q := by
  filter_upwards [estimate] with n est
  intro M P Q v N a b q budget tail p pa pb scale low start last ha hb energy
  have f := est M P v N a b p pa pb scale low start last ha hb (to_uniform energy)
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity)
  rw [Even.pow_abs (by decide : Even 4),div_pow]
  apply f.trans
  rw [mul_comm (36000:ℝ),mul_assoc,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (absorb q (by linarith : 0<P) budget tail) (by positivity)

end Local470.Bilinear
#print axioms Local470.Bilinear.saving

/-! ## Bounding the mean by the same correlation energy -/

namespace Local470.Mean
open Finset Block Smooth Bilinear

noncomputable def cross (f : ℤ → ℝ) (s i : ℤ) := f i * f (i+s)

lemma square {f : ℤ → ℝ} {I E : Finset ℤ}
    (inside : ∀ i, f i≠0 → i∈I) (dif : ∀ i∈I, ∀ j∈I, j-i∈E) :
    (∑ i ∈ I, f i)^2 = ∑ s ∈ E, ∑ i ∈ I, cross f s i := by
  rw [sq,sum_mul,sum_comm (s:=E)]
  apply sum_congr rfl
  intro i hi
  unfold cross
  rw [← mul_sum]
  have e : ∑ᶠ s : ℤ, f (i+s) = ∑ s ∈ E, f (i+s) := by
    apply finsum_eq_sum_of_support_subset
    intro s hs
    simpa using dif i hi _ (inside _ hs)
  rw [← e,← finsum_eq_sum_of_support_subset f (s:=I) (fun j hj => inside j hj)]
  congr 1
  exact (finsum_comp_equiv (Equiv.addLeft i) (f:=f)).symm

lemma power {f : ℤ → ℝ} {I E : Finset ℤ}
    (inside : ∀ i, f i≠0 → i∈I) (dif : ∀ i∈I, ∀ j∈I, j-i∈E) :
    (∑ i ∈ I, f i)^8 ≤ (E.card:ℝ)^4 *
      ∑ t ∈ E ×ˢ E, (∑ i ∈ I, cross (cross f t.1) t.2 i)^2 := by
  have cs {α : Type} (T : Finset α) (F : α → ℝ) :
      (∑ j ∈ T, F j)^2 ≤ (T.card:ℝ)*∑ j ∈ T, (F j)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) F
  have a := cs E (fun s => ∑ i ∈ I, cross f s i)
  rw [← square inside dif,← pow_mul] at a
  have h (s : ℤ) : (∑ i ∈ I, cross f s i)^2 =
      ∑ t ∈ E, ∑ i ∈ I, cross (cross f s) t i :=
    square (fun i hi => inside i (left_ne_zero_of_mul hi)) dif
  simp_rw [h] at a
  have b := pow_le_pow_left₀ (by rw [pow_mul]; exact sq_nonneg _) a 2
  rw [← pow_mul,mul_pow,← sum_product' (f:=fun s t => ∑ i ∈ I, cross (cross f s) t i)] at b
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (cs (E ×ˢ E) (fun t => ∑ i ∈ I, cross (cross f t.1) t.2 i))
    (sq_nonneg _)).trans_eq
  rw [card_product,Nat.cast_mul]
  ring

lemma via_energy {n : ℕ} {P : ℝ} (input : ThirdEnergy n P) (I E : Finset ℤ)
    (inside : ∀ i : ℤ, weight n i ≠ 0 → i∈I) (dif : ∀ i∈I, ∀ j∈I, j-i∈E) :
    (∑ i ∈ I, weight n i)^8 ≤ (E.card:ℝ)^4 * ((D n:ℝ)^4/P^5) := by
  let f (i : ℤ) := weight n i
  have eq (t : ℤ × ℤ) :
      correlation (weight n) t.1 t.2 = ∑ i ∈ I, cross (cross f t.1) t.2 i := by
    have e (i : ℤ) : shifted (weight n) t.1 t.2 i = cross (cross f t.1) t.2 i := by
      simp only [shifted,corner,cross,f,Int.cast_add,add_right_comm (i:ℝ) (t.2:ℝ) (t.1:ℝ)]
    unfold correlation
    simp_rw [e]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply inside
    intro zero
    exact hi (by simp [cross,f,zero])
  have b := input (E ×ˢ E)
  simp_rw [eq] at b
  exact (power inside dif).trans (mul_le_mul_of_nonneg_left b (by positivity))

end Local470.Mean
#print axioms Local470.Mean.via_energy

/-! ## Restricting the interpolated sum to the original interval -/

namespace Local470.Mean
open Finset Block Smooth Bilinear Wide470

noncomputable def band (n : ℕ) := Ico ((X n:ℤ)-D n-side n) ((X n:ℤ)+D n+side n)
noncomputable def shifts (n : ℕ) := Icc (-4*(D n:ℤ)) (4*(D n:ℤ))
noncomputable def total (n : ℕ) := ∑ i ∈ band n, weight n i

lemma inside (n : ℕ) (i : ℤ) (ne : weight n i ≠ 0) : i∈band n := by
  have nz : weights (X n) (D n) (side n) i ≠ 0 := by
    intro z
    exact ne (by simp [weight,W,at_int,z])
  obtain ⟨m,hm,em⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨_,l,r⟩ := mem_filter.mp hm
  obtain ⟨j,hj,hc⟩ := exists_ne_zero_of_sum_ne_zero em
  have e := mem_Ico.mp hj
  have h : j ∈ region (X n) (D n) := by
    by_contra miss
    exact hc (by simp [centered,miss])
  rw [region,mem_Ico] at h
  rw [band,mem_Ico]
  omega

lemma scale_basic {n : ℕ} (a : 5≤n) : 1≤D n ∧ D n≤X n ∧ side n≤D n := by
  have p : 0<side n := by unfold side Fold470.H; positivity
  have hd := (dyadic a).2.1
  exact ⟨p.trans_le hd,Nat.div_le_self _ _,hd⟩

lemma compared {n : ℕ} (a : 5≤n) :
    |meanSum n - total n| ≤ 2*(side n:ℝ)*amplitude n := by
  obtain ⟨pd,le,hd⟩ := scale_basic a
  let I := (region (X n) (D n)).image (fun i : ℕ => (i:ℤ))
  have sub : I ⊆ band n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [region,mem_Ico] at hj
    rw [band,mem_Ico]
    omega
  have id : meanSum n = ∑ i ∈ I, weight n i := by
    unfold I
    rw [sum_image (by intro i _ j _ eq; exact Int.ofNat_injective eq)]
    simp only [Int.cast_natCast,meanSum]
  have count : (band n \ I).card = 2*side n := by
    rw [card_sdiff_of_subset sub,band,Int.card_Ico]
    unfold I region
    rw [card_image_iff.mpr (by intro i _ j _ e; exact Int.ofNat_injective e),Nat.card_Ico]
    omega
  rw [id,total,abs_sub_comm,← sum_sdiff_eq_sub sub]
  have z := Rotation.abs_sum_bound (band n \ I) _ (fun i _ => (weight_window a).2.1 (i:ℝ))
  rw [count,Nat.cast_mul,Nat.cast_ofNat] at z
  exact z

lemma total_bound {n : ℕ} {P : ℝ} (a : 5≤n) (input : ThirdEnergy n P) (pp : 0<P) :
    |total n|^8 ≤ (9*(D n:ℝ))^4*((D n:ℝ)^4/P^5) := by
  obtain ⟨pd,le,hd⟩ := scale_basic a
  have dif : ∀ i∈band n, ∀ j∈band n, j-i∈shifts n := by
    intro i hi j hj
    simp only [band,shifts,mem_Icc,mem_Ico] at hi hj ⊢
    omega
  have count : (shifts n).card≤9*D n := by rw [shifts,Int.card_Icc]; omega
  rw [Even.pow_abs (by decide : Even 8)]
  exact (via_energy input _ _ (inside n) dif).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast count) _) (by positivity))

end Local470.Mean
#print axioms Local470.Mean.total_bound

/-! ## A one-sided sufficient condition for infinitude -/

namespace Local470.Mean
open Finset Block Smooth Bilinear Filter

lemma boundary_small {n : ℕ} (a : 5≤n) :
    2*(side n:ℝ)*amplitude n ≤ (D n:ℝ)/2^30 := by
  have bounds := third_bounds n
  let t := third n/2
  have large : 25*n ≤ n^10 := by
    have q : n^3 ≤ n^10 := Nat.pow_le_pow_right (by omega) (by decide)
    apply le_trans _ q
    rw [pow_succ n 2]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left a 2)
  have ex : 35+t+2*m n≤k n+2 := by unfold m t; omega
  have low : t<2^t := Nat.lt_two_pow_self
  have amp : 2*(k n+3+1) ≤ 2^4 * 2^t := by
    unfold t at *
    omega
  have z : 2^31*side n*(2*(k n+3+1)) ≤ D n := by
    unfold D
    apply (Nat.le_div_iff_mul_le (by unfold side Fold470.H; positivity)).mpr
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ amp))
    rw [show 2^31*side n*(2^4*2^t)*side n = 2^(35+t+2*m n) by
      unfold side Fold470.H
      rw [pow_add,pow_add,pow_mul',show (2:ℕ)^35=2^31*2^4 by norm_num]
      ring]
    exact Nat.pow_le_pow_right (by decide) ex
  have z' : (2:ℝ)^31*side n*amplitude n ≤ D n := by
    unfold amplitude
    exact_mod_cast z
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2^30)]
  linarith only [z']

set_option exponentiation.threshold 500 in
theorem small_mean {n : ℕ} (a : 5≤n) (input : ThirdEnergy n (2^64)) :
    |meanSum n| ≤ (D n:ℝ)/2^29 := by
  have m : |total n| ≤ (D n:ℝ)/2^30 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (8:ℕ)≠0) (by positivity)
    apply (total_bound a input (by norm_num)).trans
    rw [div_pow,mul_pow,← mul_div_assoc,← pow_mul]
    rw [mul_assoc,← pow_add]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    linarith only [show (0:ℝ) ≤ (D n:ℝ)^8 by positivity]
  have z := abs_sub_le (meanSum n) (total n) 0
  rw [sub_zero,sub_zero] at z
  linarith only [z,m,(compared a).trans (boundary_small a)]

/-- A fixed energy threshold controls the mean error. The remaining
prime-sum hypothesis is one-sided and only needed on a cofinal subsequence. -/
theorem infinite_of_prime_upper
    (often : ∃ᶠ n in atTop, ThirdEnergy n (2^64) ∧ primeSum n ≤ (D n:ℝ)/2^26) :
    Set.Infinite Erdos470.PrimitiveWeird := by
  apply infinite_of_weighted
  apply (often.and_eventually (eventually_ge_atTop 5)).mono
  rintro n ⟨⟨input,bound⟩,age⟩
  have dp : 0<(D n:ℝ) := by exact_mod_cast (scale_basic age).1
  linarith only [(abs_le.mp (small_mean age input)).1,bound,dp]

end Local470.Mean
#print axioms Local470.Mean.small_mean
#print axioms Local470.Mean.infinite_of_prime_upper
