/-
Erdős 470(ii). Approximation by rotations and the count of exceptional slopes.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos470Upper.JointSieve

@[expose] public section

set_option exponentiation.threshold 1024

namespace Erdos470.Upper
open Local470.Rotation Finset

variable {z a b i : ℕ} {α : ℝ}

lemma shifts_of_nonresonant (big : 8 ≤ z) (nn : 0 ≤ α) (good : ¬ Resonant (z^20) (z^120) α)
    (ap : 0 < a) (az : a ≤ z^2) (bp : 0 < b) (bz : b ≤ z^2) (i : ℕ) :
    ∃ s u : ℕ, a ∣ s ∧ b ∣ u+i ∧ s ≤ z^124 ∧
      |(s:ℝ)*α-u| ≤ 2/(z:ℝ)^16 := by
  have zp : 0 < z := by omega
  have zp' : (0:ℝ) < z := by positivity
  have z8 : (8:ℝ) ≤ z := by exact_mod_cast big
  have ab : a*b ≤ z^4 := (Nat.mul_le_mul az bz).trans_eq (by ring)
  obtain ⟨d,hd,k,hk⟩ := Local470.Rotation.hit (by positivity) (by positivity) nn good
    (-(i:ℝ)/((a:ℝ)*b))
  let v : ℤ := a*(b:ℤ)*k-i
  have t : |((a:ℝ)*b*d)*α-v| ≤ 2/(z:ℝ)^16 := by
    have e : (a:ℝ)*b*d*α-v = (a*b)*((d:ℝ)*α - (-(i:ℝ)/(a*b)) - k) := by
      unfold v
      push_cast
      field_simp
      ring
    rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*b)]
    calc
      _ ≤ (z:ℝ)^4*(2/((z^20:ℕ):ℝ)) := mul_le_mul (by exact_mod_cast ab) hk (abs_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have small : 2/(z:ℝ)^16 < 1 := by
    rw [div_lt_one (by positivity)]
    exact lt_of_lt_of_le (by linarith : (2:ℝ) < z)
      (le_self_pow₀ (by linarith) (by decide))
  have pos : 0 ≤ v := by
    have lo := (abs_lt.mp (t.trans_lt small)).2
    have vr : (-1:ℝ) < v := by linarith only [lo,show 0 ≤ (a:ℝ)*b*d*α by positivity]
    have vi : (-1:ℤ) < v := by exact_mod_cast vr
    omega
  refine ⟨a*b*d,v.toNat,by rw [mul_assoc]; exact Nat.dvd_mul_right _ _,?_,?_,?_⟩
  · have e : (b:ℤ) ∣ (v.toNat:ℤ)+i := by
      rw [Int.toNat_of_nonneg pos]
      exact ⟨(a:ℤ)*k,by unfold v; ring⟩
    exact_mod_cast e
  · exact (Nat.mul_le_mul ab hd).trans_eq ((pow_add z 4 120).symm)
  · rw [← Int.cast_natCast (R:=ℝ) v.toNat,Int.toNat_of_nonneg pos]
    push_cast
    exact t

/-- Linearization on an interval longer than every shift used in the sieve. -/
lemma translates_of_linear {X : ℕ → ℝ} {w : ℝ}
    (big : 8 ≤ z) (nn : 0 ≤ α) (good : ¬ Resonant (z^20) (z^120) α)
    (approx : ∀ n : ℕ, n ≤ 2*z^250 →
      |X n-(w-n*α)| ≤ 1/(z:ℝ)^16) :
    Translates z (z^250) (4/(z:ℝ)^16) X := by
  have zp : 0 < z := by omega
  intro a b ap az bp bz i _
  obtain ⟨s,u,da,db,bound,err⟩ := shifts_of_nonresonant big nn good ap az bp bz i
  refine ⟨s,u,da,db,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have t : s*z^16 ≤ 4*z^250 := by
      have l := Nat.mul_le_mul_right (z^16) bound
      rw [← pow_add] at l
      exact l.trans ((Nat.pow_le_pow_right zp (by decide : 124+16 ≤ 250)).trans (by omega))
    exact_mod_cast t
  intro j hj
  have e := bound.trans (Nat.pow_le_pow_right zp (by decide : 124 ≤ 250))
  rw [mem_range] at hj
  have h := abs_le.mp (approx (s+j) (by omega))
  have h' := abs_le.mp (approx j (by omega))
  have t := abs_le.mp err
  rw [Nat.cast_add] at h
  rw [abs_le]
  simp only [div_eq_mul_inv,one_mul] at h h' t ⊢
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2,t.1,t.2]

end Erdos470.Upper

/-! ## The reciprocal curve and its tangent on a short block -/

namespace Erdos470.Upper
open Local470.Rotation Finset

/-- Assumptions shared by all blocks at one quotient. -/
structure Scale (z M L : ℕ) : Prop where
  big : 8 ≤ z
  size : z^1000 ≤ M
  small : L ≤ z^8

variable {z M L r p q b : ℕ}

noncomputable def num (M L : ℕ) : ℝ := ((M:ℝ)-L)*M
noncomputable def slope (M L r : ℕ) : ℝ := num M L/(r:ℝ)^2
noncomputable def curve (M L r : ℕ) : ℝ := (M:ℝ)-L-1+num M L/r

lemma Scale.bounds (a : Scale z M L) : 0 < M ∧ 2*L < M ∧ z ≤ M := by
  have t := a.big
  have zp : 0 < z := by omega
  have lo : z^9 ≤ M := (Nat.pow_le_pow_right zp (by decide : 9 ≤ 1000)).trans a.size
  have u := Nat.mul_le_mul t a.small
  have v := Nat.pow_le_pow_right zp (by decide : 1 ≤ 9)
  have w : 0 < z^8 := by positivity
  have step := Nat.mul_le_mul_right (z^8) t
  rw [pow_one] at v
  rw [pow_succ' z 8] at lo v
  omega

lemma Scale.num_bounds (a : Scale z M L) :
    (M:ℝ)^2 ≤ 2*num M L ∧ num M L ≤ (M:ℝ)^2 ∧ 0 < num M L := by
  obtain ⟨mp,lt,_⟩ := a.bounds
  have h : 2*(L:ℝ) < M := by exact_mod_cast lt
  have m : (0:ℝ) < M := by positivity
  have g : (0:ℝ) ≤ L := by positivity
  unfold num
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

lemma Scale.curve_pos (a : Scale z M L) (r : ℕ) : 0 ≤ curve M L r := by
  have h : (L:ℝ)+1 ≤ M := by
    have := a.bounds.2.1
    exact_mod_cast (show L+1 ≤ M by omega)
  exact add_nonneg (by linarith) (div_nonneg a.num_bounds.2.2.le (by positivity))

lemma Scale.slope_bounds (a : Scale z M L) (rp : 0 < r) (rangeR : M ≤ 3*z*r) :
    0 < slope M L r ∧ slope M L r ≤ 9*(z:ℝ)^2 := by
  have h : (M:ℝ) ≤ 3*z*r := by exact_mod_cast rangeR
  unfold slope
  refine ⟨div_pos a.num_bounds.2.2 (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact a.num_bounds.2.1.trans ((pow_le_pow_left₀ (by positivity) h 2).trans_eq (by ring))

lemma Scale.floor (a : Scale z M L) (e : Entry M p q r L b) :
    ⌊curve M L r⌋₊+1 = q := by
  have rp : (0:ℝ)<r := by exact_mod_cast e.pos
  have eq : (M:ℝ)*p = r*q+L*p+b := by exact_mod_cast e.eq
  have gap : (p:ℝ) = M+r := by exact_mod_cast e.gap
  have br : (b:ℝ) < r := by exact_mod_cast e.br
  have qp := e.prime'.pos
  have g : curve M L r = ((q:ℝ)-1)+(b:ℝ)/r := by
    unfold curve num
    rw [gap] at eq
    field_simp
    linarith
  have t : (0:ℝ) ≤ (b:ℝ)/r := by positivity
  have small : (b:ℝ)/r < 1 := (div_lt_one rp).mpr br
  have u : (⌊curve M L r⌋₊:ℝ) ≤ curve M L r := Nat.floor_le (a.curve_pos _)
  have v := Nat.lt_floor_add_one (curve M L r)
  have lo : ⌊curve M L r⌋₊ < q := by exact_mod_cast (show (⌊curve M L r⌋₊:ℝ) < q by linarith)
  have hi : q < ⌊curve M L r⌋₊+2 := by
    exact_mod_cast (show (q:ℝ) < ⌊curve M L r⌋₊+2 by linarith)
  omega

lemma Scale.tangent (a : Scale z M L) (rp : 0 < r) (rangeR : M ≤ 3*z*r)
    (n : ℕ) (hn : n ≤ 2*z^250) :
    |curve M L (r+n) - (curve M L r - n*slope M L r)| ≤ 1/(z:ℝ)^16 := by
  have big := a.big
  have zp : 0 < z := by omega
  have pos : (0:ℝ) < r := by positivity
  have t : 36*z^518 ≤ r := by
    apply le_of_mul_le_mul_left _ (show 0 < 3*z by positivity)
    calc
      _ = 108*z^519 := by ring
      _ ≤ z^3*z^519 := by
        have h : 108 ≤ z^3 := (by decide : 108 ≤ 8^3).trans (Nat.pow_le_pow_left big _)
        exact Nat.mul_le_mul_right _ h
      _ ≤ z^1000 := by rw [← pow_add]; exact Nat.pow_le_pow_right zp (by decide)
      _ ≤ _ := a.size.trans rangeR
  have e : curve M L (r+n) - (curve M L r - n*slope M L r) =
      slope M L r * (n:ℝ)^2/((r:ℝ)+n) := by
    unfold curve slope
    rw [Nat.cast_add]
    field_simp
    ring
  obtain ⟨sp,ub⟩ := a.slope_bounds rp rangeR
  rw [e,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : (n:ℝ) ≤ 2*(z:ℝ)^250 := by exact_mod_cast hn
  calc
    _ ≤ 9*(z:ℝ)^2*(2*(z:ℝ)^250)^2*(z:ℝ)^16 := by gcongr
    _ = 36*(z:ℝ)^518 := by ring
    _ ≤ (r:ℝ) := by exact_mod_cast t
    _ ≤ _ := by simp

/-- Count a block starting at a nonresonant gap. -/
lemma Scale.block {m : ℕ} (a : Scale z M L) (defz : z = 8^m) (large : 8 ≤ m)
    (rp : 0 < r) (rangeR : M ≤ 3*z*r)
    (good : ¬ Resonant (z^20) (z^120) (slope M L r))
    {S : Finset (ℕ × ℕ)}
    (ok : ∀ x ∈ S, ∃ d b, Entry M x.1 x.2 d L b ∧ r ≤ d ∧ d < r+z^250) :
    (S.card:ℝ) ≤ 896*((z^250:ℕ):ℝ)/(m:ℝ)^2 := by
  let X (i : ℕ) := curve M L (r+i)
  have shifts : Translates z (z^250) (4/(z:ℝ)^16) X :=
    translates_of_linear a.big (a.slope_bounds rp rangeR).1.le good (a.tangent rp rangeR)
  let T := S.image (fun x => x.1-(M+r))
  have card : S.card ≤ T.card := by
    apply unique_label _ (fun x i => ∃ b, Entry M x.1 x.2 (r+i) L b)
    · intro x hx
      obtain ⟨d,b,h,lo,_⟩ := ok x hx
      have := h.gap
      exact ⟨x.1-(M+r),mem_image.mpr ⟨x,hx,rfl⟩,b,by
        rw [show r+(x.1-(M+r)) = d by omega]
        exact h⟩
    rintro i _ ⟨p,q⟩ ⟨p',q'⟩ ⟨b,h⟩ ⟨b',h'⟩
    have e : p = p' := h.gap.trans h'.gap.symm
    subst p'
    exact Prod.ext rfl (h.unique h')
  have zp := a.big
  have z8 : (8:ℝ) ≤ z := by exact_mod_cast zp
  have zpos : (0:ℝ) < z := by linarith
  apply (Nat.cast_le.mpr card).trans
  apply joint_count defz large shifts (fun _ => a.curve_pos _) (by positivity) (M+r)
    (Nat.pow_le_pow_right (by omega) (by decide))
  · rw [← mul_div_assoc,div_le_one (by positivity),show (z:ℝ)^16 = z^4*z^12 by ring]
    exact mul_le_mul_of_nonneg_left ((show (4:ℝ) ≤ z by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))) (by positivity)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨d,b,h,lo,up⟩ := ok x hx
  have gap := h.gap
  have mp := a.bounds.2.2
  have dp := h.pos
  have gt := h.lt
  unfold X
  rw [show M+r+(x.1-(M+r)) = x.1 by omega,show r+(x.1-(M+r)) = d by omega,a.floor h,
    h.prime.minFac_eq,h.prime'.minFac_eq]
  exact ⟨by omega,by omega,by omega⟩

end Erdos470.Upper

#print axioms Erdos470.Upper.Scale.block

/-! ## The exceptional slopes are sparse by monotonicity -/

namespace Erdos470.Upper
open Local470.Rotation Finset

variable {z M L w n r t : ℕ}

lemma slope_width_aux {A B δ R T H : ℝ} (rp : 0 < R) (rt : R ≤ T)
    (th : T ≤ H) (low : 1 ≤ 2*B) (eq : A*R^2 = B*T^2) (near : A-B ≤ 2*δ)
    (dp : 0 ≤ δ) : T ≤ R+4*H*δ := by
  have cmp : B*T ≤ A*R := by
    apply le_of_mul_le_mul_right _ rp
    rw [mul_assoc A,← sq,eq,sq,← mul_assoc B]
    have : 0 ≤ B := by linarith
    have : 0 < T := rp.trans_le rt
    exact mul_le_mul_of_nonneg_left rt (by positivity)
  have f := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr rt)
  have g := mul_le_mul_of_nonneg_right near rp.le
  have h := mul_le_mul_of_nonneg_right (rt.trans th) dp
  linarith

lemma Scale.slope_width (a : Scale z M L) (wp : 0 < w) (rp : 0 < r)
    (rt : r ≤ t) (tm : t < M)
    (x : |(w:ℝ)*slope M L r-n| ≤ 1/(((z^120:ℕ):ℝ)+1))
    (y : |(w:ℝ)*slope M L t-n| ≤ 1/(((z^120:ℕ):ℝ)+1)) :
    (t:ℝ) ≤ r+4*M*(1/(z:ℝ)^120) := by
  have tp := rp.trans_le rt
  have tq : (t:ℝ)^2 ≤ M^2 := by gcongr
  have low : 1 ≤ 2*slope M L t := by
    rw [slope,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact tq.trans a.num_bounds.1
  apply slope_width_aux (A:=(w:ℝ)*slope M L r) (B:=(w:ℝ)*slope M L t)
    (by positivity) (by exact_mod_cast rt) (by exact_mod_cast tm.le)
  · have u : (1:ℝ) ≤ w := by exact_mod_cast wp
    exact low.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by linarith : 0 ≤ slope M L t) u) (by norm_num))
  · unfold slope
    field_simp
  · have zp := a.big
    have d : 1/(((z^120:ℕ):ℝ)+1) ≤ 1/(z:ℝ)^120 :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; simp)
    linarith only [(abs_le.mp x).2,(abs_le.mp y).1,d]
  · positivity

def Bad (z M L : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ r b, Entry M x.1 x.2 r L b ∧ M ≤ 3*z*r ∧ Resonant (z^20) (z^120) (slope M L r)

lemma Scale.exception_fibre {S : Finset (ℕ × ℕ)} (a : Scale z M L) (wp : 0 < w)
    (ok : ∀ x ∈ S, ∃ r b, Entry M x.1 x.2 r L b ∧
      |(w:ℝ)*slope M L r-n| ≤ 1/(((z^120:ℕ):ℝ)+1)) :
    (S.card:ℝ) ≤ 5*M/(z:ℝ)^120 := by
  have big := a.big
  have zp : 0 < z := by omega
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx,low⟩ := S.exists_min_image Prod.fst ne
    obtain ⟨r,b,h,near⟩ := ok x hx
    let D := 4*(M:ℝ)*(1/(z:ℝ)^120)
    have c : S.card ≤ (Icc r (r+⌊D⌋₊)).card := by
      apply unique_label _ (fun y t => ∃ c, Entry M y.1 y.2 t L c)
      · intro y hy
        obtain ⟨t,c,g,near'⟩ := ok y hy
        have le := low y hy
        rw [h.gap,g.gap] at le
        have rt := Nat.le_of_add_le_add_left le
        have e := a.slope_width wp h.pos rt g.small near near'
        have u : t-r ≤ ⌊D⌋₊ := by
          apply Nat.le_floor
          rw [Nat.cast_sub rt]
          unfold D
          linarith only [e]
        exact ⟨t,mem_Icc.mpr ⟨rt,by omega⟩,c,g⟩
      rintro t _ ⟨p,q⟩ ⟨p',q'⟩ ⟨b,h⟩ ⟨b',h'⟩
      have e : p = p' := h.gap.trans h'.gap.symm
      subst p'
      exact Prod.ext rfl (h.unique h')
    rw [Nat.card_Icc,show r+⌊D⌋₊+1-r = ⌊D⌋₊+1 by omega] at c
    have u : (1:ℝ) ≤ M/(z:ℝ)^120 := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (Nat.pow_le_pow_right zp (by decide : 120 ≤ 1000)).trans a.size
    apply (Nat.cast_le.mpr c).trans
    rw [Nat.cast_add,Nat.cast_one]
    apply (add_le_add (Nat.floor_le (show 0 ≤ D by unfold D; positivity)) u).trans_eq
    unfold D
    ring
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    positivity

lemma Scale.exception_count {m N : ℕ} {S : Finset (ℕ × ℕ)} (a : Scale z M L)
    (defz : z = 8^m) (large : 8 ≤ m) (len : M ≤ z^12*N)
    (ok : ∀ x ∈ S, Bad z M L x) :
    (S.card:ℝ) ≤ 5*N/(m:ℝ)^2 := by
  have big := a.big
  have zp : 0 < z := by omega
  have z8 : (8:ℝ) ≤ z := by exact_mod_cast big
  have mp : 0 < m := by omega
  let R (x : ℕ × ℕ) (w n : ℕ) := ∃ r b, Entry M x.1 x.2 r L b ∧
    |(w:ℝ)*slope M L r-n| ≤ 1/(((z^120:ℕ):ℝ)+1)
  have cover (x : ℕ × ℕ) (hx : x ∈ S) : ∃ w ∈ Icc 1 (z^20), ∃ n ∈ range (z^25), R x w n := by
    obtain ⟨r,b,h,d,w,wp,wu,n,e⟩ := ok x hx
    have sn := (a.slope_bounds h.pos d).2
    have wn : (w:ℝ) ≤ (z:ℝ)^20 := by exact_mod_cast wu
    have q : (w:ℝ)*slope M L r ≤ 9*(z:ℝ)^22 := by
      rw [show 9*(z:ℝ)^22 = z^20*(9*(z:ℝ)^2) by ring]
      exact (mul_le_mul_of_nonneg_left sn (by positivity)).trans
        (mul_le_mul_of_nonneg_right wn (by positivity))
    have err : 1/(((z^120:ℕ):ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
    have h1 : (1:ℝ) ≤ (z:ℝ)^22 := one_le_pow₀ (by linarith)
    have h2 : (11:ℝ) ≤ (z:ℝ)^3 :=
      (by norm_num : (11:ℝ) ≤ 8^3).trans (pow_le_pow_left₀ (by norm_num) z8 _)
    have bound : (n:ℝ) < (z:ℝ)^25 := by
      have g := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (z:ℝ)^22 by positivity)
      rw [show 25=3+22 by decide,pow_add]
      linarith only [q,err,(abs_le.mp e).1,h1,g]
    exact ⟨w,mem_Icc.mpr ⟨wp,wu⟩,n,mem_range.mpr (by exact_mod_cast bound),r,b,h,e⟩
  have mz : m ≤ z := by
    rw [defz]
    exact (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.pow_le_pow_left (by decide) _)
  have le : (M:ℝ) ≤ (z:ℝ)^12*N := by exact_mod_cast len
  have mm : (m:ℝ)^2 ≤ (z:ℝ)^63 := by
    exact_mod_cast (Nat.pow_le_pow_left mz 2).trans (Nat.pow_le_pow_right zp (by decide : 2 ≤ 63))
  calc
    _ ≤ ∑ _w ∈ Icc 1 (z^20), ∑ _n ∈ range (z^25), 5*M/(z:ℝ)^120 := by
      apply by_labels _ (fun x w => ∃ n ∈ range (z^25), R x w n) _ cover
      intro w hw A hA
      apply by_labels _ (fun x n => R x w n) _ hA
      exact fun _ _ _ t => a.exception_fibre (mem_Icc.mp hw).1 t
    _ = (z:ℝ)^20*(z^25*(5*M/(z:ℝ)^120)) := by
      rw [sum_const,sum_const,card_range,Nat.card_Icc,Nat.add_sub_cancel]
      simp only [nsmul_eq_mul,Nat.cast_pow]
    _ ≤ (z:ℝ)^20*(z^25*(5*(z^12*N)/(z:ℝ)^120)) := by gcongr
    _ = 5*N/(z:ℝ)^63 := by field_simp
    _ ≤ _ := by gcongr

end Erdos470.Upper

#print axioms Erdos470.Upper.Scale.exception_count
