/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Erdos470Melfi

/-! # Proofs of the three statements in Erdos470Challenge -/

public section
namespace Erdos470.Palomar

theorem all_exponents :
    ∃ K : ℕ, ∀ k ≥ K, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      (2^k*p*q).Weird ∧ ∀ d ∈ (2^k*p*q).properDivisors, ¬d.Weird :=
  Filter.eventually_atTop.1 Erdos470.primitiveWeird_all_exponents

theorem erdos_470_ii :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  Erdos470.erdos_470.parts.ii

theorem melfi_1 :
    Set.Infinite {m : ℕ | (m.Weird ∧ ∀ d ∈ m.properDivisors, ¬d.Weird) ∧
      ∃ k p q : ℕ, 0 < k ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k * p * q} :=
  Erdos470.melfi_conjecture_1

end Erdos470.Palomar

#print axioms Erdos470.Palomar.all_exponents
#print axioms Erdos470.Palomar.erdos_470_ii
#print axioms Erdos470.Palomar.melfi_1
