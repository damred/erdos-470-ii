/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.FactorisationProperties

/-!
# Primitive weird numbers

A natural number is weird if its proper divisors sum to more than the number
but no subset of them sums to it. It is primitive weird if it is weird and
none of its proper divisors is weird. The statements use Mathlib's
`Nat.Weird` and spell out the condition on proper divisors.

The first result holds for every sufficiently large exponent. The other
two statements count distinct integers, regardless of the number of ways
that an integer might be represented.
-/

public section
namespace Erdos470.Palomar

/-- One threshold works for every larger exponent. The primes may depend on the exponent. -/
theorem all_exponents :
    ∃ K : ℕ, ∀ k ≥ K, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      (2^k*p*q).Weird ∧ ∀ d ∈ (2^k*p*q).properDivisors, ¬d.Weird :=
  by sorry

/-- Erdős 470(ii). The set of primitive weird natural numbers is infinite. -/
theorem erdos_470_ii :
    Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  by sorry

/-- Melfi’s first conjecture. Infinitely many distinct primitive weird numbers have a
positive power of two and two distinct odd primes as their full factorization. -/
theorem melfi_1 :
    Set.Infinite {m : ℕ | (m.Weird ∧ ∀ d ∈ m.properDivisors, ¬d.Weird) ∧
      ∃ k p q : ℕ, 0 < k ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k * p * q} :=
  by sorry

end Erdos470.Palomar
