#!/usr/bin/env bash
# Explicit opt-in source build; no private cache. Requires git, bash, elan.
# CHECK470_WORK chooses where the dependencies are stored.
# LEAN_NUM_THREADS controls Lake's parallelism during a source build.
# This wrapper has not yet been run end-to-end in the standalone repository.
set -euo pipefail

src=$(cd "$(dirname "$0")" && pwd)
case "$*" in
  --from-source) target=Main ;;
  --bridge) target=Statements ;;
  ''|-h|--help)
    printf '%s\n' "Usage: $0 --from-source | --bridge" "Both modes perform potentially expensive downloads and builds. Nothing runs without an explicit mode."
    exit 0 ;;
  *) echo "usage: $0 --from-source | --bridge" >&2; exit 2 ;;
esac
grh=72fead102f663d5c7a407964a13dc0cf9d977207
chowla=eb022d3b81880c295389e55757edebb56e03eb8d
mathlib=56a005855ea17e0b0958f73ec801ae140b0a1679

compile() {
  local root=$1 mod=$2 file=${2//.//}
  echo "Checking $mod"
  mkdir -p "$(dirname "$obj/$file.olean")"
  lean -j2 -R "$root" -o "$obj/$file.olean" "$root/$file.lean" 2>&1 | tee "$obj/$file.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$obj/$file.log"; then exit 1; fi
}
check_axioms() {
  grep -Fx "'$2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$obj/Erdos470$1.log"
}

if [[ -n ${CHECK470_WORK:-} ]]; then
  mkdir -p "$CHECK470_WORK"
  work=$(cd "$CHECK470_WORK" && pwd)
else
  work=$(mktemp -d)
  trap 'rm -rf -- "$work"' EXIT
fi
echo "Build directory $work"
checkout() {
  local repo=$1 rev=$2 dir=$3
  if [[ ! -e "$dir" ]]; then
    git init -q "$dir"
    git -C "$dir" fetch --no-tags --depth=1 "https://github.com/$repo.git" "$rev"
    git -C "$dir" checkout --detach FETCH_HEAD
  fi
  test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
  git -C "$dir" diff --exit-code HEAD --
}
checkout lsernau/grh-lean "$grh" "$work/grh-$grh"
if [[ $target == Statements || $target == Main ]]; then
  checkout Vlado-V/ordinary-chowla "$chowla" "$work/chowla-$chowla"
fi
cd "$work/grh-$grh/grh-compact"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$mathlib"
lake build "+$target"
obj=$(mktemp -d "$work/check.XXXXXXXX")
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$obj:$deps"
lean --version

# Only the explicit formula, orthogonality and the twisted prime sum
# are needed from ordinary-chowla. Both projects pin the same Mathlib.
for name in Defs HolLog PerronKernel Kernel ContourShift VerticalBound EntireL \
            Sandwich LogDeriv Perron Growth Orthogonality MainTerm LowerBound \
            Engine Nonvanishing Zeta; do
  compile "$work/chowla-$chowla" "ErdosGRH.Bridge.$name"
done
for name in PartialSummation Uniform Primitive Pole Regular TwistedEngine PrimeSum; do
  compile "$work/chowla-$chowla" "Chowla.PrimeTwist.$name"
done
modules=(Local Quadrature Smooth Shifts Bilinear Linear Sieve Rough Energy \
         Transfer Modes Arcs Quadratic Mellin Bounds Character GRH)
if [[ $target == Main ]]; then modules+=(Solution Melfi); fi
for name in "${modules[@]}"; do compile "$src" "Erdos470$name"; done

check_axioms GRH Local470.Analytic.erdos_470_ii
check_axioms GRH Local470.Analytic.family
if [[ $target == Main ]]; then
  check_axioms Solution Erdos470.erdos_470.parts.ii
  check_axioms Solution Erdos470.primitiveWeird_family
  check_axioms Solution Erdos470.primitiveWeird_all_exponents
  check_axioms Melfi Erdos470.melfi_conjecture_1
fi
for name in "${modules[@]}"; do leanchecker --verbose "Erdos470$name"; done

# Verify the precise public statements in a fresh Lean process using these built imports.
if [[ $target == Main ]]; then
  lean -j2 --stdin <<'LEAN' | tee "$obj/checked.log"
import Erdos470Melfi
open Filter
-- Fully expanded statement. The exponent is arbitrary beyond one threshold.
example : ∃ K : ℕ, ∀ k ≥ K, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
    (2^k*p*q).Weird ∧ ∀ d ∈ (2^k*p*q).properDivisors, ¬d.Weird :=
  eventually_atTop.1 Erdos470.primitiveWeird_all_exponents
example : Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird} :=
  Erdos470.erdos_470.parts.ii
example : ∀ᶠ n : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
    Erdos470.PrimitiveWeird (2^(3*n^10)*p*q) :=
  Erdos470.primitiveWeird_family
example : Set.Infinite {m : ℕ | (m.Weird ∧ ∀ d ∈ m.properDivisors, ¬d.Weird) ∧
    ∃ k p q : ℕ, 0 < k ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ m = 2^k * p * q} :=
  Erdos470.melfi_conjecture_1
#check Erdos470.primitiveWeird_all_exponents
#print axioms Erdos470.primitiveWeird_all_exponents
#print axioms Erdos470.melfi_conjecture_1
#print axioms Erdos470.erdos_470.parts.ii
#print axioms Erdos470.primitiveWeird_family
LEAN
  for theorem in erdos_470.parts.ii primitiveWeird_family primitiveWeird_all_exponents melfi_conjecture_1; do
    grep -Fx "'Erdos470.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$obj/checked.log"
  done
fi
