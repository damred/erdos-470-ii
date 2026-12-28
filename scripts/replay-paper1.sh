#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Export the twelve compared theorems with everything they depend on, including the
# community GRH proof, and replay the export in Lean's kernel. Run from the repository
# root after `lake build Erdos470Paper1Answer`. Usage: replay-paper1.sh EXPORT.ndjson
# The export needs about 5 GB of disk. See VERIFICATION.md for con-ron and memory use.
set -euo pipefail
export_file=${1:?usage: replay-paper1.sh EXPORT.ndjson}
mapfile -t theorems < <(python3 -c '
import json
print(*json.load(open("comparator-paper1.json"))["theorem_names"], sep="\n")')
# Comparator also asks for the constants that Lean's kernel treats specially.
names=(Quot Quot.mk Quot.lift Quot.ind "${theorems[@]}"
  propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
  Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam)
lake env leanexport Erdos470Paper1Answer -- "${names[@]}" > "$export_file"
wc -c "$export_file"
sha256sum "$export_file"
lake env leanchecker --from-export "$export_file"
