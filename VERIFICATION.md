# Verifying the proof

Lean 4.37.0-rc1 compiled the three unconditional theorems in
[Erdos470Answer.lean](Erdos470Answer.lean). Each axiom report lists only
`propext`, `Classical.choice` and `Quot.sound`. Lean’s kernel, con-ron and
NanoDa each accepted an export of the complete proof, including the community
GRH proof. A sandboxed Comparator verdict has not been obtained.

Every Lean source file is identical to the
[Lean 4.37.0 snapshot of 21 December 2026](https://github.com/damred/erdos-470-ii/tree/d69180aa35b0d1239edfb3138db4a35240f3e6f0).
See [the dependency revisions](#choice-of-dependency-revisions) for what changed.

## Build from source

Use Elan to select the version in [lean-toolchain](lean-toolchain).
Start in a fresh checkout and keep the dependency revisions in
[lake-manifest.json](lake-manifest.json).

```sh
lake build Erdos470Challenge
lake build Erdos470Answer
lake build --no-build Erdos470Challenge Erdos470Answer
git diff --exit-code HEAD -- lake-manifest.json
```

[The Challenge](Erdos470Challenge.lean) imports only Mathlib. Its three
`sorry` warnings correspond to the statements supplied to Comparator.
The Answer declares the same names in a separate import graph and prints
the axioms of `Erdos470.Palomar.all_exponents`,
`Erdos470.Palomar.erdos_470_ii` and `Erdos470.Palomar.melfi_1`.

The local build used cached dependencies. For faster builds, the pinned
[community GRH project](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/CACHE.md)
documents its prebuilt artifacts. Cache integrity checks establish which
files were downloaded. Independent verification requires checking the proofs.

## Replay the complete proof

The following export contains all three theorems and everything they depend on.

```sh
lake env leanexport Erdos470Answer -- Erdos470.Palomar.all_exponents Erdos470.Palomar.erdos_470_ii Erdos470.Palomar.melfi_1 > ../complete.ndjson
leanchecker --from-export ../complete.ndjson
con-ron --verified --jobs=2 ../complete.ndjson
```

The export has 4,551,170,657 bytes. Its SHA-256 digest is
`e1f2ee589f77ac255ff7f71b01690edf26f108e50f6b3d390fb0e3c1a8315481`.
These results come from a machine with four cores.

| Checker | Result | Peak memory | Time |
| --- | --- | --- | --- |
| `leanchecker` from Lean 4.37.0-rc1 | accepted | 6.2 GiB | 52 min |
| `con-ron --verified --jobs=2` from Lean 4.37.0-rc2 | accepted 232,487 declarations | 3.7 GiB | 5 min |
| `nanoda_bin` from Lean 4.37.0-rc1, 4 threads | accepted | 6.5 GiB | 11 min |

Use the con-ron from Lean 4.37.0-rc2, which is the version the Palomar verifier
selects for this toolchain. The one bundled with Lean 4.37.0-rc1 was stopped
after exceeding 12 GiB on the same export. If Lean reports a memory mapping
limit during the export, raise `vm.max_map_count`.

## Choice of dependency revisions

The [21 December snapshot](https://github.com/damred/erdos-470-ii/tree/d69180aa35b0d1239edfb3138db4a35240f3e6f0)
compiles with Lean 4.37.0, but its
[Palomar run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52150329196)
ran out of memory during comparison. A replay checks every proof with all
definitions visible, which compilation of Lean modules does not. Later revisions
of the community GRH project import more of Tau Ceti. In a test with the Lean
4.38.0-rc2 revisions, four Tau Ceti lemmas exceeded their time or memory limits
in Lean’s kernel. The revisions pinned by the snapshot import the same four
modules. That snapshot was not replayed separately.

The GRH revision pinned here imports none of those modules and includes earlier
upstream fixes for replay. It proves the same nonvanishing theorem.

## Replay the reduction

[Erdos470GRH.lean](Erdos470GRH.lean) proves infinitude and the family
theorem assuming `DirichletLNonvanishingRightOfHalf`.
[Erdos470Solution.lean](Erdos470Solution.lean) discharges this premise
using the community proof. The following export stops at the premise.

```sh
lake env leanexport Erdos470GRH -- Local470.Analytic.erdos_470_ii Local470.Analytic.family > ../conditional.ndjson
leanchecker --from-export ../conditional.ndjson
con-ron --verified ../conditional.ndjson
```

Lean’s kernel accepted this export. In verified mode, con-ron accepted
71,076 declarations. The SHA-256 digest of the exported file was
`3c47dc6cac6da27ac5db4a8c0c5f3543a2138c6a89973778c3777e1bc158e52d`.

## Compare the statements and proofs

Use a separate fresh checkout on Linux with Bubblewrap enabled.
Run Comparator before any other Lake command in that checkout.

```sh
test ! -e .lake || exit 1
lake comparator --config comparator.json --json > ../erdos470-comparator.json
status=$?
git diff --exit-code HEAD -- lake-manifest.json || exit 1
exit "$status"
```

[comparator.json](comparator.json) lists the three declarations and the
permitted axioms. The [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
also runs con-ron separately.
