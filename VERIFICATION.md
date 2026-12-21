# Verifying the proof

Lean 4.37.0 compiled the three unconditional theorems in
[Erdos470Answer.lean](Erdos470Answer.lean). Each axiom report lists only
`propext`, `Classical.choice` and `Quot.sound`. Independent replay covered
the reduction to Dirichlet nonvanishing. Full replay including the community
GRH proof and a sandboxed Comparator verdict have not been obtained.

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
[community GRH project](https://github.com/leanprover-community/riemann-hypothesis/blob/e4c51f63647fd340b15d335fee469aa5e59cf9f3/CACHE.md)
documents its prebuilt artifacts. Cache integrity checks establish which
files were downloaded. Independent verification requires checking the proofs.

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
71,268 declarations. The SHA-256 digest of the exported file was
`7de861230ce485fc119bd7bf9ef09fbeafa6bd671c5c8872bbfc3930b70cd64d`.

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
permitted axioms. The [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/3b141ab0924673aa660985e7c1b3ac51442e5663)
also runs con-ron separately.
