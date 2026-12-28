# Verifying the proof

Lean 4.37.0-rc1 compiled the twelve unconditional theorems in
[Erdos470Paper1Answer.lean](Erdos470Paper1Answer.lean). Each axiom report lists
only `propext`, `Classical.choice` and `Quot.sound`. The independent kernel
con-ron accepted an export of the complete proof, including the community GRH
proof, and confirmed that the Answer proves the twelve statements of the
Challenge. A replay of the complete export in Lean’s own kernel and a
Comparator verdict have not been obtained.

## Build from source

Use Elan to select the version in [lean-toolchain](lean-toolchain).
Start in a fresh checkout and keep the dependency revisions in
[lake-manifest.json](lake-manifest.json).

```sh
lake build Erdos470Paper1Challenge
lake build Erdos470Paper1Answer
lake build --no-build Erdos470Paper1Challenge Erdos470Paper1Answer
git diff --exit-code HEAD -- lake-manifest.json
```

[The Challenge](Erdos470Paper1Challenge.lean) imports only Mathlib. Its twelve
`sorry` warnings correspond to the statements supplied to Comparator.
[The Answer](Erdos470Paper1Answer.lean) declares the same definitions and names
in a separate import graph and proves them from the
[development](PAPER1.md).

The local build used cached dependencies. For faster builds, the pinned
[community GRH project](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/CACHE.md)
documents its prebuilt artifacts. Cache integrity checks establish which
files were downloaded. Independent verification requires checking the proofs.

## Replay the complete proof

[The replay script](scripts/replay-paper1.sh) exports the twelve theorems with
everything they depend on and checks the export in Lean’s kernel.

```sh
bash scripts/replay-paper1.sh ../paper1.ndjson
con-ron --verified --jobs=2 ../paper1.ndjson
```

The export has 4,580,850,265 bytes. Its SHA-256 digest is
`2f80ec15c6af2f5c8c4098be5b300ca004444bb89c8ddad5300418321e02f66b`.
Con-ron accepted it in its compare mode, together with an export of the
Challenge.

```sh
con-ron --verified --jobs=2 --compare challenge.ndjson ../paper1.ndjson
```

It accepted 233,421 declarations of the Answer and matched all twelve
theorems of the Challenge. The peak memory was 3.7 GiB and the run took six
minutes on a machine with four cores.

The [first version of the proof](https://github.com/damred/erdos-470-ii/blob/d44132d85ca1766f16fc1c6f79f6800db889d630/VERIFICATION.md)
uses the same dependency revisions. Lean’s kernel accepted its complete export,
which contains the community GRH proof. The 2,343 theorems and definitions that
are new or changed here were checked one at a time in Lean’s kernel with all
definitions visible. The replay of the present export as a whole takes about an
hour and remains to be done.

Use the con-ron from Lean 4.37.0-rc2, which is the version the Palomar verifier
selects for this toolchain. The one bundled with Lean 4.37.0-rc1 used far more
memory on a similar export. If Lean reports a memory mapping limit during the
export, raise `vm.max_map_count`.

The upper bounds `critical_upper` and `interval_bound` do not depend on the GRH
proof. The other statements do.

## Choice of dependency revisions

A replay checks every proof with all definitions visible, which compilation of
Lean modules does not. Later revisions of the community GRH project import
Tau Ceti lemmas that Lean’s kernel did not finish checking in our tests. The
revision pinned here imports none of them.

## Compare the statements and proofs

Use a separate fresh checkout on Linux with Bubblewrap enabled.
Run Comparator before any other Lake command in that checkout.

```sh
test ! -e .lake || exit 1
lake comparator --config comparator-paper1.json --json > ../paper1-comparator.json
status=$?
git diff --exit-code HEAD -- lake-manifest.json || exit 1
exit "$status"
```

[comparator-paper1.json](comparator-paper1.json) lists the twelve declarations
and the permitted axioms. The [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
also runs con-ron separately.
