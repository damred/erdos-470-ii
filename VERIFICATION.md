# Verifying the proof

This record covers the Lean sources and dependency revisions at `df055aa04f5f`.
The accompanying manuscript describes the mathematical scope of the checks
in [Formal verification, pp. 23–24](paper/Primitive-Weird-Numbers.pdf).

Lean 4.37.0-rc1 compiled the twelve unconditional theorems in
[Erdos470Paper1Answer.lean](Erdos470Paper1Answer.lean). Each axiom report lists
only `propext`, `Classical.choice` and `Quot.sound`. The complete Answer export
includes the community proof of Dirichlet nonvanishing.

The following checks ran locally on a four-core machine. Comparator read
the two exports without its sandbox. It matched all twelve statements,
checked the permitted axioms and replayed the complete Answer in Lean’s
kernel. The Comparator figures include that replay. Palomar’s sandboxed
workflow is a separate check.

| Checker | Result | Peak memory | Time |
| --- | --- | --- | --- |
| Comparator (4.37.0-rc1) | Accepted all twelve statements and the complete proof | 10.9 GiB | 52 min |
| con-ron (4.37.0-rc2, two jobs) | Accepted 233,421 declarations and matched all twelve statements | 3.7 GiB | 6 min |
| NanoDa (4.37.0-rc1, four threads, advisory) | Accepted the complete Answer export | 6.3 GiB | 11 min |

Of the twelve results in the [Challenge](Erdos470Paper1Challenge.lean),
`critical_upper` and `interval_bound` are independent of Dirichlet nonvanishing.
The other ten use the proof supplied by the community GRH project.

## Build from source

Use Elan to select the version in [lean-toolchain](lean-toolchain).
Keep the dependency revisions in [lake-manifest.json](lake-manifest.json).
For [sandboxed Comparator](#compare-the-statements-and-proofs), use a separate fresh
checkout. The following instructions are for the local build and export.
Run them from the repository root.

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

## Compare the two exports with con-ron

After building both modules, export the Challenge and Answer separately.
Both exports must select the same declarations, in the same order. The
[Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/verify_submission.py#L6289-L6300)
uses the quotient constants, the configured theorems, the permitted axioms
and the [primitives for this toolchain](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/tests/fixtures/primitive-targets/v4.37.0-rc1.txt).
There are no additional `definition_names` in [our configuration](comparator-paper1.json).

Use Bash with Python 3 and put the `con-ron` executable from **Lean 4.37.0-rc2**
on the path, keeping Lean and Lake at **4.37.0-rc1**. This follows the
[verifier’s choice of kernel](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/README.md#L355-L365).
The rc1 executable used substantially more memory on a similar export.
Leave room for both exports in the parent directory. Use fresh output paths.

```bash
(
  set -euo pipefail
  set -o noclobber
  mapfile -t theorems < <(python3 -c '
import json
print(*json.load(open("comparator-paper1.json"))["theorem_names"], sep="\n")')
  test "${#theorems[@]}" -eq 12
  names=(Quot Quot.mk Quot.lift Quot.ind "${theorems[@]}"
    propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
    Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
    Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
    optParam autoParam semiOutParam outParam)
  lake env leanexport Erdos470Paper1Challenge -- "${names[@]}" > ../challenge.ndjson
  lake env leanexport Erdos470Paper1Answer -- "${names[@]}" > ../paper1.ndjson
  wc -c ../paper1.ndjson
  sha256sum ../paper1.ndjson
  con-ron --verified --jobs=2 --compare ../challenge.ndjson ../paper1.ndjson
)
```

The recorded Answer export contained 4,580,850,265 bytes. Its SHA-256 digest was
`2f80ec15c6af2f5c8c4098be5b300ca004444bb89c8ddad5300418321e02f66b`.

## Replay the complete proof

The following step is separate from the con-ron comparison. To replay the
Answer export above in Lean’s own kernel, use

```sh
lake env leanchecker --from-export ../paper1.ndjson
```

Alternatively, [the replay script](scripts/replay-paper1.sh) creates an Answer
export and starts the same Lean kernel check in one step. Choose a fresh
filename because the script writes directly to it.

```sh
bash scripts/replay-paper1.sh ../paper1-replay.ndjson
```

The [original development](https://github.com/damred/erdos-470-ii/blob/d44132d85ca1766f16fc1c6f79f6800db889d630/VERIFICATION.md)
uses the same dependency revisions. Lean’s kernel also checked the 2,343
new or changed declarations individually with all definitions visible.
If Lean encounters a memory mapping limit during export, check `vm.max_map_count`.

## Check the Answer with NanoDa

NanoDa is the advisory third checker. With `nanoda_bin` from Lean 4.37.0-rc1
on the path, the following example uses the [verifier’s NanoDa settings](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/scripts/verify_submission.py#L6123-L6158).
It reads the previously exported Answer and creates a temporary configuration.

```sh
python3 - <<'PYTHON'
import json
import subprocess
import tempfile
from pathlib import Path

answer = Path("../paper1.ndjson").resolve(strict=True)
config = json.loads(Path("comparator-paper1.json").read_text())
with tempfile.TemporaryDirectory() as folder:
    settings = Path(folder) / "nanoda.json"
    settings.write_text(json.dumps({
        "use_stdin": False,
        "export_file_path": str(answer),
        "permitted_axioms": config["permitted_axioms"],
        "unpermitted_axiom_hard_error": False,
        "num_threads": 4,
        "nat_extension": True,
        "string_extension": True,
    }))
    subprocess.run(["nanoda_bin", str(settings)], check=True)
PYTHON
```

## Choice of dependency revisions

A replay checks every proof with all definitions visible, which compilation of
Lean modules does not. Later revisions of the community GRH project import
Tau Ceti lemmas that Lean’s kernel did not finish checking in our tests. The
revision pinned here imports none of them.

## Compare the statements and proofs

For Paper I, the repository-relative Comparator configuration path is
[`comparator-paper1.json`](comparator-paper1.json). It selects all twelve
declarations and lists the permitted axioms.

In the [Palomar workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/README.md#L63-L82),
Comparator judges the Challenge and Answer exports together, enforces the axiom
policy and checks the Answer with Lean’s kernel. The workflow then runs con-ron
and the advisory NanoDa check separately.

To run Comparator locally with its sandbox, use a fresh checkout on Linux with Bubblewrap enabled.
Run Comparator before any other Lake command in that checkout.

```sh
test ! -e .lake || exit 1
lake comparator --config comparator-paper1.json --json > ../paper1-comparator.json
status=$?
git diff --exit-code HEAD -- lake-manifest.json || exit 1
exit "$status"
```
