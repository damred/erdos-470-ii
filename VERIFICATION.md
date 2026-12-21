# Verification record

## Pinned proof source

The 19 Lean modules in this standalone snapshot are copied without changes from the development source snapshot `f7bd4f9c0c7fe7e5532d74817b8d5e229ee6fb4e`, via its subsequent documentation commit `4bd50d010eb12876569e4060d94c050160f4587d`. The latter did not change any Lean source file. See [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) for their original Git blob identifiers.

| Dependency | Pinned revision |
| --- | --- |
| Lean | `4.35.0` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| [lsernau/grh-lean](https://github.com/lsernau/grh-lean), grh-compact | `72fead102f663d5c7a407964a13dc0cf9d977207` |
| [Vlado-V/ordinary-chowla](https://github.com/Vlado-V/ordinary-chowla) | `eb022d3b81880c295389e55757edebb56e03eb8d` |

## Verification results

The local proof was compiled and checked using Lean 4.35.0 with the pinned upstream dependencies. All 19 proof modules passed kernel replay against their imports. The four final declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

The [original verification log](verification-grh.txt) also records three optional modules and a check of the expanded theorem statements using the restored build.

A clean end-to-end build using the [standalone reproduction script](check-grh.sh) remains to be performed.
