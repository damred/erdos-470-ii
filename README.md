# Infinitely many primitive weird numbers

**A Lean 4 proof of Erdős problem #470(ii) and Melfi’s first conjecture.**

For **every sufficiently large integer $k$**, there are primes $2<p<q$ for which $2^kpq$ is primitive weird. A primitive weird number is a weird number none of whose proper divisors is weird. The definition in [Erdos470Local.lean](Erdos470Local.lean) uses Mathlib's `Nat.Weird`.

[Erdos470Solution.lean](Erdos470Solution.lean) proves the following theorem with no hypotheses. Here `∀ᶠ k in atTop` means that one threshold $K$ works for all $k\ge K$. The primes may depend on $k$.

```lean
theorem primitiveWeird_all_exponents :
    ∀ᶠ k : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧
      PrimitiveWeird (2^k*p*q)
```

The same module proves `Erdos470.erdos_470.parts.ii : Set.Infinite Erdos470.PrimitiveWeird`, the full infinitude question in [Formal Conjectures, problem 470](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/470.lean). The previous family $k=3n^{10}$ follows as a corollary. The result gives no explicit threshold or growing lower bound on the number of pairs per exponent. Part (i) concerns odd weird numbers and remains separate.

## How the proof covers all exponents

1. At scale $n$, consider the interval $[3n^{10},6n^{10}]$. If any exponent in the interval fails, [`Local470.k`](Erdos470Local.lean#L998-L1067) selects a failing one. Otherwise it selects the left endpoint. This definition uses classical choice. In either case `k_bounds` supplies the two inequalities used by the estimates.
2. Write the selected exponent as $k=3t+r$ with $0\le r\le2$. The new parameters are $X=2^{k+2}$, $h=2^{t+n}$ and $D=X/h$. In [the sieve](Erdos470Energy.lean) the cutoffs $y=2^{t-4n}$ and $Y=2^{t+2n}$ give $YyY=2^{3t}\le 2^k$ for large $n$. The full $k$ is retained in $X$ and $D$. This lets the variance argument handle the two extra residue classes.
3. [The mean-square estimate](Erdos470Quadratic.lean#L677-L703) and `Local470.witness` rule out failure at the selected exponent for all large $n$. By the definition of the selection, that rules out every failure in each such interval. Since $3(n+1)^{10}\le 6n^{10}$ for $n\ge20$, the intervals cover a tail of the natural numbers. `Local470.all_of_selected` formalizes this last step.

## Melfi’s Conjecture 1

[Erdos470Melfi.lean](Erdos470Melfi.lean) proves `Erdos470.melfi_conjecture_1`. Infinitely many distinct primitive weird numbers have the form $2^kpq$ with $k>0$ and primes $2<p<q$. The family above gives a value beyond any proposed bound. See [the original conjecture and a comparison with the grp06 proposal](MELFI.md) for the exact scope, analytical inputs and attribution.

## What Lean checked

Lean 4.35.0 accepted the all-exponents theorem, its subsequence corollary, the infinitude theorem and the Melfi corollary with only `propext`, `Classical.choice` and `Quot.sound`. See [the recorded output](verification-grh.txt) for the scope of kernel replay.

1. [Erdos470Character.lean](Erdos470Character.lean) derives ordinary and periodically weighted prime estimates from Dirichlet nonvanishing, using the [twisted prime-sum theorem and the ErdosGRH bridge](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d).
2. [Erdos470GRH.lean](Erdos470GRH.lean) identifies those estimates with the bounds needed by [Erdos470Bounds.lean](Erdos470Bounds.lean). [Mellin](Erdos470Mellin.lean), [Quadratic](Erdos470Quadratic.lean), [Arcs](Erdos470Arcs.lean) and [Modes](Erdos470Modes.lean) connect them to the sieve, local variance and divisor arguments.
3. [Erdos470Solution.lean](Erdos470Solution.lean) supplies `LFunction_ne_zero_of_half_lt_re` from [the compact GRH proof](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) by Levent Alpöge with Claude.

## Reproduction from source

This repository contains the complete 19-module local proof development and references the external proof libraries at exact public Git revisions. No private binary cache is required or included.

**Use a persistent build directory.** The original dependency build took approximately ten hours and required substantial disk space and memory. The script runs only when explicitly invoked.

On Linux x86-64, install Bash, Git and elan. The build needs network access to the pinned public dependencies and the Mathlib cache. From the repository root, run

```bash
CHECK470_WORK="$HOME/erdos470-verification" ./check-grh.sh --from-source
```

Keep using the same directory to reuse compiled dependencies. For a clean audit, choose a previously unused directory. If you omit `CHECK470_WORK`, the script deletes its temporary build directory on exit, even if a later check fails.

The script pins the toolchain and dependency revisions, builds the compact GRH proof and the required prime-sum modules, compiles the local modules, checks the axiom lists and expanded statements, and invokes `leanchecker` on each local proof module. The `--bridge` option stops at the conditional implication from Dirichlet nonvanishing.

See the [verification record](VERIFICATION.md) for the completed checks and the status of the standalone build.

## Attribution and scope

[@damred](https://github.com/damred) initiated and maintains this project. The proof was **AI-generated under human direction**. See [CREDITS.md](CREDITS.md) for the roles of the maintainer, ChatGPT and Codex, the mathematical sources and the formalization dependencies. [MELFI.md](MELFI.md) compares this work with the earlier grp06 proposal.

The Lean source is distributed under Apache-2.0. See [NOTICE.txt](NOTICE.txt) for inherited notices. External dependencies are obtained from their own repositories under their respective terms.

The result concerns part (ii) only. It does not settle the odd weird number question or establish the proposed quantitative count of prime pairs.
