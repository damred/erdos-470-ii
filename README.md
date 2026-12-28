# Primitive weird numbers for every sufficiently large exponent

For every sufficiently large integer $k$ there are primes $2<p<q$ for which $2^kpq$ is primitive weird. A number is weird if its proper divisors sum to more than the number but no subset sums to it. A weird number is primitive if none of its proper divisors is weird.

This gives affirmative answers to [Erdős 470(ii)](https://www.erdosproblems.com/470) and [Melfi’s first conjecture](MELFI.md). The Lean proofs are unconditional.

## Formal statements

See [the Challenge](Erdos470Challenge.lean) for the full statements. It imports only Mathlib, uses `Nat.Weird` directly and spells out the proper-divisor condition. [The Answer](Erdos470Answer.lean) gives each declaration a proof. The two modules are separate inputs to [Comparator](comparator.json).

| Declaration in `Erdos470.Palomar` | Mathematical content |
| --- | --- |
| `all_exponents` | One threshold $K$ works for every $k\ge K$. The primes may depend on $k$. |
| `erdos_470_ii` | The set of primitive weird numbers is infinite, as asked in [Erdős 470(ii)](https://www.erdosproblems.com/470). |
| `melfi_1` | Infinitely many distinct primitive weird numbers have the form $2^kpq$ with $k>0$ and primes $2<p<q$. This gives [Melfi’s first conjecture](MELFI.md). |

The first result gives a value beyond any bound $B$ by taking $k>B$ above the threshold, since $2^kpq>B$. The exponent is exact because both primes are odd. The result gives no explicit threshold or growing lower bound on the number of pairs per exponent. Part (i) concerns odd weird numbers and remains separate.

## Relation to the original questions

[Benkoski and Erdős, pp. 621–622](https://www.renyi.hu/~p_erdos/1974-24.pdf#page=5) ask about primitive abundant numbers that are weird. For a weird number, the absence of a weird proper divisor is equivalent to every proper divisor being deficient. Indeed, a perfect or pseudoperfect proper divisor would give a subset summing to the number after scaling by the quotient. This leaves only weird divisors as possible abundant proper divisors.

[Melfi’s Conjecture 1, p. 512](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content#page=5) asks for primes $p,q$. Our witnesses also satisfy $k>0$ and $2<p<q$. We use Melfi’s divisor construction without assuming his prime-gap bound. The [comparison with grp06](MELFI.md) explains the shared grid idea and the different analytic argument. We make no priority claim.

## Argument

The divisor construction pairs short intervals so that a prime in each gives a primitive weird number. For the resulting integer $N$, the excess $\sigma(N)-2N$ lies in a gap between attainable sums of proper divisors. A subset summing to $N$ would leave a complement summing to exactly that excess. If every pair fails to supply primes, many windows are empty. Each empty window makes a fixed contribution to the sum of squared deviations from the expected prime weight. An upper bound for that sum then rules out failure. To pass from selected exponents to a full tail, the proof uses the following three steps.

1. At scale $n$, consider the interval $[3n^{10},6n^{10}]$. If any exponent in the interval fails, [`Local470.k`](Erdos470Local.lean) selects a failing one. Otherwise it selects the left endpoint. This definition uses classical choice. In either case `k_bounds` supplies the two inequalities used by the estimates.
2. Write the selected exponent as $k=3t+r$ with $0\le r\le2$. The new parameters are $X=2^{k+2}$, $h=2^{t+n}$ and $D=X/h$. In [the sieve](Erdos470Energy.lean) the cutoffs $y=2^{t-4n}$ and $Y=2^{t+2n}$ give $YyY=2^{3t}\le 2^k$ for large $n$. The full $k$ is retained in $X$ and $D$. This lets the variance argument handle the two extra residue classes.
3. [The mean-square estimate](Erdos470Quadratic.lean) and `Local470.witness` rule out failure at the selected exponent for all large $n$. By the definition of the selection, that rules out every failure in each such interval. Since $3(n+1)^{10}\le 6n^{10}$ for $n\ge20$, the intervals cover a tail of the natural numbers. `Local470.all_of_selected` formalizes this last step.

The [character estimates](Erdos470Character.lean) use the [twisted prime-sum theorem](Chowla/PrimeTwist/PrimeSum.lean). [The analytic bridge](Erdos470GRH.lean) connects them to the variance argument. [Erdos470Solution.lean](Erdos470Solution.lean) supplies the nonvanishing input from the [community GRH project](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/src/Main.lean). No compared theorem takes GRH or a prime-pair hypothesis as an argument.

The two infinitude proofs take different routes. [The proof of part (ii)](Erdos470Bounds.lean) uses the estimates at arbitrarily large scales. [The proof of Melfi’s conjecture](Erdos470Melfi.lean) uses the stronger all-exponents theorem and chooses $k$ above any proposed bound.

## Build and verification

With Elan installed, run the following commands at the repository root.

```sh
lake build Erdos470Challenge
lake build Erdos470Answer
```

The Challenge contains three intentional placeholders. The Answer proves all three theorems using only `propext`, `Classical.choice` and `Quot.sound`. Lean’s kernel, con-ron and NanoDa each replayed the complete proof, including the community GRH proof. A sandboxed Comparator verdict is pending. See the [verification guide](VERIFICATION.md) for the scope of the checks and the [formalization metadata](formalization.yaml) for provenance.

## Citation

If you use this result or its formalization, please cite the following work.

Damian Reda (2026). *Primitive weird numbers for every sufficiently large exponent*. Lean 4 formalization.

```bibtex
@software{reda2026primitive,
  author = {Reda, Damian},
  title  = {Primitive weird numbers for every sufficiently large exponent},
  year   = {2026},
  url    = {https://github.com/damred/erdos-470-ii/tree/palomar},
  note   = {Lean 4 formalization}
}
```

See [CITATION.cff](CITATION.cff) for citation metadata and [REFERENCES.bib](REFERENCES.bib) for the bibliography. For a fixed version of the Lean sources, see the [Lean 4.37.0 proof snapshot](https://github.com/damred/erdos-470-ii/tree/046127275d50694f4df2c769db341fce6dc69823).

## Authorship and license

**Damian Reda** ([@damred](https://github.com/damred)) directed the work. The proof was **AI-generated under human direction**. See [CREDITS.md](CREDITS.md) for the roles of the maintainer, ChatGPT, Codex and Claude and [MELFI.md](MELFI.md) for the comparison with the earlier grp06 proposal. The project is distributed under [Apache-2.0](LICENSE). See [NOTICE.txt](NOTICE.txt) and the [bridge notice](ErdosGRH/NOTICE).
