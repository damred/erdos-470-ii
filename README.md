# Infinitude and sharp concentration of primitive weird numbers

A positive integer is weird if its proper divisors sum to more than the integer but no subset of them sums to it. It is primitive weird if in addition none of its proper divisors is weird. The first example is $70=2\cdot5\cdot7$.

This Lean development studies the primitive weird numbers $2^kpq$ with $k\ge1$ and primes $2<p<q$. Let $W(k)$ count them at one exponent and let $P(x)$ count them up to a real number $x$, over all positive exponents. The main results are the following.

- $W(k)\ge 2^k/(2^{108}k)$ for every sufficiently large $k$. This answers [Erdős problem 470(ii)](https://www.erdosproblems.com/470) and proves [Melfi’s first conjecture](MELFI.md).
- $P(x)$ has exact order $x^{1/3}/\log x$.
- An interval $(x-x^\theta,x]$ contains a fixed positive fraction of all members up to $x$ for arbitrarily large $x$ **if and only if** $\theta>7/9$.
- For $\theta\ge5/9$ the largest such count with $X/16\le x\le X$ is $X^{\min(\theta-4/9,\,1/3)+o(1)}$.
- Relative gaps between consecutive primitive weird numbers become arbitrarily small. This is Melfi’s second conjecture.

No statement assumes a hypothesis on primes or on zeros of $L$-functions. No numerical value is given for how large $k$ or $x$ must be. The existence of an odd weird number, part (i) of the problem, is a separate question.

## Formal statements

[The Challenge](Erdos470Paper1Challenge.lean) contains the statements. It imports only Mathlib and uses Mathlib’s `Nat.Weird`. [The Answer](Erdos470Paper1Answer.lean) proves them. The two modules are the inputs to [Comparator](comparator-paper1.json). The statements follow the four theorems and the corollary of the paper *Infinitude and sharp concentration of primitive weird numbers* by Damian Reda, a manuscript that is not public at the time of this commit.

All logarithms are natural. The names below are in the namespace `Erdos470.PaperI`.

| Declaration | Paper | Content |
| --- | --- | --- |
| `pair_count` | Theorem 1 | $W(k)\ge 2^k/(2^{108}k)$ for all large $k$. In particular every large exponent occurs. |
| `counting_order` | Theorem 1 | $c\,x^{1/3}/\log x\le P(x)\le C\,x^{1/3}/\log x$ for all large real $x$, with absolute constants. |
| `erdos_470_ii` | After Theorem 1 | There are infinitely many primitive weird numbers. |
| `melfi_1` | After Theorem 1 | Infinitely many distinct primitive weird numbers have the form $2^kpq$ with $k\ge1$ and primes $2<p<q$. |
| `local_mean_square` | Theorem 2 | Put $X=2^{k+2}$, $n=\lfloor(k/3)^{1/10}\rfloor$, $h=2^{\lfloor k/3\rfloor+n}$ and $D=X/h$. The mean square relative error of the number of primes in $[w,w+h)$ against $h/\log X$, over all $w$ with $[w,w+h)\subseteq[X-D,X+D)$, tends to zero. |
| `cluster_lower` | Theorem 3 | For each $\varepsilon>0$ and all large $k$, with $X=16\cdot8^k$, at least $c_\varepsilon X^{1/3}/\log X$ members lie in $(X-X^{7/9+\varepsilon},X]$. |
| `critical_upper` | Theorem 3 | At most $C\,x^{1/3}/(\log x)^2$ members lie in $(x-x^{7/9},x]$ for all large $x$. |
| `concentration_iff` | Theorem 3 | The threshold $\theta>7/9$ stated above. |
| `interval_bound` | Theorem 4 | At most $C\,(x^{1/9}+Hx^{-4/9})$ members lie in $(x-H,x]$, uniformly for $0\le H\le x^{7/9}$. |
| `concentration_profile` | Theorem 4 | The power $\min(\theta-4/9,1/3)$ of the largest local count. The threshold in $X$ is uniform over $\theta\ge5/9$. |
| `no_limit` | Corollary | $P(x)\log x/x^{1/3}$ has no limit. |
| `melfi_2` | Corollary | Relative gaps between consecutive terms of the sequence of **all** primitive weird numbers fall below every $\varepsilon>0$ arbitrarily far out. |

### How the statements relate to the paper

- **Constants.** `pair_count` gives the explicit constant $2^{-108}$ where the paper writes $\gg$.
- **The threshold.** The paper states `concentration_iff` as $\limsup\Delta_\theta(x)/P(x)>0$, where $\Delta_\theta(x)=P(x)-P(x-x^\theta)$. The ratio lies between 0 and 1 for large $x$, so this is the same condition.
- **The profile.** The paper defines $F_\theta(X)$ as the maximum of $\Delta_\theta(x)$ over $X/16\le x\le X$. `concentration_profile` says directly that some $x$ in the range reaches $X^{a-\varepsilon}$ and that none exceeds $X^{a+\varepsilon}$.
- **Consecutive gaps.** The paper writes $\liminf (w_{i+1}-w_i)/w_i=0$. The gaps are positive, so `melfi_2` states the same thing without a lower limit of real numbers, for which Lean uses a conventional value when a sequence is unbounded.
- **Outside the formal statements.** The paper proves a stronger rate for the prime estimate and presents some steps by different arguments. Those parts are not covered here. The exact logarithmic order at $7/9$ and the profile below $5/9$ remain open.

## Outline of the argument

The lower bounds come from a construction. For the exponent $k$, two short intervals of primes on opposite sides of $4\cdot2^k$ are moved together so that every prime in the first works with every prime in the second. The [prime estimate](Erdos470MeanSquare.lean) shows that most windows near $2^{k+2}$ contain the expected number of primes. Repeating the construction at many window lengths gives [the pair count](QUANTITATIVE.md). The displacements of the two primes largely cancel in the product, which places the resulting integers in a [short interval](SHORT_INTERVALS.md) below $16\cdot8^k$.

The upper bounds apply to the whole family. If $2^kpq$ is weird, binary expansions of the powers of two restrict the remainders of the excess $\sigma(2^kpq)-2^{k+1}pq$. Counting the pairs that satisfy these restrictions, with a sieve for the primes, gives [the order of $P$](UPPER_BOUND.md) and [the additional logarithm at $7/9$](CONCENTRATION.md). A count of integer points gives [the interval bound and the profile](PROFILE.md). These upper bounds use no information about zeros of $L$-functions.

The prime estimate uses the nonvanishing of Dirichlet $L$-functions to the right of the line $\operatorname{Re}s=1/2$. [Erdos470GRH.lean](Erdos470GRH.lean) derives what is needed from this statement. The proof of the statement itself is a dependency, the [community GRH project](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/src/Main.lean).

## Relation to earlier work

- **Benkoski and Erdős** asked in [1974](https://www.renyi.hu/~p_erdos/1974-24.pdf#page=5) whether there are infinitely many primitive weird numbers.
- **Melfi** proved a criterion for $2^kpq$ to be primitive weird, deduced infinitude from a hypothesis on gaps between primes and stated the [two conjectures](https://doi.org/10.1016/j.jnt.2014.07.024). The construction here adapts his.
- **The first version of this development** proved existence for every large exponent. It is [public since 21 December 2026](https://github.com/damred/erdos-470-ii/tree/d69180aa35b0d1239edfb3138db4a35240f3e6f0). The counting and concentration results are new in this version.
- **grp06** proposed a [proof](https://github.com/grp06/erdos-470/tree/186acdfd54c868f4c3cbc95bb17a0c064a7e538f) of a pair count of the same order and of the order of $P$. The idea of a grid of products comes from there. See [the comparison](MELFI.md).
- **Hiphex** published an [independent elementary proof](https://github.com/Hiphex/erdos-470-ii/tree/82722df078a8a227656e284a020020550d4c6db6) in Lean of lower bounds of the same order as `pair_count` and `counting_order`, and a cluster theorem that covers `cluster_lower`.

The upper bounds, the sharp threshold and the profile are not taken from these sources. No systematic literature search supports a claim that they are new, and no priority is claimed.

## Build and verification

With Elan installed, run the following commands at the repository root.

```sh
lake build Erdos470Paper1Challenge
lake build Erdos470Paper1Answer
```

The Challenge contains twelve intentional placeholders, one for each statement. The Answer proves all twelve using only `propext`, `Classical.choice` and `Quot.sound`. See the [verification guide](VERIFICATION.md) for the kernel checks, the [index of the development](PAPER1.md) and the [metadata](formalization.yaml).

## Authorship and license

**Damian Reda** ([@damred](https://github.com/damred)) directed the work. The proofs were **AI-generated under human direction**. No independent human review is claimed. See [CREDITS.md](CREDITS.md) for the roles of the maintainer, ChatGPT, Codex and Claude, [CITATION.cff](CITATION.cff) for citation metadata and [REFERENCES.bib](REFERENCES.bib) for the bibliography. The project is distributed under [Apache-2.0](LICENSE). See [NOTICE.txt](NOTICE.txt) and the [bridge notice](ErdosGRH/NOTICE).
