# Infinitude and sharp concentration of primitive weird numbers

**Damian Reda** · [Paper (PDF)](paper/Primitive-Weird-Numbers.pdf) · [Two-page overview](paper/Erdos-470-ii-Guide.pdf) · [Guide to the Lean proof](LEAN-GUIDE.md) · [Verification record](VERIFICATION.md) · [Citation](#citation)

A positive integer is weird if its proper divisors sum to more than the integer but no subset of them sums to it. It is primitive weird if in addition none of its proper divisors is weird. The first example is $70=2\cdot5\cdot7$.

We study the primitive weird numbers $2^kpq$ with $k\ge1$ and primes $2<p<q$. Let $W(k)$ count them at one exponent and let $P(x)$ count them up to a real number $x$, over all positive exponents. The main results are the following.

- $W(k)\ge 2^k/(2^{108}k)$ for every sufficiently large $k$. Infinitely many integers of this form exist, proving [Melfi’s first conjecture](MELFI.md) and answering [Erdős problem 470(ii)](https://www.erdosproblems.com/470).
- $P(x)$ has exact order $x^{1/3}/\log x$.
- An interval $(x-x^\theta,x]$ contains a fixed positive fraction of all members up to $x$ for arbitrarily large $x$ **if and only if** $\theta>7/9$.
- For $\theta\ge5/9$ the largest such count with $X/16\le x\le X$ is $X^{\min(\theta-4/9,\,1/3)+o(1)}$.
- Relative gaps between consecutive primitive weird numbers become arbitrarily small. This proves [Melfi’s second conjecture](MELFI.md#consecutive-primitive-weird-numbers) for the full sequence.

No statement assumes a hypothesis on primes or on zeros of $L$-functions. No numerical value is given for how large $k$ or $x$ must be. The existence of an odd weird number, part (i) of the problem, is a separate question.

## Where to start

| Question | Reading |
| --- | --- |
| How can a number have enough divisors yet no exact sum? | The [two-page overview](paper/Erdos-470-ii-Guide.pdf) works through two examples and shows how to move the prime windows. |
| How does the construction prove Erdős 470(ii)? | In the [paper](paper/Primitive-Weird-Numbers.pdf), take Theorem 2 and read §§2–3, pp. 4–6, through the count at one length. Part II proves the estimate for primes. |
| Why does the fraction vanish at $7/9$? | §§4–8, pp. 7–13, give upper bounds for the whole family and combine them with the construction. |
| What does Lean prove? | The [proof guide](LEAN-GUIDE.md) explains the argument. The [index](PAPER1.md) connects it to the [twelve statements](Erdos470Paper1Challenge.lean) and [their proofs](Erdos470Paper1Answer.lean). |

## Formal statements

The [Challenge](Erdos470Paper1Challenge.lean) imports only Mathlib and uses Mathlib’s `Nat.Weird`. The [Answer](Erdos470Paper1Answer.lean) proves the four theorems and the corollary of the [paper](paper/Primitive-Weird-Numbers.pdf), including the consequences for Erdős and Melfi. The [Comparator configuration](comparator-paper1.json) lists all twelve statements.

All logarithms are natural. The names below are in the namespace `Erdos470.PaperI`.

| Declaration | Paper | Content |
| --- | --- | --- |
| [`pair_count`](Erdos470Paper1Challenge.lean#L55) · [proof](Erdos470Paper1Answer.lean#L82) | Theorem 1 | $W(k)\ge 2^k/(2^{108}k)$ for all large $k$. In particular every large exponent occurs. |
| [`counting_order`](Erdos470Paper1Challenge.lean#L60) · [proof](Erdos470Paper1Answer.lean#L92) | Theorem 1 | $c\,x^{1/3}/\log x\le P(x)\le C\,x^{1/3}/\log x$ for all large real $x$, with absolute constants. |
| [`erdos_470_ii`](Erdos470Paper1Challenge.lean#L67) · [proof](Erdos470Paper1Answer.lean#L103) | After Theorem 1 | There are infinitely many primitive weird numbers. |
| [`melfi_1`](Erdos470Paper1Challenge.lean#L72) · [proof](Erdos470Paper1Answer.lean#L108) | After Theorem 1 | Infinitely many distinct primitive weird numbers have the form $2^kpq$ with $k\ge1$ and primes $2<p<q$. |
| [`local_mean_square`](Erdos470Paper1Challenge.lean#L83) · [proof](Erdos470Paper1Answer.lean#L122) | Theorem 2 | Put $X=2^{k+2}$, $n=\lfloor(k/3)^{1/10}\rfloor$, $h=2^{\lfloor k/3\rfloor+n}$ and $D=X/h$. The mean square relative error of the number of primes in $[w,w+h)$ against $h/\log X$, over all $w$ with $[w,w+h)\subseteq[X-D,X+D)$, tends to zero. |
| [`cluster_lower`](Erdos470Paper1Challenge.lean#L102) · [proof](Erdos470Paper1Answer.lean#L161) | Theorem 3 | For each $\varepsilon>0$ and all large $k$, with $X=16\cdot8^k$, at least $c_\varepsilon X^{1/3}/\log X$ members lie in $(X-X^{7/9+\varepsilon},X]$. |
| [`critical_upper`](Erdos470Paper1Challenge.lean#L110) · [proof](Erdos470Paper1Answer.lean#L173) | Theorem 3 | At most $C\,x^{1/3}/(\log x)^2$ members lie in $(x-x^{7/9},x]$ for all large $x$. |
| [`concentration_iff`](Erdos470Paper1Challenge.lean#L117) · [proof](Erdos470Paper1Answer.lean#L181) | Theorem 3 | The threshold $\theta>7/9$ stated above. |
| [`interval_bound`](Erdos470Paper1Challenge.lean#L125) · [proof](Erdos470Paper1Answer.lean#L213) | Theorem 4 | At most $C\,(x^{1/9}+Hx^{-4/9})$ members lie in $(x-H,x]$, uniformly for $0\le H\le x^{7/9}$. |
| [`concentration_profile`](Erdos470Paper1Challenge.lean#L133) · [proof](Erdos470Paper1Answer.lean#L223) | Theorem 4 | The power $\min(\theta-4/9,1/3)$ of the largest local count. The threshold in $X$ is uniform over $\theta\ge5/9$. |
| [`no_limit`](Erdos470Paper1Challenge.lean#L145) · [proof](Erdos470Paper1Answer.lean#L248) | Corollary | $P(x)\log x/x^{1/3}$ has no limit. |
| [`melfi_2`](Erdos470Paper1Challenge.lean#L154) · [proof](Erdos470Paper1Answer.lean#L258) | Corollary | Relative gaps between consecutive terms of the sequence of **all** primitive weird numbers fall below every $\varepsilon>0$ arbitrarily far out. |

### How the statements relate to the paper

- **Constants.** `pair_count` gives the explicit constant $2^{-108}$ where the paper writes $\gg$.
- **The threshold.** The paper states `concentration_iff` as $\limsup\Delta_\theta(x)/P(x)>0$, where $\Delta_\theta(x)=P(x)-P(x-x^\theta)$. The ratio lies between 0 and 1 for large $x$, so this is the same condition.
- **The profile.** The paper defines $F_\theta(X)$ as the maximum of $\Delta_\theta(x)$ over $X/16\le x\le X$. For $a=\min(\theta-4/9,1/3)$ and each $\varepsilon>0$, `concentration_profile` says that some $x$ in the range reaches $X^{a-\varepsilon}$ and none exceeds $X^{a+\varepsilon}$ once $X$ is sufficiently large.
- **Consecutive gaps.** The paper writes $\liminf (w_{i+1}-w_i)/w_i=0$. As the gaps are positive, it suffices to find arbitrarily late relative gaps below each $\varepsilon>0$. This is the statement of `melfi_2`.
- **Outside the formal statements.** Equation (9.1) gives a stronger rate for the prime estimate. The [Formal verification section](paper/Primitive-Weird-Numbers.pdf) explains which arguments differ from the formalization. The paper leaves the exact logarithmic order at $7/9$ and the profile below $5/9$ undetermined.

## Outline of the argument

The lower bounds come from a construction. For the exponent $k$, two short intervals of primes on opposite sides of $4\cdot2^k$ are moved together so that every prime in the first works with every prime in the second. Theorem 2 [bounds the mean square](Erdos470MeanSquare.lean) of the relative error in prime counts near each large $X=2^{k+2}$. The windows have length $X^{1/3+\delta_k}$ with $\delta_k$ tending to zero from above. One length suffices for infinitude. Lemma 2 supplies primes at many lengths, yielding the [pair count](QUANTITATIVE.md). The displacements of the two primes largely cancel in the product, which places the resulting integers in a [short interval](SHORT_INTERVALS.md) below $16\cdot8^k$.

The upper bounds apply to the whole family. Write $E=\sigma(2^kpq)-2^{k+1}pq$. If some proper divisors summed to $E$, the others would sum to the number itself. For $0\le i\le\lfloor E/q\rfloor$, binary expansion shows that the remainder of $E-iq$ modulo $p$ must therefore exceed $2^{k+1}-1$. Counting the remaining pairs with a sieve gives the [global upper bound](UPPER_BOUND.md) and the [extra logarithm at $7/9$](CONCENTRATION.md). Counting integer points gives the [bound for shorter intervals](PROFILE.md). These upper bounds use no information about zeros of $L$-functions.

The [prime estimates](Erdos470GRH.lean) use the fact that Dirichlet $L$-functions do not vanish when the real part of $s$ exceeds $1/2$. For the principal character, we exclude the pole at $s=1$. The [community GRH project](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/src/Main.lean) supplies the proof.

## Relation to earlier work

- **Benkoski and Erdős** suggested in [1974](https://www.renyi.hu/~p_erdos/1974-24.pdf#page=5) that there are infinitely many primitive weird numbers.
- **Melfi** proved a criterion for $2^kpq$ to be primitive weird, deduced infinitude from a hypothesis on gaps between primes and stated the [two conjectures](https://doi.org/10.1016/j.jnt.2014.07.024). The construction here adapts his.
- The [original Lean proof](https://github.com/damred/erdos-470-ii/tree/1412fa1acc0e29f56ecf7f69246d05976f561bd3) of 21 December 2026 proves existence for every sufficiently large exponent. The counting and concentration results belong to the extended development here.
- **George Pickett** (`grp06`) gives an argument for the [pair bound](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/primitive/primitive.pdf) for a more general family of bases and treats the [order of the count by size](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/prime-ratios/ratios.pdf). We use his product grid idea. See the [comparison](MELFI.md#comparison-with-george-pickett).
- **Hiphex** gives an [elementary proof](https://github.com/Hiphex/erdos-470-ii/tree/82722df078a8a227656e284a020020550d4c6db6) of lower bounds of the same order. The [cluster construction](https://github.com/Hiphex/erdos-470-ii/tree/82722df078a8a227656e284a020020550d4c6db6/clusters) implies `cluster_lower` and, by subdivision, the lower bound in the profile.

Our upper bounds apply to every cluster in this family. They rule out a positive fraction at $7/9$ and determine the exponent of the largest count down to $5/9$ when combined with the cluster construction. The paper explains the role of earlier arguments in §§4, 7 and 16. We make no priority claim.

## Build and verification

With Elan installed, run the following commands at the repository root.

```sh
lake build Erdos470Paper1Challenge
lake build Erdos470Paper1Answer
```

The Challenge contains twelve intentional placeholders. Each theorem of the Answer uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

In a local run on the exports without its sandbox, Comparator matched all twelve statements, checked the axioms and replayed the complete proof in Lean’s kernel, including the proof of Dirichlet nonvanishing. Con-ron independently matched the statements and accepted the proof. NanoDa also accepted the proof. See the [verification record](VERIFICATION.md) and [formalization metadata](formalization.yaml).

To rebuild the PDFs, run pdfLaTeX in `paper/` on the [paper source](paper/Primitive-Weird-Numbers.tex) and [overview source](paper/Erdos-470-ii-Guide.tex) until references settle.

## Citation

Damian Reda, *[Infinitude and sharp concentration of primitive weird numbers](paper/Primitive-Weird-Numbers.pdf)*, preprint dated 29 December 2026.

[CITATION.cff](CITATION.cff) gives the preferred citation for the paper. [BibTeX](REFERENCES.bib) includes separate entries for the paper (`redaPreprint`), the Lean proofs of all twelve statements (`redaPaperI`) and the original proof of infinitude (`redaOriginal`).

## Authorship and license

**Damian Reda** ([@damred](https://github.com/damred)) directed the work. The proofs and exposition were **AI-generated under human direction**. The paper and the proofs have not undergone independent human review. [CREDITS.md](CREDITS.md) describes the contributions of the author, ChatGPT, Codex and Claude.

The project is distributed under [Apache-2.0](LICENSE). See [NOTICE.txt](NOTICE.txt) and the [bridge notice](ErdosGRH/NOTICE).
