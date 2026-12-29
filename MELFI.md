# Melfi’s conjectures and Erdős 470(ii)

[Melfi’s 2015 paper](https://doi.org/10.1016/j.jnt.2014.07.024) asks in [§4, Conjecture 1, p. 512](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content#page=5) whether infinitely many primitive weird numbers have the form $2^kpq$ with $p,q$ prime. [Erdős 470(ii)](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean) asks for infinitude without a restriction on the factorization.

## What the family proves

[Erdos470Melfi.lean](Erdos470Melfi.lean) proves **Erdos470.melfi_conjecture_1**. The set being counted consists of integers $m$ such that

- $m$ is weird and no proper divisor of $m$ is weird.
- $m=2^kpq$ for some $k>0$ and primes $2<p<q$.

The proof uses **Erdos470.primitiveWeird_all_exponents** from [Erdos470Solution.lean](Erdos470Solution.lean). Given any bound $B$, take $k>B$ above the threshold in that theorem. It supplies primes $2<p<q$ and a primitive weird value satisfying

$$
B < k < 2^k \le 2^k p q.
$$

Thus the set of values is unbounded. This rules out counting the same integer through different representations. Dropping the factorization condition gives part (ii). This is a mathematical implication. In Lean, the part (ii) wrapper uses a separate infinitude argument that only needs the estimates at arbitrarily large scales. Melfi’s wrapper uses the full family theorem.

[Melfi’s Theorem 1 and its application on p. 509](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content#page=2) give an elementary construction and deduce infinitude under an eventual prime-gap bound $p_{j+1}-p_j < \sqrt{p_j}/10$. Our proof bypasses that bound. The prime-gap bound itself and the existence of an odd weird number are outside this result.

## Consecutive primitive weird numbers

The [corollary of Paper I](paper/Primitive-Weird-Numbers.pdf) proves [Melfi’s Conjecture 2 on relative gaps](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content#page=6). See the [statement](Erdos470Paper1Challenge.lean#L154) and [proof of `Erdos470.PaperI.melfi_2`](Erdos470Paper1Answer.lean#L258).
The [gap argument](Erdos470RelativeGaps.lean) uses two family members in a short interval
to bound a consecutive gap in the increasing sequence of all primitive weird numbers.

## Comparison with George Pickett

George Pickett’s [manuscript](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/primitive/primitive.pdf) treats every sufficiently large base $m$ with $\sigma(m)=2m-1$. His [repository](https://github.com/grp06/erdos-470/tree/186acdfd54c868f4c3cbc95bb17a0c064a7e538f) describes it as a proposed proof. The comparison uses revision `186acdfd54c8`.

For $m=2^k$, both papers give a lower bound of order $2^k/k$ for the number of prime pairs. The [original Lean proof](https://github.com/damred/erdos-470-ii/tree/1412fa1acc0e29f56ecf7f69246d05976f561bd3) gives at least one pair for every sufficiently large $k$. The [quantitative extension](QUANTITATIVE.md) gives the [explicit bound](Erdos470Paper1Answer.lean#L82) $2^k/(2^{108}k)$. Our results concern powers of two throughout.

Pickett’s [companion manuscript](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/prime-ratios/ratios.pdf) also gives the order of the count by size. Sections 4 and 7 of [our paper](paper/Primitive-Weird-Numbers.pdf) explain the use of his progression of remainders and compare the two counting arguments.

Pickett requires every proper divisor to be deficient. We require that no proper divisor be weird. These conditions are equivalent for a weird number $N$. If a proper divisor $d$ were perfect, all its proper divisors would sum to $d$. If it were abundant and not weird, some subset would do so. In either case, multiplying the summands by $N/d$ would give distinct proper divisors of $N$ summing to $N$, contradicting weirdness. Primitivity rules out the remaining abundant case, so every proper divisor is deficient. Conversely, a deficient divisor cannot be weird.

### What Lean checks

In [Pickett’s Lean development](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/LEAN.md), `WeirdGeometry.erdos_470_ii` takes `PrimePairHypothesis` as an argument. For every sufficiently large $k$ it requires a pair satisfying specific inequalities. His `infinite_of_unbounded` also proves that an unbounded set of successful exponents suffices. His manuscript addresses existence. The Lean file verifies the implication. A hypothesis passed as an argument does not appear in the axiom list, so the theorem type matters.

Our final Lean statements have no prime-pair or analytic hypothesis. [Erdos470GRH.lean](Erdos470GRH.lean) first gives an implication from Dirichlet $L$-function nonvanishing. [Erdos470Solution.lean](Erdos470Solution.lean) applies the [community edition of the Dirichlet GRH proof](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/src/Main.lean) by Levent Alpöge with Claude. The [Lean 4.35.0 verification record](https://github.com/damred/erdos-470-ii/blob/1412fa1acc0e29f56ecf7f69246d05976f561bd3/verification-grh.txt) describes the earlier build with the compact edition. [VERIFICATION.md](VERIFICATION.md) records the current build and replay checks.

### Where the arguments diverge

Both approaches move two short intervals together. If both contain primes at a suitable position, the excess $\sigma(N)-2N$ lies in a gap between attainable sums of proper divisors. A subset summing to $N$ would leave exactly this excess in its complement. The difficulty is proving that both intervals succeed together.

- **Pickett’s manuscript** uses a local prime-density estimate and counts pairs across many disjoint scales. [Sections 2 and 4](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/primitive/primitive.tex#L62-L149) describe this count and invoke the short-interval uniformity theorem of Matomäki, Shao, Tao and Teräväinen for quadratic phases. [Sections 7–8](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/primitive/primitive.tex#L206-L259) use Fourier analysis to isolate those phases on a grid of products.
- **Our Lean proof of infinitude** pairs integer intervals. If every pair fails, many intervals are empty, and each empty window of length $h$ contributes $h^2$ to a [sum of squared errors](Erdos470Local.lean). The [variance bound](Erdos470Quadratic.lean) rules that out. [Modes](Erdos470Modes.lean) credits Pickett’s repository (`grp06/erdos-470`) for the grid idea. It uses discrete Fourier inversion and differences. [Mellin](Erdos470Mellin.lean) converts the relevant quadratic phases into logarithmic phases and periodic weights. [Character](Erdos470Character.lean) handles these using Dirichlet characters and [formalized prime-sum estimates](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/PrimeTwist).

For the local mean square, the range of scales matters. Pickett uses $H=X^{1/3+\delta}$ for fixed small $\delta>0$, with uniformity on closed subintervals away from zero. [Our parameters](Erdos470Local.lean) use $3n^{10}\le k\le6n^{10}$ and $k=3t+r$ with $0\le r\le2$. With $X=2^{k+2}$ and $h=2^{t+n}$, writing $h=X^{1/3+\delta_n}$ gives

$$
\delta_n=\frac{n-(r+2)/3}{k+2}\longrightarrow 0.
$$

Consequently one cannot simply substitute our varying $\delta_n$ into the draft’s stated uniform estimate. Fixed positive values of $\delta$ suffice for Pickett’s construction. Our proof handles the varying scales by the character and prime-sum estimates above.
