# How Lean proves Erdős 470(ii)

[Two-page overview](paper/Erdos-470-ii-Guide.pdf) · [Paper](paper/Primitive-Weird-Numbers.pdf) · [Statement index](PAPER1.md) · [Verification record](VERIFICATION.md)

A [primitive weird number](Erdos470Local.lean#L39) is weird and has no weird proper divisor. The [Challenge](Erdos470Paper1Challenge.lean#L67) asks whether the set of these numbers is infinite. Its [proof in the Answer](Erdos470Paper1Answer.lean#L103-L104) fits on one line. Where is the work?

Start with a fixed exponent $k$. If **no** pair of odd primes $p<q$ makes $2^kpq$ primitive weird, we will find many empty intervals near $2^{k+2}$. The analysis bounds how many there can be. To follow the proof of infinitude, read through [the analytic estimate](#where-the-estimate-comes-from). The remaining sections explain the stronger statements.

## From a missing sum to a pair of windows

Write $S=2^{k+1}-1$, $N=2^kpq$ and $E=\sigma(N)-2N$. If a subset of the proper divisors summed to $N$, the ones left over would sum to $E$. For primes $S+1<p<q$, the [gap lemma](Erdos470Local.lean#L308-L325) asks for an integer $C\ge0$ with

```math
Cq+S < E < (C+1)p .
```

Since $E=S(p+1)-q(p-S)<pq$, no positive multiple of $pq$ fits into $E$. A sum of the remaining divisors looks like $rp+sq+t$ with $0\le t\le S$. The two inequalities exclude $r+s\le C$ and $r+s\ge C+1$, respectively. Lean [checks the intermediate remainders](Erdos470Local.lean#L283-L301) and [turns this obstruction into primitive weirdness](Erdos470Local.lean#L235-L246), including the check on proper divisors.

Following [George Pickett](MELFI.md#comparison-with-george-pickett), choose two short intervals, called windows, in which **any** two primes, one from each, work together. The centres are built from $2S+j\pm\lfloor\sqrt{2jS+j^2}\rfloor$. A shift $i$ moves the windows in a coordinated way. The exact [starts](Erdos470Local.lean#L483-L491) have two cases in Lean. The paper uses one shorter range of shifts in §3.

[`Fold470.pair`](Erdos470Local.lean#L531-L543) checks that the two primes work. Now suppose the exponent fails, written [`Sparse k`](Erdos470Local.lean#L357-L360). By [`forced_empty`](Erdos470Local.lean#L544-L553), one window in each pair must be empty. Choose one such window per pair. The [injectivity proof](Erdos470Local.lean#L575-L612) ensures that its start identifies the pair. Even if the windows overlap, each failure costs a distinct empty start.

## How expensive is failure?

At scale $n$, put $X=2^{k+2}$, $h=2^{\lfloor k/3\rfloor+n}$ and $D=X/h$. On $[X-D,X+D)$ give a prime $p$ weight $\log p-1$ and a nonprime weight $-1$. Set the weight to zero elsewhere. Let $e(w)$ be the sum of these weights in $[w,w+h)$.

The [adjoint identity](Erdos470Local.lean#L893-L920) rewrites the correlation used by the analysis as

```math
\mathrm{corr}(X,D,h)=\sum_{w=0}^{X+D-1} e(w)^2 .
```

An [empty window wholly inside the region](Erdos470Local.lean#L921-L937) costs $h^2$. The square prevents an unusually full window elsewhere from cancelling that cost.

Here is the numerical contradiction in Lean. Its [parameters](Erdos470Local.lean#L1082-L1098) give $D=2^{38}uh$ for a positive integer $u$. If the exponent fails, [two ranges of starts](Erdos470Local.lean#L820-L828) contain at least $12256uh$ empty starts between them, counted by range. One range therefore contributes at least $6128uh$ empty starts. Compare the [cost of failure](Erdos470Local.lean#L984-L994) with the [analytic bound](Erdos470Quadratic.lean#L677-L685) for large $n$.

```math
6128uh\cdot h^2 \le \mathrm{corr}(X,D,h)
\le 2^{-30}Dh^2 = 256uh\cdot h^2 .
```

For infinitude it suffices to obtain the upper bound at arbitrarily large scales. The [selected exponents grow without bound](Erdos470Local.lean#L1024-L1039). The [contradiction](Erdos470Smooth.lean#L394-L411) then gives [infinitely many distinct integers](Erdos470Local.lean#L362-L376).

## Where the estimate comes from

Expanding the squares counts a pair of positions once for every window containing both. Positions $d<h$ apart share $h-d$ starts away from the boundary. This triangular weight explains the name `tent` in the source. It also lets the proof study one weighted sum over primes.

1. The [sieve](Erdos470Sieve.lean#L584) separates sums over multiples of small integers from sums over products with two varying factors. A [separate bound](Erdos470Energy.lean#L85-L128) controls the exceptional integers whose least prime factor lies between the sieve cutoffs.
2. The [discrete Fourier estimates](Erdos470Modes.lean) reduce the product sums to [cancellation against quadratic phases](Erdos470Arcs.lean#L33). The [quadratic argument](Erdos470Quadratic.lean#L517-L532) supplies the product estimates and [combines the errors](Erdos470Quadratic.lean#L633-L664). The use of quadratic phases here draws on [Pickett’s argument](CREDITS.md). Part II of our paper uses continuous Fourier analysis.
3. [The Mellin argument](Erdos470Mellin.lean#L812-L822) reduces the quadratic estimate to bounds on partial sums over primes. A logarithmic phase approximates the quadratic phase on the short region. The [two prime estimates](Erdos470GRH.lean#L42-L66) control the ordinary sum and a sum with a periodic factor and a logarithmic phase.
4. Those estimates use Dirichlet nonvanishing. [The final proof](Erdos470Solution.lean#L12-L27) supplies it from the [pinned community formalization](https://github.com/leanprover-community/riemann-hypothesis/blob/fc3e15e862ebc60efb51bf7827ec665ae5605edf/src/Main.lean). The conclusion has no remaining analytic hypothesis. See the [verification record](VERIFICATION.md) for the scope of each replay.

## Why every sufficiently large exponent works

The [two conclusions](Erdos470Quadratic.lean#L706-L725) use different quantifiers. To cover every large exponent, Lean lets a potential counterexample choose the exponent to test. Put $A=2^{64}$. In the block

```math
3An\le k\le\max(6An,6n^{10})
```

the [selector](Erdos470Local.lean#L1001-L1029) first looks for a failure of existence or of the fixed variance bound. The estimates apply to whichever exponent it selects. [`witness`](Erdos470Local.lean#L1102-L1118) excludes failure there for every sufficiently large $n$, so no exponent in that block fails. For any large $k$, taking $n=\lfloor k/(3A)\rfloor$ [puts it in such a block](Erdos470Local.lean#L1063-L1071).

## Why Theorem 2 requires more

A fixed small upper bound suffices to contradict failure. Proving that the mean square **tends to zero** requires a bound that shrinks. The selector next tests the polynomial block $3n^{10}\le k\le6n^{10}$, once it lies in the larger block. A [sharper sieve estimate](Erdos470Quadratic.lean#L688-L698) gives the coefficient $c=100000044/n^7$ in place of $2^{-30}$.

Take $n=\lfloor(k/3)^{1/10}\rfloor$. Discard the boundary windows and replace each $\log p$ by $\log X$. The [comparison](Erdos470MeanSquare.lean#L40-L83) bounds the mean square of the relative prime-count error over all $2D-h+1$ full windows by $2c+8/h^2$. [Both terms vanish](Erdos470MeanSquare.lean#L214-L236). This proves [Theorem 2](Erdos470Paper1.lean#L60-L69). The [Answer](Erdos470Paper1Answer.lean#L122-L152) writes the starts as a filtered range and proves that it selects exactly the same windows. The uniform rate in equation (9.1) is a further estimate in the paper.

## From one example to many

For [Theorem 1](Erdos470Paper1.lean#L75-L89), call a window poor if it contains fewer than $h/(2(k+3))$ primes. It [costs at least $h^2/4$](Erdos470Counting.lean#L40-L65). The fixed bound allows at most $1024uh$ poor starts. For each index $j$ try $2048h$ translates. If none has enough primes on both sides, that index accounts for $2048h$ distinct poor starts. Of the $2u$ indices, [at least $u$ survive](Erdos470Counting.lean#L129-L155).

Choose one successful translate per surviving index. The larger prime distinguishes the [different indices](Erdos470Counting.lean#L234-L255) and lies in disjoint bands for [different scales](Erdos470Scales.lean#L49-L67). One scale supplies at least $2^k/(2^{38}(k+3)^2)$ pairs. Adding a number of scales proportional to $k$ gives the [pair bound](QUANTITATIVE.md) $W(k)\ge 2^{-108}2^k/k$. The [count by size](Erdos470Order.lean#L17) satisfies $P(x)\asymp x^{1/3}/\log x$. The [global upper bound](UPPER_BOUND.md) for [distinct integers up to $x$](Erdos470Size.lean#L16-L24) uses a progression sieve and rotations in Lean. Section 7 gives an alternative proof.

## From many examples to concentration

The [constructed clusters](Erdos470Concentration.lean#L17-L21) give the lower bound above $7/9$. To rule out equality we must bound **every** possible pair. The [sieve at a fixed exponent](Erdos470Critical/Sieve.lean#L103) and [sum over exponents](Erdos470Critical/Upper.lean#L204) give an upper bound of order $x^{1/3}/(\log x)^2$. Dividing by $P(x)$ leaves a fraction tending to zero. This decides [Theorem 3](CONCENTRATION.md).

For [Theorem 4](PROFILE.md), [counting lattice points](Erdos470Profile/Upper.lean#L155) gives the upper bound for shorter intervals. [Subdividing a cluster](Erdos470Profile/Maximum.lean#L83) forces one of the pieces to contain enough examples for the matching power. Even the [weaker clustering bound at $4/5$](SHORT_INTERVALS.md) gives [arbitrarily small relative gaps](Erdos470RelativeGaps.lean#L69) in the full sequence. Other primitive weird numbers between two examples can only make the next gap smaller.
