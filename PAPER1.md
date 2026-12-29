# Paper I · Index of the development

Read the [paper](paper/Primitive-Weird-Numbers.pdf) or start with the [two-page overview](paper/Erdos-470-ii-Guide.pdf). The [Lean guide](LEAN-GUIDE.md) follows the proof of Erdős 470(ii) from the divisor sums to the prime estimates.

The [Challenge](Erdos470Paper1Challenge.lean) and [Answer](Erdos470Paper1Answer.lean) use the namespace `Erdos470.PaperI` for the [twelve statements](README.md#formal-statements) of the paper. The [Answer](Erdos470Paper1Answer.lean#L42-L66) identifies the counts in these statements with the counts used in the proof.

## Underlying results

[Erdos470Paper1.lean](Erdos470Paper1.lean) collects the results used to prove the statements. Names below are relative to `Erdos470`. The internal namespace `Paper1` uses the digit 1.

| Declaration | Scope |
| --- | --- |
| `Paper1.erdos_470_ii` | Infinitely many primitive weird integers |
| `Paper1.all_exponents` | One threshold beyond which every exponent admits distinct odd primes $p<q$ |
| `Paper1.melfi_1` | Infinitely many distinct primitive weird values $2^kpq$ with $k>0$ |
| `melfi_conjecture_2` | Zero liminf of consecutive relative gaps in the full sequence |
| `uniform_variance_sum` | Weighted variance at most $2^{-30}Dh^2$ throughout the quantitative range |
| `polynomial_variance` | Weighted variance at most $100000044Dh^2/n^7$ on $3n^{10}\le k\le6n^{10}$ |
| `local_mean_square` | Theorem 2 for the ordinary prime count at the prescribed length |
| `Paper1.pair_lower_bound` | $W(k)\ge 2^{-108}2^k/k$ for all large $k$ |
| `Paper1.short_intervals` | Lower bound in $(X_k-X_k^{4/5},X_k]$ at $X_k=2^{3k+4}$ |
| `Paper1.counting_order` | $P(x)\asymp x^{1/3}/\log x$ for all large real $x$ |
| `Paper1.nonconvergence` | $P(x)\log x/x^{1/3}$ has no finite limit |
| `Paper1.critical_upper` | Upper bound of order $x^{1/3}/(\log x)^2$ at $7/9$ |
| `Paper1.concentration_iff` | A fixed positive fraction of the global order occurs arbitrarily far out exactly for $\theta>7/9$ |
| `Paper1.profile_bounds` | Uniform power bounds for all $\theta\ge5/9$ |
| `Paper1.profile_limit` | Logarithmic growth exponent $\min(\theta-4/9,1/3)$ at each such $\theta$ |

[`W`](Erdos470Card.lean) counts ordered pairs at one exponent.
[`P`](Erdos470Size.lean) counts distinct integers in the two-prime family across
positive exponents. The [profile](Erdos470Profile/Maximum.lean) maximizes
$P(x)-P(x-x^\theta)$ over $X/16\le x\le X$.

## Melfi's second conjecture

[Melfi, JNT 147 (2015), p. 513](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content#page=6)
uses $(w_{i+1}-w_i)/w_i$. [The gap proof](Erdos470RelativeGaps.lean) uses
`Nat.nth PrimitiveWeird`, indexed from zero. The [short-interval count](Erdos470ShortIntervals.lean)
gives two distinct family members $a<b$ in each sufficiently late cluster.
If $a=w_i$, then $w_{i+1}\le b$ even when other primitive weird numbers intervene.
Since $a>X_k-X_k^{4/5}\ge X_k/2$, the relative gap is at most $2X_k^{-1/5}$.
The left endpoints tend to infinity, giving arbitrarily large such indices.
Nonnegativity gives the reverse liminf inequality. Paper I stops at the liminf.

## The local mean square

`local_mean_square` is Theorem 2 of the paper. The points to check are the following.

* **Scale.** [`PrimeWindows.parameter`](Erdos470MeanSquare.lean) takes the real floor
  $n=\lfloor(k/3)^{1/10}\rfloor$ with real division inside the root.
  The length uses integer division in $h=2^{\lfloor k/3\rfloor+n}$.
  The proof shows $3n^{10}\le k<3(n+1)^{10}\le6n^{10}$ eventually.
  `geometry` proves that $D=2^{k+2}/h$ is exact and $h\le D$ there.
* **Windows.** Writing $X=2^{k+2}$, `starts_iff` identifies the integer starts
  with the inclusive natural interval $[X-D,X+D-h]$. The last start is included.
  [`Wide470.P w h`](Erdos470Local.lean) counts primes in $[w,w+h)$.
  The denominator is the actual cardinality $2D-h+1$.
* **Weights.** The weighted correlation includes windows crossing the endpoints.
  The adjoint identity and nonnegativity allow restriction to full windows.
  There $|\log p-\log X|\le 2D/X$ and at most $h$ primes occur, so
  `compare_window` bounds the difference of the two unnormalized errors by 2.
  If the weighted sum is at most $cDh^2$, `meanSquare_le` bounds the stated
  unweighted mean square by $2c+8/h^2$. Both terms vanish for the polynomial bound.
* **Quantifiers.** A bound with a fixed coefficient does not give the limit.
  [`Local470.k`](Erdos470Local.lean) first selects a failure of existence or
  the fixed variance estimate in $[3\cdot2^{64}n,\max(6\cdot2^{64}n,6n^{10})]$.
  If there is none, it tests failure of the decaying estimate on the intersection
  with $[3n^{10},6n^{10}]$, eventually the entire polynomial block.
  The [sieve estimate](Erdos470Energy.lean) retains its dependence on the depth
  $b=\lfloor\lfloor k/3\rfloor/32\rfloor$. On the smaller block $64b\ge n^{10}$.
  [`Mode.variance_decay`](Erdos470Quadratic.lean) then yields the decaying
  coefficient. Excluding both kinds of failure gives simultaneous bounds.
  The original [`uniform_variance`](Erdos470Pairs.lean) remains available for
  the pair-count argument.
* **Proof route.** Lean retains the discrete analytic estimates and matching
  construction. The all-exponents theorem uses the existing variance criterion.
  The manuscript's continuous Fourier argument and its separate deduction from
  Theorem 2 are outside this verification.

## Verification

See [VERIFICATION.md](VERIFICATION.md) for the dependency revisions, the recorded kernel results and instructions for exporting both modules.
