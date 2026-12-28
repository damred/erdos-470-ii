# Counting by size

For real $x$, [`P`](Erdos470Size.lean) is the cardinality of the set of positive integers $m\le x$ that are primitive weird and can be written as $2^kpq$, where $k\ge 1$ and $2<p<q$ are primes. It counts each integer once. Write

$$
X_k=2^{3k+4},\qquad Y_k=X_k-X_k^{4/5},\qquad c=\frac{\log 2}{2^{111}}.
$$

All four statements appear in [Erdos470ShortIntervals.lean](Erdos470ShortIntervals.lean) in the namespace `Erdos470`.

| Theorem | Conclusion |
| --- | --- |
| `short_interval_count_nat` | $2^k\le 2^{108} k (P(X_k)-P(Y_k))$ for every sufficiently large $k$ |
| `short_interval_count` | $P(X_k)-P(Y_k)\ge c X_k^{1/3}/\log X_k$ for every sufficiently large $k$ |
| `P_lower_bound` | $P(x)\ge c x^{1/3}/\log x$ for every sufficiently large real $x$ |
| `P_no_limit` | For every real $L$, the function $P(x)\log(x)/x^{1/3}$ fails to tend to $L$ |

The lower constants are explicit and the thresholds are unspecified. The [matching upper bound](UPPER_BOUND.md) now gives eventual boundedness of the normalized count. The [two-sided theorem](Erdos470Order.lean) combines the bounds.

The [sharp concentration theorem](CONCENTRATION.md) extends the local lower bound to every fixed power $\theta>7/9$, with a constant depending on $\theta$. It also proves a uniform upper bound smaller by a logarithmic factor at $\theta=7/9$.

## How the proof works

1. [Counting](Erdos470Counting.lean) keeps the common translate and the two windows associated with each prime pair. [Scales](Erdos470Scales.lean) retains those data through the disjoint union. The original conclusions remain available by forgetting the window positions.
2. [Clusters](Erdos470Clusters.lean) bounds the product directly. With $T=2^k$ and window length $h=2^{\lfloor k/3\rfloor+n}$, the opposite shifts cancel in the sum of the primes. The inequalities $p+q<8T\le p+q+4h$ and $(q-p)^2\le96hT$ give $0<X_k-Tpq<64T^2h$. The range of $n$ gives $64T^2h\le X_k^{4/5}$.
3. [Size](Erdos470Size.lean) cancels $2^k$ and uses prime divisibility and ordering to show injectivity at fixed $k$. The image lies in the difference of the two finite sets defining $P(X_k)$ and $P(Y_k)$. This gives the bound on distinct integers even though the count also includes other exponents.
4. [Growth](Erdos470Growth.lean) uses $X_{k+1}=8X_k$ and monotonicity of $P$ to pass from the short intervals to every large cutoff. For $F(x)=P(x)\log(x)/x^{1/3}$ it proves

   $$
   c \le F(X_k)-F(Y_k)\left(\frac{Y_k}{X_k}\right)^{1/3}.
   $$

   Here both terms use the same cube-root denominator and $\log Y_k\le\log X_k$. Both endpoints tend to infinity and $Y_k/X_k=1-X_k^{-1/5}$ tends to one. Any finite limit of $F$ would make the right-hand side tend to zero.
5. [ShortIntervals](Erdos470ShortIntervals.lean) supplies the simultaneous variance estimate proved in [Pairs](Erdos470Pairs.lean), discharging the analytic input.

## Verification

See [VERIFICATION.md](VERIFICATION.md) for the build commands and the kernel checks of the complete proof.
