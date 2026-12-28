# How many prime pairs work at a given exponent?

Write $W(k)$ for the number of ordered pairs of primes $2<p<q$ such that $2^kpq$ is primitive weird. The quantitative result is

$$
\exists K\;\forall k\ge K,\qquad W(k)\ge 2^{-108}\frac{2^k}{k}.
$$

The constant is explicit and chosen for convenience. The argument gives no numerical threshold $K$. It covers powers of two. It makes no claim for arbitrary bases with $\sigma(m)=2m-1$.

## Lean statements

All names in this table are in the namespace `Erdos470`.

| Declaration | What it establishes |
| --- | --- |
| [`Counting.one_scale`](Erdos470Counting.lean) | A bound for distinct pairs at a single scale assuming the variance bound there |
| [`uniform_variance`](Erdos470Pairs.lean) | One threshold for all exponents in each sufficiently large block |
| [`Counting.many_of_uniform_variance`](Erdos470Scales.lean) | A finite set of pairs of the required size for every sufficiently large exponent, given this uniform estimate |
| [`primitiveWeird_pair_count`](Erdos470Pairs.lean) | The same finite witness sets with the analytic inputs discharged |
| [`primePairs_finite`](Erdos470Card.lean) | Finiteness of the full set of prime pairs at every exponent |
| [`W_lower_bound_nat` and `W_lower_bound`](Erdos470Pairs.lean) | The bound on the full count, first with the denominator cleared and then over the reals |

## From the selected exponent to a uniform estimate

Set $A=2^{64}$. For each $n$ the [selector](Erdos470Local.lean) chooses a failure of existence or of the variance bound in $[3An,\max(6An,6n^{10})]$ if one exists. Otherwise it tests the [decaying estimate for Paper I](PAPER1.md) on the polynomial block within this range, choosing the left endpoint of the full range if neither test finds a failure. This range includes the block $[3An,6An]$ used for the pair count. The additional exponents allow the [concentration argument](CONCENTRATION.md) to choose smaller ratios of $n$ to $k$. Once the selected exponent satisfies both conclusions, no exponent in that block can fail. The order of quantifiers is crucial. A single $n_0$ works for **every** $n\ge n_0$ and **every** $k$ in its block.

Write $t=\lfloor k/3\rfloor$, $X=2^{k+2}$, $S=2^{k+1}-1$, $h=2^{t+n}$, $u=2^{k-2(t+n)-36}$ and $D=2^{38}uh$. Then $Dh=X$. The sieve uses $y=2^{t-4n}$ and $Y=2^{t+2n}$, so $YyY=2^{3t}\le 2^k$. The width satisfies $2^nh\le D$ uniformly.

For a start $a$, let $E(a)$ denote the sum of the centered prime weights over $[a,a+h)$. The weight on $[X-D,X+D)$ is $\mathbf{1}_{i\text{ prime}}\log i-1$ for $i\ge 1$, and the weight vanishes outside that region. In particular a window wholly inside the region has

$$
E(a)=\sum_{a\le p<a+h,\ p\ \mathrm{prime}}\log p-h.
$$

The [adjoint identity](Erdos470Local.lean) expresses the correlation in the analytic proof as $\sum_{0\le a<X+D}E(a)^2$. We need an upper bound of $2^{-30}Dh^2$ for this sum.

The [exceptional set in the sieve](Erdos470Sieve.lean) consists of integers in $[X-2D,X+D+h)$ whose least prime factor is strictly between $y$ and $Y$. The change from the first version of the proof is that this set can now cost a small **fixed** fraction of $D$. With $b=\lfloor t/32\rfloor\ge 2^{59}n$, [the rough-number estimate](Erdos470Rough.lean) and $\log X\le 224b$ give

$$
(\log X)\,\#\mathrm{thin}\ \le\ (224b)(6n)\frac{3456D}{b^2}
\le \frac{567}{2^{46}}D\le 2^{-34}D.
$$

[The remaining sieve and endpoint errors](Erdos470Energy.lean) cost at most $33D/n^7$ and the mean costs at most $11D/n^7$. [The quadratic argument](Erdos470Quadratic.lean) therefore bounds the sum of squared deviations by $(2^{-34}+44/n^7)Dh^2$, eventually at most $2^{-30}Dh^2$. The [prime-sum reduction](Erdos470Quantitative.lean) obtains the required quadratic input through [Mellin](Erdos470Mellin.lean) and [Bounds](Erdos470Bounds.lean). [The final module](Erdos470Pairs.lean) supplies the two estimates via the same Dirichlet nonvanishing theorem as the original proof.

## Counting without multiplicity

The [geometric matching](Erdos470Local.lean) uses $2u$ indices $1020u\le j<1022u$. Set $V=2048h$ and $z_j=\lfloor\sqrt{2jS+j^2}\rfloor$. For each index use only the translates $0\le i<V$. Their left and right windows have length $h$ and respective starts

$$
2S+j-z_j+1-i-5h,\qquad 2S+j+z_j+i+2h.
$$

The lemma `Fold470.pair` guarantees that **every** prime in the left window works with **every** prime in the right one. Call a translate successful if both windows contain at least $h/(2(k+3))$ primes.

1. A selected window containing fewer than $h/(2(k+3))$ primes contributes at least $h^2/4$ to the variance because each prime weighs at most $k+3$. Thus at most $4\cdot2^{-30}D=1024uh$ starts are poor. If an index has no successful translate, charge one poor start for each of its $V$ translates. The map in `debit_inj` is injective even across indices, leaving at least $u$ successful indices among the $2u$ available.
2. Choose **one** successful translate per surviving index. Each Cartesian product supplies at least $h^2/(4(k+3)^2)$ pairs. For $r_j=2S+j+z_j$, the right window lies in $[r_j-V,r_j+2V)$. These intervals are disjoint for distinct indices. Since $2^k=2^{36}uh^2$, one scale contributes at least $2^k/(2^{38}(k+3)^2)$ pairs.
3. At fixed $k$, the larger prime of each constructed pair lies in the band $8000Vu\le q-2S\le9000Vu$. Increasing $n$ by one halves $Vu$, so the bands are disjoint. For $d=\lfloor k/(6A)\rfloor$, every integer $d<n\le2d$ has $3An\le k\le6An$. For sufficiently large $k$ these $d$ scales all qualify. Using $k\le16Ad$ and $(k+3)^2\le4k^2$ gives the stated constant.

## Why the full count is finite

[`W`](Erdos470Card.lean) uses `Set.ncard`, which returns zero on infinite sets. Finiteness therefore matters. Abundance bounds $p\le 2\cdot2^{k+1}$ by the divisor-sum estimate in the original proof. Put $a=2^kp$. Any subset of the proper divisors of $a$ summing to $a$ could be multiplied by $q$ to contradict weirdness of $aq$. Primitivity excludes a weird cofactor, so $\sigma(a)<2a$. Abundance of $aq$ now gives

$$
q\le (2a-\sigma(a))q < \sigma(a)<2a.
$$

Both primes are bounded in terms of $k$ alone. The finite witness sets can therefore be compared directly with $W(k)$.

## Verification

See [VERIFICATION.md](VERIFICATION.md) for the build commands and the kernel checks of the complete proof.
