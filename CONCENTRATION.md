# The critical interval exponent is 7/9

Let $P(x)$ count distinct primitive weird integers $2^kpq\le x$ with $k\ge1$ and primes $2<p<q$. For real $\theta$ and $x>1$ put

$$
\Delta_\theta(x)=P(x)-P(x-x^\theta).
$$

The interval is open at its left endpoint and closed at its right endpoint. The [global theorem](Erdos470Order.lean) gives $P(x)\asymp x^{1/3}/\log x$. How short can an interval be and still contain a positive fraction of that many integers?

The [Lean equivalence](Erdos470Concentration.lean) answers this question for power lengths. For each fixed real $\theta$,

$$
\left(\exists c>0\ \ \forall X\ \ \exists x\ge X,\quad
\Delta_\theta(x)\ge c\,\frac{x^{1/3}}{\log x}\right)
\quad\Longleftrightarrow\quad
\theta>\frac79.
$$

Two estimates give the strict inequality at the threshold.

| Theorem in the namespace `Erdos470` | Bound | Where it holds |
| --- | --- | --- |
| [`P_critical_upper`](Erdos470Critical/Upper.lean) | $\Delta_{7/9}(x)\le Cx^{1/3}/(\log x)^2$ | Every sufficiently large real $x$ |
| [`P_supercritical_lower`](Erdos470Concentration.lean) | $\Delta_{7/9+\varepsilon}(X_k)\ge c_\varepsilon X_k^{1/3}/\log X_k$ | Each fixed $\varepsilon>0$ and all sufficiently large $k$, with $X_k=2^{3k+4}$ |

[`P_subcritical`](Erdos470Critical.lean) applies the upper bound simultaneously to every $\theta\le 7/9$ by monotonicity. The extra factor $1/\log x$ tends to zero. The result determines the critical power. It leaves the optimal logarithmic factor at the endpoint open.

The [concentration profile](PROFILE.md) also determines the power of the maximum over $X/16\le x\le X$ for all $\theta\ge5/9$. At $\theta=7/9$, that maximum has size $X^{1/3+o(1)}$, which is compatible with the logarithmic saving above.

## Why this power appears

Put $T=2^k$. The [prime windows](Erdos470Clusters.lean) have length $h=2^{\lfloor k/3\rfloor+n}$, and their opposite shifts cancel to first order in the product. They give

$$
0<16T^3-Tpq<64T^2h.
$$

Ignoring constants, the width is $T^{7/3}2^n$. Since $X_k=16T^3$, the factor $T^{7/3}$ corresponds to $X_k^{7/9}$. The construction needs many scales $n$. The upper bound must also control pairs that the construction never produces.

## The upper bound for the full family

Choose $8^K\le x<8^{K+1}$. Each contributing exponent satisfies $k\le K$. At fixed $k$, write

$$
M=2^{k+1}-1,\qquad Y=2^{\lfloor k/3\rfloor},\qquad D=8^{K-k}.
$$

For $31K\le32k$ and $K\ge1000$ we have $128D^2\le Y$ and $Y^3\le M\le8Y^3$. [The interval comparison](Erdos470Critical/Upper.lean) gives $MD/16\le q\le8MD$ and $|pq-p'q'|\le64YMD$ for any two pairs at this exponent.

### Localizing the smaller prime

The [residue obstruction](Erdos470Upper/Residues.lean) gives $p=M+r$ with $0<r<M$ and

$$
Mp=rq+Lp+b,\qquad 0<b<r.
$$

[The geometry argument](Erdos470Critical/Geometry.lean) separates two ranges of the first quotient $L$.

* **Small quotients.** All pairs with $L\le Y$ fit in one interval of first primes of diameter $O(Y^2/D)$. For gaps $r\le s$ the key inequality is
  $$
  M^3(s-r)^2+M(M+s)^2rs\le M(M+r)^2s^2.
  $$
  Subtracting the left side from the right gives $Mr(s-r)(M^2-s^2)\ge0$. This retains a quadratic bound even near $r=M$, where a first derivative estimate degenerates. The product diameter and the bound on $L$ give $M^3(s-r)^2\le2056YM^2s^2$. Now use $sD\le32M$ and $M\le8Y^3$.
* **Large quotients.** A pair with $L>Y$ has a longer residue run of step $\ell$ with $D/64\le\ell\le9D$. Put $U=\ell r+L$ and let $J$ be the last row index. The [endpoint estimate](Erdos470Upper/Progressions.lean) and the run constraints give $J^2\ell^2\le16M$ and $J\ell^2|M-U|\le8M$. Since $Y<L\le2J\ell$, these bounds yield $|\ell^2r-\ell M|\le160Y^2$. Thus each step costs an interval of diameter $O(Y^2/D^2)$ and there are at most $9D$ steps.

### Sieving and summing

For a fixed $p$ the product diameter confines $q$ to an interval of length $O(YD)$. [The two prime counts](Erdos470Critical/Sieve.lean) use $m=\lfloor K/120\rfloor$. The boxes are long enough for the rough-number sieve since $(8^m)^4\le Y$. Each prime count saves a factor of order $1/m$. Summing the small-quotient box and all step boxes costs

$$
\ll \frac{Y^2}{Dm}\frac{YD}{m}
 + D\frac{Y^2}{D^2m}\frac{YD}{m}
\ll \frac{2^k}{(K+1)^2}.
$$

For $32k<31K$ the [elementary estimate](Erdos470Upper/Elementary.lean) $W(k)\le68\cdot2^k(k+2)$ suffices. Here $K<32(K-k)$, so after multiplying by $(K+1)^2$ the loss is at most cubic in $K+1-k$. The [final sum](Erdos470Critical/Upper.lean) uses

$$
\sum_{k=0}^K 2^k(K+1-k)^3\le52\cdot2^K.
$$

Covering the set difference by the pair sets at each exponent gives the required bound on distinct integers. This direction only needs a cover.

## The lower bound at every larger power

Fix $\varepsilon>0$ and choose an integer $A\ge 6\cdot2^{64}$ with $1/A\le\varepsilon$. Set $d=\lfloor k/A\rfloor$. The [selector](Erdos470Local.lean) can now detect failures throughout $3\cdot2^{64}n\le k\le 6n^{10}$ for large $n$. The [sieve depth](Erdos470Energy.lean) follows the selected exponent, which keeps the exceptional-set estimate uniform. See the [variance calculation](QUANTITATIVE.md).

For all large $k$ each of the $d$ scales $d<n\le2d$ falls in that range. Indeed $3\cdot2^{64}n\le Ad\le k$ while $k<A(d+1)\le n^2$. The [disjoint union](Erdos470Scales.lean) keeps a scale index for each pair. The larger prime distinguishes scales, and ordered prime factorization distinguishes integers within one exponent. [The adjustable cluster proof](Erdos470Critical/Clusters.lean) gives a set of at least $2^k/(2^{41}Ak)$ pairs. Each lies in the claimed interval because $d\le\varepsilon k$ and

$$
2k+6+\lfloor k/3\rfloor+n \le (3k+4)(7/9+\varepsilon)
$$

once $d\ge5$. One admissible constant is $c_\varepsilon=(\log 2)/(2^{44}A)$. The proof supplies no numerical starting threshold.

## Verification

See [VERIFICATION.md](VERIFICATION.md) for the build commands and the kernel checks of the complete proof.
