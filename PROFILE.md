# The concentration profile for the two-prime family

Let $P(x)$ count distinct primitive weird integers $2^kpq\le x$ with $k\ge1$ and primes $2<p<q$. To study the largest local count at a given scale, put

$$
\Delta_\theta(x)=P(x)-P(x-x^\theta),\qquad
F_\theta(X)=\max_{X/16\le x\le X}\Delta_\theta(x).
$$

The [definition in Lean](Erdos470Profile/Maximum.lean) takes the supremum of a bounded set of natural numbers. The lemma `Profile.attained` proves it is a maximum for $X\ge0$. The window length depends on the endpoint $x$.

## Result

Write $a(\theta)=\min(\theta-4/9,1/3)$. For every $\varepsilon>0$, there is an $X_0$ such that

$$
X^{a(\theta)-\varepsilon}\le F_\theta(X)\le X^{a(\theta)+\varepsilon}
\quad\text{for all } X\ge X_0\text{ and all }\theta\ge5/9.
$$

The threshold in $X$ is uniform in $\theta$. In particular, for each fixed $\theta\ge5/9$,

$$
\lim_{X\to\infty}\frac{\log F_\theta(X)}{\log X}
=\min\left(\theta-\frac49,\frac13\right).
$$

The [final Lean module](Erdos470Profile.lean) proves both statements as `Erdos470.concentration_profile` and `Erdos470.concentration_profile_limit`.

| Window power $\theta$ | Power of the maximum |
| --- | --- |
| $5/9$ | $1/9$ |
| $2/3$ | $2/9$ |
| $3/4$ | $11/36$ |
| $7/9$ and above | $1/3$ |

At $7/9$ the [earlier upper bound](CONCENTRATION.md) still gives a saving of two logarithms relative to $X^{1/3}$. The profile determines powers and leaves room for such factors. The exact logarithmic order there and the profile below $5/9$ remain open in this development.

## A uniform interval estimate

The new [elementary upper bound](Erdos470Profile/Upper.lean), `Erdos470.P_profile_upper`, holds for all sufficiently large real $x$ and every $0\le H\le x^{7/9}$.

$$
P(x)-P(x-H)\le 10^{14}\left(x^{1/9}+\frac H{x^{4/9}}\right).
$$

The proof uses the necessary residue conditions for weirdness and a count of lattice points. It needs no estimate for the distribution of primes.

Take $8^K\le x<8^{K+1}$. Every contributing exponent satisfies $k\le K$. Fix one such $k$ and put

$$
T=2^k,\quad M=2T-1,\quad Y=2^{\lfloor k/3\rfloor},\quad
D=8^{K-k},\quad V=\frac{HT}{8^K}.
$$

Then $Y^3\le M\le 16Y^3$, $V\le64Y$, and $T^2DV=H$. We have $M<p<2M$, $MD/16\le q\le 8MD$ and the products $pq$ at this exponent have diameter at most $MDV$.

The target of [`Profile.single_exponent`](Erdos470Profile/Rows.lean) is $O(Y+Y^2V)$. The [label counting lemmas](Erdos470Profile/Labels.lean) bound a finite set by the number of possible integer labels times a bound on the number of points with each label.

### From the residue rows to lines

The [residue obstruction](Erdos470Upper/Residues.lean) gives $p=M+r$, $0<r<M$, and

$$
Mp=rq+Lp+b,\qquad 0<b<r.
$$

In particular $rD\le32M$. For fixed $p$, the interval for $q$ has length at most $DV$. The first quotient $L$ thus varies over $O(1+V)$ integers, each determining at most one $q$. If $D>Y^2$ then $r=O(Y)$, giving the target already.

Suppose $D\le Y^2$. The [row count](Erdos470Profile/Rows.lean) first handles $L\le Y+8D$. This includes every run with just one row, since $Lp<q$ in that case.

* For two gaps $r\le s\le M/2$, the identity
  $$
  M(M+r)^2s-M(M+s)^2r=M(s-r)(M^2-rs)
  $$
  gives a lower bound of order $M^3(s-r)$. The residue equation and product diameter bound the left side above by $rsMDV+(L+1)p^2s$. Hence $s-r=O(Y)$. Counting partners for each first prime suffices.
* For $r>M/2$, one has $D\le64$. The identity $M(p+q)=pq+Lp+b$ then confines $p+q$ to $O(Y)$ values. When $q-p\ge Y^2$, two different products with the same sum are separated by at least $Y^2$. This gives $O(1+YV)$ choices per sum. The remaining pairs lie close to $q=p$.

For larger $L$, there is a longer run with integral step $\ell$ and last row $J\ge1$. The last remainder $c$ satisfies $Jq+c=J\ell p+b$ with $0<c<r$. Since $L\le2J\ell$ and $\ell r\le2M$,

$$
|q-\ell p|<r/J\le4M/L\le64Y^2.
$$

The step is comparable to $D$. Moreover $|pq-\ell M^2|\le1000M^2$ by $p-M=r$ and $rD\le32M$. The product diameter is $O(M^2)$ here, so only a bounded number of steps can occur. The same count includes the remaining pairs near $q=p$ with $\ell=1$.

### Lattice count at fixed step

Use the integer label $a=\ell p+q$ and the distance $d=|q-\ell p|$. The [lattice proof](Erdos470Profile/Lattice.lean) uses the identity

$$
a^2=4\ell pq+d^2.
$$

For $d\le YD$, we also know $d\le64Y^2$, so $d^2\le64Y^3D$. Because $a\gg MD$, there are $O(1+DV)$ labels. For each label, the two distance bounds give $O(\min(Y,Y^2/D))$ first primes. Their product is $O(Y+Y^2V)$.

For the other distances take $R\le d\le2R$ with $YD\le R\le64Y^2$ and separate the signs of $q-\ell p$. The tag identity gives $O(1+DV+R^2/(MD))$ labels. At fixed label, one bound on the number of first primes comes from the distance range. A second comes from the product difference

$$
pq-p'q'=(p-p')(q-\ell p')
$$

and $|q-\ell p'|\ge R$ on a common side. The resulting count is

$$
\ll \left(1+DV+\frac{R^2}{MD}\right)
\left(1+\min\left(\frac RD,\frac{MDV}{R}\right)\right)
\ll R(1/Y+V)+\frac{MDV}{R}.
$$

For the term containing $DV$ use $R/D$ in the minimum. For the term containing $R^2/(MD)$ use $MDV/R$. Doubling $R$ makes the first part a geometric sum controlled by the largest radius and the second part a geometric sum controlled by the smallest. This gives $O(Y+Y^2V)$ for the full range.

### Summing and reading off the exponent

Summing $Y$ over $k\le K$ costs $O(x^{1/9})$. The sum of $Y^2V$ is $O(Hx^{-4/9})$. Covering the set of integers in $(x-H,x]$ by the images of the pair sets proves the interval estimate, even if a cover is redundant.

For $5/9\le\theta\le7/9$, the second term with $H=x^\theta$ dominates the first. For $\theta\ge7/9$ the global cube-root upper bound suffices. The resulting [upper estimate for the maximum](Erdos470Profile/Bounds.lean) is $F_\theta(X)\le10^{15}X^{a(\theta)}$.

## The lower bound by subdivision

Fix $\varepsilon>0$ and choose $\delta=\min(\varepsilon/2,1/100)$. Put $\alpha=7/9+\delta$ and $t=\min(\theta,7/9)$. The [cluster theorem](CONCENTRATION.md) supplies a positive $c_\delta$ with

$$
P(w)-P(w-w^\alpha)\ge c_\delta w^{1/3}/\log w
$$

for every sufficiently large $w=2^{3k+4}$. Consecutive endpoints differ by a factor of eight, so every sufficiently large $X$ has such a $w$ in $(X/8,X]$. Because $\alpha\le4/5$, the cluster starts at or above $w/2$, hence at or above $X/16$.

The [subdivision argument](Erdos470Profile/Maximum.lean) uses steps of length $X^t/16$. At each relevant endpoint $y$, this length is at most $y^\theta$. At most $17X^{\alpha-t}$ steps suffice, each contributing at most $F_\theta(X)$. Consequently

$$
F_\theta(X)\gg_\delta \frac{X^{1/3-\alpha+t}}{\log X}
=\frac{X^{a(\theta)-\delta}}{\log X}.
$$

The spare power $X^{\varepsilon-\delta}$ absorbs the logarithm and the constant uniformly in $\theta$. This proves a lower bound at every sufficiently large scale while allowing the maximizing endpoint to vary.

## Verification

`lake build +Erdos470Profile.Upper` builds the upper estimate alone. See [VERIFICATION.md](VERIFICATION.md) for the kernel checks of the complete proof.
