# The order of growth of P(x)

For the [count by size](Erdos470Size.lean) there is an absolute $C>0$ such that, for every sufficiently large real $x$,

$$
\frac{\log 2}{2^{111}}\frac{x^{1/3}}{\log x}
\le P(x) \le C\frac{x^{1/3}}{\log x}.
$$

Here $P(x)$ counts **distinct primitive weird integers** $2^kpq\le x$ with $k\ge1$ and primes $2<p<q$. The [short-interval argument](SHORT_INTERVALS.md) also proves that $P(x)\log(x)/x^{1/3}$ has no finite limit.

| Lean declaration in `Erdos470` | Result |
| --- | --- |
| [`W_elementary_upper`](Erdos470Upper/Elementary.lean) | $W(k)\le68\cdot 2^k(k+2)$ |
| [`P_elementary_upper`](Erdos470Upper/Elementary.lean) | $P(x)\le136x^{1/3}(\log x+2)$ for $x\ge1$ |
| [`P_cuberoot_upper`](Erdos470Upper/Reduction.lean) | $P(x)\le 2{,}000{,}000 x^{1/3}$ for $x\ge1$ |
| [`P_upper_bound`](Erdos470Upper.lean) | $P(x)\le Cx^{1/3}/\log x$ eventually |
| [`P_two_sided`](Erdos470Order.lean) | Both bounds together, using [`P_lower_bound`](Erdos470ShortIntervals.lean) |

The size cutoff is important. The proof does not give a matching upper bound for the full count $W(k)$ at a single exponent.

## The elementary count

The [residue argument](Erdos470Upper/Residues.lean) begins with any pair counted at exponent $k$. Put $M=2^{k+1}-1$, $r=p-M$ and $E=\sigma(2^kpq)-2^{k+1}pq$. Deficiency of the cofactor $2^kp$ gives $r>0$, and $rq+E=Mp+M$.

If $E=iq+ap+c$ with all three coefficients in $[0,M]$, binary expansions give a set of distinct proper divisors summing to $E$. The complement would sum to the original integer. This rules out $E\le M$, gives $r<M$, and forces, for $0\le i\le J=\lfloor E/q\rfloor$,

$$
E=iq+a_i p+M+b_i,\qquad 0<b_i<r.
$$

Write $L=a_0$. Then $Mp=rq+Lp+b_0$, so $p$ and $L$ determine $q$. Split according to the number of rows.

- If $J=0$, then $Lp<q$ and $L+1\le 2M/r$. Counting the possible values of $L$ at each $r$ costs one harmonic sum.
- If $J\ge1$, the successive differences $a_i-a_{i+1}$ are constant because $2r<p$. Call the common step $\ell$. The last row gives $J\ell\le L<(J+1)\ell$. The coordinate $U=\ell r+L$ satisfies

$$
U\ne M,\qquad J\ell^2 |M-U|\le 8M.
$$

At fixed $\ell,J,U$, division recovers $r$ and then $L$, so there is at most one pair. Summing over the two sides of $M$ costs a harmonic sum in $J$ and a convergent sum in $\ell$. [The elementary estimate](Erdos470Upper/Elementary.lean) then covers every integer counted by $P(x)$ using the images of the pair sets for $k\le K$, where $8^K\le x<8^{K+1}$.

## One row and the size cutoff

For $J=0$, the relation $Mp=rq+Lp+b_0$ implies $Mp\le 3rq$. With $2^kpq\le x<8^{K+1}$ this yields

$$
2^k\le r\,2^{3(K-k)+5}.
$$

Only $O(K-k+1)$ dyadic gap intervals can contribute. Near $K$ these intervals are long enough to apply the [rough-number sieve](Erdos470Rough.lean) to $p=M+r$. For smaller exponents the elementary estimate suffices. The [sum over exponents](Erdos470Upper/Reduction.lean) uses

$$
\sum_{k=0}^K 2^k(K+1-k)^2\le12\cdot2^K.
$$

This already gives the desired order for the single-row contribution. For longer runs the [first sieve estimate](Erdos470Upper/SingleSieve.lean) uses the smaller of $J$ and $|M-U|$ as a label. Sieving only $p$ gives the intermediate cube-root bound for $P$.

## Two prime savings for longer runs

[Blocks](Erdos470Upper/Blocks.lean) takes $m=\lfloor k/3000\rfloor$ and $z=8^m$ for large $k$. The tail $\ell>z$ is small by the elementary count. For $\ell\le z$ and $H\le J<2H$ put

$$
A=\ell H,\qquad B=\left\lfloor\frac{8M}{H\ell^2}\right\rfloor.
$$

Then $L<2A$ and $|\ell r+L-M|\le B$. The two endpoints of the run force $J\le\ell+|M-U|$, hence $J^2\ell^2\le16M$ in this range.

**Long blocks.** If $H\ge 2z^4$, the first prime lies in an interval of length $O((A+B)/\ell)$. For fixed $p$, the spread of $L$ is at most $2\min(A,B)$ and the spread of $q+(\ell+1)L$ is at most 145. Thus the proof can cover the second primes by at most 291 arithmetic progressions. The [progression sieve](Erdos470Upper/Progressions.lean) uses the Chinese remainder theorem to translate the indices into the existing interval sieve. Averaging the shifts costs at most the number $\tau(\ell+1)$ of divisors of the step. The proof bounds $\sum_{\ell=1}^n\tau(\ell+1)/\ell^2$ by 16 for every $n\ge1$.

**Short blocks.** If $H<2z^4$, fix $L$. The second prime is the floor of

$$
F(r)=M-L+\frac{M(M-L)}r.
$$

The [joint sieve](Erdos470Upper/JointSieve.lean) interpolates periodic weights between neighboring integers. Two adjacent interpolants majorize the weight at the floor. A short horizontal translation preserving a first period can then average the second weight over its period, with an explicit error controlled by the Lipschitz bound.

[Curve](Erdos470Upper/Curve.lean) compares $F$ to its tangent on blocks of length $z^{250}$. The original [rotation lemma](Erdos470Quadrature.lean) supplies the translations unless the slope magnitude is close to a rational with small denominator. Monotonicity bounds the number of exceptional inputs. Together, the two cases give at most $1797N/m^2$ pairs on each interval of length $N$ satisfying the hypotheses of `Upper.Curves`.

Both ranges of $H$ now save two prime-density factors. The dyadic sum uses one of them. The resulting bound for all longer runs at exponent $k$ is $O(2^k/(k+1))$. Adding the one-row contribution and converting from $K$ to $x$ proves `P_upper_bound`.

## Verification

`lake build +Erdos470Upper` builds the upper bound alone. Its proof uses the elementary sieve and rotation lemmas, and its import chain does not use the GRH proof. See [VERIFICATION.md](VERIFICATION.md) for the kernel checks of the complete proof.
