# Recovering pointwise estimates from momentum averages

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Moment.lean](Moment.lean) implements the passage used in Lemma 10 of the
[continuum criterion](https://github.com/JHollenb/physics-commons-results/blob/1ea97df7f0575841cb8b8a5344927349856627cc/PC-141/continuum-criterion.md)
by dyadic extrapolation. Write $R(q)=\sqrt{m^2+q^2/4}$.
For one smooth kernel supported in the unit cube with integral one, use

$$A_s(q,r)=\int \varphi(y)\widehat a_s(qe_1+r y)\,dy.$$

The Lean definition uses iterated integrals. The lemma `smooth_zero` gives
$A_s(q,0)=G_s(q)$. The kernel can have nonzero higher moments.

## Inputs

For each compact set of real q, assume the following uniform estimates for
all sufficiently large s.

* For each n there is a polynomial in r of degree at most n with constant term
  $G_s(q)$ and error at most $Cs^P r^{n+1}$ for $0<r\le1$. Its coefficients
  may depend on s and q.
* For each $η>0$ and some $ρ>0$, assume
  $r^N |A_s(q,r)|\le Cs^P\exp(s(η-R(q)))$ for $0<r\leρ$.
  The loss N is fixed before choosing n. Constants may differ between inputs.

## Verified implication

If a polynomial p of degree at most n is bounded by B at $2^j$ for
$j=0,\ldots,n$, then $|p(0)|\le3^n B$. For $n\ge1$ the polynomial
$2^n p(x)-p(2x)$ loses its top degree. Its constant term is multiplied by
$2^n-1$, and its sample bound grows by at most $2^n+1$. Their ratio is at
most three. This proves the induction in `dyadic_control`.

Apply this to the Taylor polynomial evaluated at $r x$. For target error
$ε>0$ choose $δ=ε/(4(N+1))$ with N from the distribution bound at $η=ε/8$.
Take $nδ>\sup R$ on the compact set and $r=e^{-sδ}$. The finitely many
radii $2^j r$ eventually fit inside both allowed intervals. Polynomial factors
are absorbed by small exponential losses. Both the remainder and the average
are bounded by $\exp(s(ε/2-R(q)))$. The remaining factor $2\cdot3^n$ is
absorbed by $\exp(sε/2)$. Thus `Averages.axis` gives the uniform pointwise
rate and `Smearing.window` supplies the [Ward module](WARD.md).

The proof assumes the Taylor estimate and the distribution estimate.
The [Taylor module](TAYLOR.md) derives the first estimate from spatial moment bounds. The [profile](PROFILE.md), [smooth cutoff](CUTOFF.md) and [support](SUPPORT.md) modules derive the second from the distribution and its pairing with localized tests. Section 6 of the [paper](submission/proof.md) gives the interpolation argument.
