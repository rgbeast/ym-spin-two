# Explicit momentum profile

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Profile.lean](Profile.lean) constructs the uncut profile used by
[Cutoff.lean](Cutoff.lean). The main theorem is `SpinGap.Operator.fourier_gap`.

Write $x=(p_L,p_R)$, $E=(p_L^0+p_R^0)/2$ and
$u=\mathbf p_L-\mathbf p_R$. For the normalized smooth kernel $φ$ of
[Moment.lean](Moment.lean), the lemma `Profile.product_value` identifies

$$g_{s,q,r}(x)=e^{-(s-4)E}r^{-3}φ((u-qe_1)/r).$$

## Verified estimates

For every $K\ge0$ there is $D_K\ge0$ such that for $0\le j\le K$,
$s\ge5$, $0<r\le1$ and all real q,

$$\|D^j g_{s,q,r}(x)\|\le D_K s^K r^{-K-3}e^{-(s-4)E}.$$

The affine inner maps have vanishing derivatives above first order.
The real exponential equals each of its scalar derivatives. Compact
support bounds the kernel derivatives globally. The product estimate
sums the binomial terms, using $s^i\le s^K$ and
$r^{-3-j+i}\le r^{-3-K}$ for $0\le i\le j\le K$.
All derivatives vanish when $|u_1-q|>r$, by support inclusion for
iterated Fréchet derivatives. This establishes both derivative requirements
of `HeatProfile` directly.

## Remaining spectral input

`FourierSpectrum` requires one tempered distribution W annihilating Schwartz
tests which vanish locally at each point of the enclosing spectral set.
For sufficiently large s, the pairing of W with the width-one cutoff times
the displayed profile must equal the spatial Fourier average for every q
and $0<r\le1$. The widths of the spectral cutoff and the averaging kernel
are independent parameters.

The lemma `HeatProfile.width_independent` uses local equality of tests to
transfer this identity to every required cutoff width. The [pairing module](PAIRING.md) proves the width-one identity from a weak spatial representation with spectral support. [Exchange](EXCHANGE.md) and [Waves](WAVES.md) derive the weak representation from component readings. [Universal.lean](Universal.lean) assembles these data for a total family of words. See [compiler output](profile-check.txt).
