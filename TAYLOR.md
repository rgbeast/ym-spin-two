# Uniform Taylor estimate for the momentum average

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Taylor.lean](Taylor.lean) derives the Taylor input of [Moment.lean](Moment.lean)
from the local and far-field estimates supplied by [Reflected](SLAB.md).
The entry point is `SpinGap.Operator.average_gap`.

For a smooth kernel of mass one supported in the unit cube, write
$F(y,x)=φ(y)a_s(x)e^{-iqx_1}$ and $z(y,x)=-i y\cdot x$.
Then $|z|\le 3\|x\|_\infty$ on the support. The Taylor coefficients are

$$c_k(s,q)=\int F(y,x)\frac{z(y,x)^k}{k!}\,dy\,dx.$$

For each fixed k, the lemma `moments` gives an integrable majorant
$\|a_s(x)\|\|x\|_\infty^k\le s^P W_k(x)$ for all sufficiently large s.
Inside the fixed cube the local bound suffices. Outside it, the exponential
decay absorbs the polynomial by spending half the decay exponent.
Multiplication by $3^k|φ(y)|$ gives a product majorant independent of q.
This justifies the integrated coefficients and the use of Fubini.

For $|e^w|=1$ the scalar remainder is bounded by $C_n|w|^{n+1}$.
For $|w|\le1$ this follows from Mathlib's exponential series estimate.
For $|w|\ge1$ each Taylor term and the exponential are bounded by
$|w|^{n+1}$. Applying this to $w=rz$ and integrating gives

$$\left|\sum_{k=0}^n c_k(s,q) r^k-A_s(q,r)\right|
\le C s^P r^{n+1},\qquad c_0(s,q)=G_s(q).$$

The theorem `taylor_uniform` holds for all real q and all positive r,
with a threshold in s independent of both. The constants may depend on n,
the word and the kernel.

## Remaining inputs

The structure `SpectralAverage` requires a kernel and the distribution
estimate in [MOMENT.md](MOMENT.md). The latter controls small positive radii
with a fixed power loss. The [Support module](SUPPORT.md) derives it from a localized finite-order representation. The direct construction uses [Schwartz continuity](SCHWARTZ.md), a [cutoff](CUTOFF.md) and [profile estimates](PROFILE.md).
The reflected representation, the Ward data and the family of words
approaching the gap are still assumed. The theorem does not construct a
continuum Yang–Mills theory or prove positivity of its spin-two threshold.

See the [compiler output](taylor-check.txt) for the axiom lists.
