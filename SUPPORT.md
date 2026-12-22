# From a localized finite-order representation to spectral decay

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Support.lean](Support.lean) proves `SpinGap.Operator.localized_gap` by supplying
the distribution estimate of [Taylor.lean](Taylor.lean). The construction
uses a fixed tube width for each desired accuracy.

## Exact representation assumed

For each $0<τ\le1$ assume a linear functional on a subspace of complex
functions indexed by i. Each index contains a mean energy E and a longitudinal
transfer t within τ of the corresponding coordinates of an allowed pair.
Thus some $e,f\ge0$ and $p,p'$ satisfy

$$e^2\ge m^2+p^2,\quad f^2\ge m^2+(p')^2,\quad
|E-(e+f)/2|\le τ,\quad |t-(p-p')|\le τ.$$

The index also specifies a transverse transfer v and a bounded profile H
supported in the unit cube with $|H|\le1$. For large s, all real q and
$0<r\le1$, the action on the following data equals the actual Fourier
average defined in [Moment.lean](Moment.lean).

$$V_i=s^{j_i}r^{-k_i}e^{-(s-4)E_i}
 H_i((t_i-q)/r,v_i/r),\qquad j_i\le P,\quad k_i\le N.$$

The action is bounded by $C B$ whenever $(2+E_i)^N |V_i|\le B$ for all i,
for any input in its domain. The same functional and orders work for all
s, q and r at this width. A subspace allows relations among the components.

## What Lean proves

Set $R(q)=\sqrt{m^2+q^2/4}$ and $τ=\min(1,η/2)$. For $r\le τ$ a nonzero
term forces $|q-t|\le r$. The pair-energy inequality and the Lipschitz
estimate from [Ward.lean](Ward.lean) imply

$$E\ge R(q)-τ-(r+τ)/2\ge R(q)-η,\qquad E\ge-1.$$

There is a uniform A with $(2+E)^N\le A e^E$ for $E\ge-1$.
If $R(q)\le M$ on the given compact set, then for $s\ge5$

$$(2+E)^N e^{-(s-4)E}\le A e^{5M} e^{s(η-R(q))}.$$

Applying the functional to $r^N V$ removes all negative powers of r.
This proves the uniform bound required by `SpectralAverage.distribution`.
The tube width is fixed before taking s large. The constants and orders
may depend on that width.

## Relation to the physical argument

The input is motivated by (I2) and Lemma 7 of the
[continuum criterion](https://github.com/JHollenb/physics-commons-results/blob/1ea97df7f0575841cb8b8a5344927349856627cc/PC-141/continuum-criterion.md).
A fixed smooth cutoff around the spectral support should give bounded
cutoff derivatives. Differentiating the heat factor gives powers of s,
and differentiating the scaled kernel gives inverse powers of r.
One can index terms separately and absorb fixed profile normalizations
into the functional. The full momentum weight must also be controlled
by the energy on that tube.

The [Schwartz module](SCHWARTZ.md) derives this representation from continuity and identities for the test derivatives. The [cutoff module](CUTOFF.md) constructs a smooth cutoff and offers a direct route using derivative bounds. The [profile module](PROFILE.md) proves the derivative estimates. The [pairing module](PAIRING.md) proves the Fourier identity assuming a weak spatial representation. The [reflection](SLAB.md)
and [Ward](WARD.md) hypotheses and the family of words approaching the gap
are unchanged. See the [compiler output](support-check.txt).
