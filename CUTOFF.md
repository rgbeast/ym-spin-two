# Smooth localization on a pair of four-momenta

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Cutoff.lean](Cutoff.lean) gives a direct route from a tempered distribution
to [the averaged Fourier estimate](TAYLOR.md). The main theorem is
`SpinGap.Operator.cutoff_gap`. It uses the finite-order theorem from
[Schwartz.lean](Schwartz.lean) and the energy bounds from [Support.lean](Support.lean).

## Construction and geometry

Let S be any subset of the eight-dimensional momentum space with the maximum
norm, and let $S_d$ be its open d-neighborhood. For $τ>0$ convolve the
indicator of $S_{τ/4}$ with a smooth bump of integral one supported in
the closed ball of radius $τ/8$. The normalization and convolution use
the same Haar measure. The result equals one on $S_{τ/8}$ and has closed
support contained in $S_{τ/2}$. No compactness of S is required.

The proof differentiates the compactly supported factor of the convolution.
At every order the bound follows by integrating its derivative norm against
the uniform bound one on the indicator. These bounds depend on the width
and derivative order. The width stays fixed as time increases.

In the application S is an enclosing set for pairs of physical momenta.
For each leg it requires $\|\mathbf p\|_\infty\le e$ and
$m^2+p_1^2\le e^2$. This enclosure retains exactly the inequalities needed
for the energy comparison. Within $S_{τ/2}$ the mean energy and longitudinal
transfer are within τ of the corresponding data of an allowed pair.

## Inputs and conclusion

The uncut profile $g_{s,q,r}$ is assumed smooth. For every finite order K
assume its derivatives through K vanish outside $|q-(p_1-p'_1)|\le r$ and obey

$$\|D^j g_{s,q,r}(x)\|\le D s^P r^{-N} e^{-(s-4)E(x)},\qquad
E(x)=(e+e')/2,\quad s\ge5,\quad 0<r\le1.$$

The product rule and vanishing of cutoff derivatives outside the tube give
all Schwartz bounds for the localized profile. The Lean definition
`HeatProfile.test` constructs that Schwartz function. The lemma
`HeatProfile.test_near` proves that it agrees locally with the original
profile at every point of the enclosing set. Assuming its pairing
with a fixed tempered distribution equals the Fourier average for large s,
`CutoffSpectrum.toAverage` proves the required exponential estimate.
This route avoids the separate row decomposition in `JetSystem`.

The [profile module](PROFILE.md) proves the bounds and localization for the heat factor times the scaled kernel. The [weak spatial representation](PAIRING.md)
and physical input from the reflected representation and Ward data remain
hypotheses. See the [compiler output](cutoff-check.txt).
