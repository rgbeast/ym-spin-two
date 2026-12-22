# From a weak spatial representation to the Fourier average

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Pairing.lean](Pairing.lean) proves `SpinGap.Operator.weak_gap`. It uses
Mathlib's inversion theorem on the Schwartz space over Euclidean three-space.
The earlier Fourier estimate is described in [PROFILE.md](PROFILE.md).

## Input

Let $E=(p_L^0+p_R^0)/2$ and $u=\mathbf p_L-\mathbf p_R$.
For an arbitrary complex Schwartz test h, put $H(x)=h(x/(2π))$.
The hypothesis `WeakSpectrum.weak` requires, for sufficiently large s, a
Schwartz test f on the two four-momenta which locally agrees at each point
of the enclosing spectral set with

$$e^{-(s-4)E}\int e^{+iu\cdot x} H(x)\,d^3x.$$

The same tempered distribution W must satisfy
$W(f)=\int a_s(x)H(x)\,d^3x$ for every such h with the chosen representative.
W is assumed to annihilate tests vanishing locally on the spectral set.
Thus its value is independent of the representative. The onset time is
uniform in h, which permits the test to depend on s.

## Verified Fourier calculation

Use $ψ(k)=r^{-3}φ((k-qe_1)/r)$, where $φ$ is the real compactly supported
smooth kernel of mass one. The proof constructs ψ as a Schwartz function.
Take h to be its Mathlib Fourier transform with phase $-2π i k\cdot y$.
The coordinate map from Euclidean space to the product of three real lines
preserves volume. The lemma `spatial_formula` proves

$$H(x)=\int φ(y)e^{-i(qe_1+ry)\cdot x}\,d^3y.$$

Translation invariance and the three-dimensional Haar scaling rule cancel
the factor $r^{-3}$. The existing spatial decay result gives integrability
of $a_s$. Fubini then gives $\int a_s H=A_s(q,r)$ in `average_eq`.

The opposite phase integral equals $(2π)^3$ times the inverse Mathlib
transform of h. By inversion it is $(2π)^3 ψ(u)$. Consequently the
distribution used by `FourierSpectrum` is $(2π)^3 W$. Near the spectral
set its width-one test agrees with the required product, by
`HeatProfile.test_near`. This proves `FourierSpectrum.pairing` for the
entire family of scaled kernels from the weak input.

## Scope

[Exchange.lean](EXCHANGE.md) derives the weak representation from pointwise
tests for the combined amplitude. [Waves and components](WAVES.md) supply
those tests from the individual component representations. The reflection,
Ward and near-gap hypotheses remain. See the [compiler output](pairing-check.txt).
