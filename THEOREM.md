# What the Lean theorem assumes and proves

The [paper](submission/proof.md) starts with Wightman fields and one integrated
Euclidean Ward identity. The Lean theorem starts after passing to spectral
and Euclidean data. A second version uses a lower bound for the compact
flux at arbitrarily large times. This document specifies that passage and the dependencies
of the different conclusions. Import `Theorem1`. All names below are relative
to `SpinGap`.

The bridge to [Hollenbeck's Conjecture 3](https://github.com/JHollenb/physics-commons-results/blob/1ea97df7f0575841cb8b8a5344927349856627cc/PC-141/continuum-criterion.md)
is explicit. Conditions (W1), (W2) and (T1) give the field and
conservation inputs in Sections 1–3 and 5 of the paper. Equation (2)
of that criterion is equation (1) of the paper. The two external
words are centered separately. The insertion may be centered as
well since the integral of each cutoff derivative vanishes. The
timelike measure in the criterion is $\Sigma_2$ of Section 2.
It has no weight on $0<p^2<D^2$ exactly when the positive-mass
measure $\sigma_2$ gives zero to $(0,D)$. The Lean entry point using
the four-momentum condition is `Theory.kl_gap`. Sections 2–8 of
the paper give a proof without importing results from the earlier
criterion or the November construction.

## 1. Public statements

Let `E` be a nontrivial complex Hilbert space, `A : Diagonal.Resolution E`
and `T : Theory A`. The vacuum may span the entire space. The parameter $D$
occurs for the first time in the spectral test.

| Input | Declaration | Conclusion |
|---|---|---|
| $D>0$ and `A.σ₂ (Ioo 0 D) = 0` | `T.mass_gap` | Vanishing projection on $(0,D/2)$, $p_0^2\ge(D/2)^2+|\mathbf p|^2$ on the reduced joint spectrum, and the heat estimate on all $u\perp\Omega$. If excitations exist, $D/2\le m$. |
| Same | `T.operator_gap` | A densely defined closed self-adjoint Hamiltonian, its generator and kernel, the reduced spectrum in $[D/2,\infty)$ and the resolvent bound in the left half-plane. |
| Conventional momentum decomposition and a zero spin-two measure on $0<p^2<D^2$ | `T.kl_gap` | Self-adjointness, the same vanishing projection, spectral inclusion and heat bound for $D>0$. |
| A nonzero vector in $\Omega^\perp$ | `T.excited_iff`, `T.hamiltonian_bottom`, `T.two_sided` | Both edges are actual minima of closed supports. The spin-two measure is nonzero and $m\le D_*\le2m$. |
| A positive exponential rate for one damped curl | `T.direct_probe` or `T.kl_direct` | Half the measured rate is a lower bound on the gap. See Section 5 below for the two choices of input. |
| In addition, boost covariance of the spin support or the momentum coefficient, and excitations | `T.one_component` or `T.kl_exact` | The exponential test, the energy window and the mass window are equivalent. The asymptotic logarithmic slope equals $D_*$. |
| Same spin threshold, $t>0$ | `T.transfer_gap` | Bounds the centered operator norm and Mathlib's `spectrum ℂ` of the full and centered heat operators. |
| Excitations and $t>0$ | `T.full_spectra`, `T.contraction_iff` | Exact half-line and heat spectra (19a). Strict contraction of centered heat is equivalent to $D_*>0$. |
| `C : LocalData A` and the conventional spin-two test | `Theory.local_gap` | Operator and projection conclusions from localized samples, including a bound on the full heat spectrum. |
| `C : MomentumData A` and the conventional spin-two test | `Theory.momentum_gap` | The same projection, spectral inclusion and heat estimate, from support of the real momentum distributions and cyclicity. |
| `C : Charge.Data A` and the conventional spin-two test | `Theory.charge_gap` | Derives the normalized flux from the weak real-time jump. |
| Damped shear or a zero-momentum limit | `T.shear_point`, `T.shear_rest`, `T.shear_gap` | A sufficient test at a spatial point and an exact test in the normalized rest limit. |
| A single weighted cube in spatial momentum | `T.fixed_shear` | Strict positivity and exact logarithmic rate $D_*$ for the signed measurement (25). |
| Spatial samples in a cube of radius $4a$ | `T.compact_shear`, `T.approximate_shear` | Signed local measurement with the exact rate and an error test. |
| $T_{12}$ at two fixed spatial positions with a short time integral | `T.positions_gap`, `T.approximate_positions`, `T.two_positions` | Sparse upper bounds give the gap. With boost invariance of the spin support the rate is $D_*$. |
| Two connected autocorrelations at one point | `T.one_point`, `T.point_gap` | Exact rate for the difference of 15 times the shear and the energy density. Includes one-sided errors. |
| Positive averages with shrinking width | `T.packet_gap`, `T.packet_exact`, `T.window_criterion`, `T.sharp_window`, `T.uniform_scale_iff` | Sufficient and exact resolution criteria under the conditions in Section 5.1. |

See [Theorem1.lean](Theorem1.lean), [Detector.lean](Detector.lean) and
[verification/Contract.lean](verification/Contract.lean) for the precise
quantifiers. `T.operator_gap` here means `SpinGap.Theory.operator_gap`.
The earlier `SpinGap.Operator.operator_gap` is an intermediate analytic result.

## 2. The spectral resolution

[Diagonal.lean](Diagonal.lean) specifies the following data.

* A measure space $(X,\mu)$ including multiplicity, measurable covariant
  components $p_a(x)$ and stress amplitudes $t_{ab}(x)$. The physical
  four-momentum is $q=(p_0,-p_1,-p_2,-p_3)$. The metric is $(+---)$.
* A scalar realization $u\mapsto\psi_u(x)$ preserving squared norm and
  inner products by integration. Compatibility with subtraction and real
  scaling is supplied almost everywhere. Each $e^{-p_0}t_{ab}$ represents
  a vector. Bounded continuous real functions of energy act by multiplication.
  The code constructs the open-window projections by strong limits.
* Almost everywhere, `Polarization.Physical` requires future causal momentum,
  symmetry, conservation $p^a t_{ab}=0$ and the null-frame Gram identity
  on the punctured null cone. The latter is the equality of sums of squared
  moduli of the $p\otimes p$ coefficients before and after two null shears
  in a finite factorization of the stress density. The finite number
  counts tensor columns at a momentum. The Hilbert representation may have
  infinite multiplicity.

[Helicity.lean](Helicity.lean) proves that the null identity forces pure
longitudinal amplitudes. On $p^2>0$ the polynomial
$$
 P_{ab}=3p^2t_{ab}+(p_ap_b-g_{ab}p^2)g^{cd}t_{cd}
$$
is three times $p^2$ times the traceless transverse part. A spin-two
amplitude means $p^2>0$ and $P\ne0$. The curl annihilates scalar, null
and zero-momentum contributions. [SpinMeasure.lean](SpinMeasure.lean)
constructs `A.σ₂` by pushing the finite measure
$\mathbf 1_{p^2>0}e^{-4p_0}\sum_{a,b}|P_{ab}|^2\,d\mu$ onto $\sqrt{p^2}$.
The code proves finiteness and the exact criterion for vanishing on a Borel set.

The additional fields of `Theory` in [Universal.lean](Universal.lean)
supply a unit vacuum, the zero-energy fiber equal to its projection, boost
covariance for the energies of points in the reduced joint spectrum,
$\kappa\ne0$, and a family of vectors whose complex span is dense.
Each vector comes with the data of Section 3. There is no assumed mass gap,
edge vector, Fourier decay rate or continuation estimate in `Theory`.

[Shells.lean](Shells.lean) defines the reduced joint spectrum by deleting
each open set on which the positive-energy part of **every** vector vanishes.
This keeps the origin if positive energies accumulate at zero. The infimum
of its energies is `A.gap` when this set is nonempty. The proofs only use
that infimum under the nonemptiness condition. The projection, heat and
operator statements apply also to a one-dimensional vacuum theory.

The passage from a matrix stress measure to these data is in Sections 2
and 11 of the paper. It uses its positive matrix square root on each orbit
and the scalar spectral theorem on the orthogonal complement of the stress
subspace. The proof in Lean begins with the resolution.

### 2.1. The real-time and local interfaces

The data `C : LocalData A` in [LocalCriterion.lean](LocalCriterion.lean)
yield `C.theory : Theory A`. They replace three of the abstract assumptions.

* In [Covariance.lean](Covariance.lean) `A.SimpleVacuum` specifies the
  translation-invariant unit vector and uniqueness of invariant vectors
  up to multiples. The diagonal phases have the convention $e^{ip\cdot x}$.
  Countably many time translations show that invariance means support at
  zero energy. The proof constructs the zero projection by triangular
  multipliers and identifies it with the rank-one vacuum projection.
* `A.LawCovariance` supplies the boost pushforward property of positive-energy
  vector laws on open momentum sets. Only the time component of the boost
  and continuity of its action enter. The code derives `A.Boosts`, including
  points in the closure at zero.
* [TubeTotal.lean](TubeTotal.lean) uses a cyclic family of real-spacetime
  field products with Schwartz tests in successive differences. For each
  product the data specify the vector on the Euclidean section, continuity
  there, scalar holomorphy on the lines $\delta-zt_j$ and the weak
  distributional boundary limit of Section 3 of the paper. These give
  totality of all smooth normalized positive words (`Theory.of_tube`).
  For the local version scalar real analyticity on the ordered section is
  also supplied. `Tube.Patch.samples` constructs a countable system of
  normalized nonnegative tests in each open patch, with supports arbitrarily
  small around each point. `Tube.Family.sample_total` proves totality of any
  such system. The data of Section 3 need only be given on the chosen words.
  `LocalData.of_patches` also accepts all such tests in each chosen patch.

### 2.2. Totality from the real momentum distributions

The alternative `MomentumData` in [MomentumWords.lean](MomentumWords.lean)
keeps the vacuum, boost and stress data of the local theorem. The inputs
for the word vectors themselves are weaker. For each list of length
$n$, supply a continuous Hilbert-valued tempered distribution $D$ in the
$n$ four-momenta conjugate to the successive gaps. The ranges of these
distributions on Schwartz tests must together be cyclic. Every scalar
pairing with $D$ must be supported on the product of the forward
coordinate cones, tested on compactly supported functions. The support condition also follows from the
dense matrix-element data by `Cone.MatrixElements.spectral`. This is
a sufficient test on a dense set of left vectors.

The Euclidean vector is constructed by pairing $D$ with a cutoff
exponential. [DampedHolomorphy.lean](DampedHolomorphy.lean) proves
continuity and holomorphy on each strictly damped line by the Cauchy
formula of [WeakCauchy.lean](WeakCauchy.lean).
[SchwartzIntegral.lean](SchwartzIntegral.lean) proves the interchange
of absolutely integrable families in Schwartz seminorms with a scalar
tempered distribution. [OscillatoryTests.lean](OscillatoryTests.lean)
bounds these seminorms by a polynomial in frequency for a fixed real
part. [FourierUniqueness.lean](FourierUniqueness.lean) inverts the
transform at fixed damping on compact tests, then extends to Schwartz
tests. [ConeWords.lean](ConeWords.lean) uses two complex lines to go
from the patch to such a full slice. This yields
`Cone.Family.sample_total` with no additional Euclidean analyticity
or boundary hypothesis. The ordered stress readings, the reflected
kernels and the flux in §3 must still be supplied.

### 2.3. From a real-time charge

In [RealCharge.lean](RealCharge.lean), `Charge.Data` gives
the same cyclic family, vacuum and covariance, together with the
Schwinger and Fourier data of the sampled words. For each sufficiently
large separation, `Charge.Reading` supplies the classical stress
and a `Charge.Slice` for its compact flux. The scalar function in that
slice is holomorphic on either side of the cut, with derivative continuous
at the center by the separated spatial rim. The two boundary values have
the weak jump (5b) for every normalized smooth real test supported in
the indicated interval. The slice has the time integrand on each side
and its integral is the compact flux with sign $-1$.

Lean constructs the small normalized tests, estimates horizontal
differences of the two holomorphic readings, and integrates along the
two parts of the imaginary axis. This proves equality of the flux and
the weak jump and yields `Charge.Data.localData`. Deriving the weak jump,
the lateral derivative and the integrand from (5a) uses the Wightman
theory argument in Section 3.1 of the paper.

## 3. Data attached to a word

For a vector $u=\psi_F$, the fields of `Word` use the same three functions
$v_j(s,x)=f_{j,s}(x)$ from Section 4 of the paper. Statements about large $s$
may have word-dependent starting times. The code uses `Fin 3` for spatial
positions, with `j.succ` giving the corresponding tensor index in `Fin 4`.

**Local Ward flux.** The profiles $v_j(s,\cdot)$ are continuous for
large $s$. For each $\epsilon>0$ and arbitrarily large $s$, let $-Q$ be
the derivative of $\langle u,e^{-sH}u\rangle$ and $J$ the compact flux
multiplied by $\kappa$. The lower bound $e^{-s\epsilon}|Q|\le |J|$
suffices. The data `Flux.ClassicalWard` in [Regular.lean](Regular.lean)
at these times supply one exact local reading with value $J$.
`Word.of_exact` takes the usual identity $J=Q$ for every sufficiently
large $s$ and derives continuity as well. `Word.of_sequence` accepts
$|J|\ge c|Q|$ with $c>0$ along a sequence diverging to infinity and
the stated continuity. These quantifiers apply separately to each word.

* The forbidden region contains the external insertions and is bounded
  away from $|y_0|\le1$. The Euclidean stress reading is $C^1$, symmetric
  and conserved off this region. One smooth compact separator has flux
  $J/\kappa$. The functions $v_j$ are its stress curl readings
  $K_{j00}$ smeared in time against the derivative of a fixed smooth step.
* For the exterior tail, the eight possible coordinate directions each give
  a heat matrix element for $K_{a0c}$ beyond a radius that may depend on $s$.
  The source is a translate of a vector whose amplitudes are linear
  combinations of curl symbols with coefficients depending on momentum.
  This comes from rotating a separating plane beyond the bounded word at
  fixed $s$, as in the proof of (8).

The formal proof integrates by parts off the forbidden region, proves
independence of the separator, derives the superpotential identity, builds
a family of cutoffs and passes to the limit. The derivative uses the
uncentered vector because the added vacuum term is constant. The same
positive-energy window works for the centered vector. The code proves the
spectral derivative formula and selects a word near the lower edge by
totality, even when the edge is zero.

**Spatial representation.** In [Translations.lean](Translations.lean),
`Operator.Spatial` describes the six faces of a spatial cube of radius $L$
independent of $s$. Each $-i v_j$ is read as a heat matrix element at
distance $r\ge0$ from a face, with arbitrary transverse coordinates. The
translated sources have the curl property above. The squared norm of the
left vector is the heat pairing of a fixed vector with itself at time $s$.
This last equality is the double reflection in Section 5.1. The factor $-i$
is absorbed into the right vector. Uniform estimates and norm continuity
of translated sources follow inside Lean. The fixed-$s$ exterior data and
these uniform spatial data have different quantifiers.

[DoubleReflection.lean](DoubleReflection.lean) supplies a second way
to construct `Operator.Spatial`. Under `Reflection.Data`, the input is
convergence of the two-copy scalar kernels and the insertion readings
on ordered approximations. A block includes all smearing and tensor
labels. The four-block reading is permutation symmetric. Spatial
reflection commutes with time reflection and time shift. Lean proves the
Cauchy property, constructs the two vector limits, regroups the four
blocks and deduces the squared-norm identity. This version uses the
scalar limits for separated Euclidean insertions proved in the paper.

**Original time representation.** In [Insertion.lean](Insertion.lean) and
[Universal.lean](Universal.lean), `Vacuum.FourierData` supplies the following
representation for each $v_j$.

1. There are finitely many internal time gaps in addition to the two adjacent
   ones. Smearing parameters live in a compact space with a finite measure.
   Positions, gaps and the weight are continuous. Internal gaps and both
   external first times are positive, with insertion time of absolute value
   less than one.
2. There are four tempered distributions in the gap momenta, indexed by
   inserting either $1$ or $P_\Omega$ in the two adjacent gaps. On dense
   sets of tests, inserting a smooth one-gap multiplier $h$ gives a finite sum
   of translation matrix elements. Each term is $\langle l,h(P)r\rangle$,
   or $\langle l,h(P)P_\Omega r\rangle$ at an adjacent vacuum flag. The same
   vectors work for every multiplier and the two settings of the selected
   flag. Internal gaps use the unprojected reading. The product-test
   argument in Lemma 4 gives this density and these identities.
3. For each of the four settings the ordered Fourier–Laplace evaluation
   on a continuous family of Schwartz extensions gives the corresponding
   scalar reading. The extensions must agree locally with the ordered
   exponential near the product of the enclosing cones. The combination of
   the four readings with coefficients $+1,-1,-1,+1$ equals $v_j$.

From these data Lean derives the one-gap vanishing tests, joint support
after centering, existence and continuity of the extensions, reduction to
two adjacent momenta, and the representation of the moment $a_s(x)$.
The proof uses scalar distributions and finite sums of matrix elements.
It never needs a point field defined on every Hilbert vector.

## 4. From these data to an operator statement

* The original time representation gives the energy cost
  $\sqrt{m^2+q^2/4}$ for momentum transfer $q$ along one axis. Smooth
  localization of the distribution and Taylor extrapolation at dyadic
  scales give the pointwise real bound. The paper describes the equivalent
  finite moment cancellation by polynomial interpolation.
* The spatial representation gives a superexponentially small error on
  deleting $|x_\perp|_\infty>s^2$. On the two tails in the remaining
  direction the code uses the continuous calculus of $1/\max(D,H)$.
  The heat evolution there agrees on the source vectors with ordinary
  heat. The formal proof constructs the holomorphic continuation of the
  truncated integral, then uses two finite maximum-modulus comparisons.
* In [Hamiltonian.lean](Hamiltonian.lean) the graph of `A.H` consists
  of $(u,v)$ with $(1+E)^{-1}(\psi_u+\psi_v)=\psi_u$ almost everywhere,
  where $E=p_0$. The graph condition is equivalent to
  $\psi_v=E\psi_u$. The code proves self-adjointness using Mathlib's
  unbounded operator adjoint.
* In [Resolvent.lean](Resolvent.lean), `ReducedInverse H o z R` means that
  for every $v\perp\Omega$ the unique $u\perp\Omega$ with $Hu=v+zu$
  is $Rv$, with $R$ a bounded complex linear map. A bounded inverse on
  $\Omega^\perp$ extends to the whole space by precomposing with the
  orthogonal projection. The predicate `reducedSpectrum` is the set where
  such an inverse fails to exist. The formal proof includes the
  resolvent norm bound, approximate eigenvectors at the bottom and the
  equivalence between the graph and the right derivative of heat.

* In [HeatEdge.lean](HeatEdge.lean) and [BoostSpectrum.lean](BoostSpectrum.lean)
  Lean proves the exact norm and spectra at positive time when excitations
  exist. One boost direction with a choice of sign fills all energies
  above the bottom. Thin spectral bands force failure of a bounded
  inverse. Mathlib's ordinary complex spectrum applies to the bounded
  transfer operators.

## 5. Two ways to use the stress measure

**Finite rotations.** A `Probe` in [Detector.lean](Detector.lean) gives a
positively damped $012$ curl vector with its irrelevant phase removed and
equal energy laws for its finitely many spatial rotations. The code derives
the other curl components' energy exclusion from these laws. To identify
the exact invariant mass edge in this version, `A.SpinBoosts` gives the
energy component of boosts on the closed support of the spin-two part.

**Källén–Lehmann law.** In [KallenLehmann.lean](KallenLehmann.lean), let
$\rho,\sigma$ denote the scalar and spin-two coefficient measures on
four-momentum, extended by zero off the timelike future cone. Write
$\pi(a,b)=p(a)p(b)/p^2-g(a,b)$. The input `KL.Law A ρ σ` supplies
timelike support of $\sigma$ and the diagonal matrix-measure formula

$$
 dM_{T(a,b)}=\pi(a,b)^2\,d\rho+
 \left(\tfrac12\pi(a,a)\pi(b,b)+\tfrac16\pi(a,b)^2\right)d\sigma
$$

for the timelike part, with continuous first leg $a(p)$ and constant
second leg $b$. This uses the scalar convention $\pi\otimes\pi$. The
code derives equation (21) and proves, on **every** Borel four-momentum
set, equivalence of zero $\sigma$ weight, zero $012$ weight and absence
of every timelike spin-two amplitude. Consequently for every Borel mass
set $I$ the following conditions are equivalent.

* `A.σ₂ I = 0`.
* `σ (KL.mass ⁻¹' I) = 0`.

The conventional coefficient suffices for `T.kl_gap`. With one actual
damped vector, `KL.Damped`, the proof of `T.kl_direct` needs no
assumptions on rotated vectors or boosts of the spin measure. For the
exact logarithmic slope, `KL.Covariant σ` expresses invariance of the
coefficient on open sets under maps with the boost energy formula.
Lean derives `A.SpinBoosts` from it. Both routes retain boost covariance
for the full reduced joint spectrum.

### 5.1. Undifferentiated spatial shear

The point test uses `KL.ShearPoint` for $v=e^{-aH}T_{12}(0)\Omega$.
The spin-two coefficient is strictly positive everywhere timelike.
An exponential upper bound on the full correlator gives the half-gap
bound even when scalar weight contributes. Its rate need not equal $D_*$.

The exact tests use the shell realization (24) in Section 9 of the paper.
[Shear.lean](Shear.lean) expresses the spatial density for the same
component at $a=1$ as a function of two positive measures $\tau,\nu$.
They incorporate $e^{-M}/M^4$ at positive mass $M$ and the scalar
normalization. The possible null coefficient is included at zero in
$\tau$. `Shear.ShellLaw` disintegrates the conventional spin coefficient
over $\nu$. The code proves equivalence of their mass null sets. For a
normalized shrinking cube the fixed-time limit is the positive-weight
Laplace transform of $\nu$ at spatial momentum zero.

[Packet.lean](Packet.lean) treats probability averages over the unit
cube rescaled by $r(t)>0$. Given finite reweighted measures, any width
tending to zero gives a sufficient test. Widths $e^{-Dt/3}$ and
$e^{-t^2}$ give an exact target-rate test and a logarithmic limit,
respectively. [ShearSupport.lean](ShearSupport.lean) introduces
`Shear.Realization`, an auxiliary shear mass marginal at separation
$1/2$ in the physical spectral space. A compact patch estimate then
implies finiteness, and the joint mass bound gives a lower support
bound on $\tau$. For $r(t)=e^{-\beta t}$, $\beta>0$, and a nonzero
mixed fourth moment the target rate $D>0$ is equivalent to the spin
cut and $M+4\beta\ge D$ for $\tau$-almost every $M$. Hence
$\beta\ge D/8$ suffices. A uniform cube and an atom at $D/2$ show
sharpness for the stated class.

[FixedShear.lean](FixedShear.lean) uses $2z^2(z^2-x^2)$ against the
normalized measure on one fixed cube. Swapping the first and third
coordinates cancels the scalar and null contributions and gives a
nonnegative spin integrand. The proof includes strict positivity and
the exact logarithmic rate in theories with excitations. Identification
of the physical Schwinger reading with the explicit shell integral and
the auxiliary marginal is a written step.

### 5.2. Local measurements of the shear

For Corollary 10, `Shear.Box.spatial` is the spatial Fourier integral
of (24). The input to `compact_shear` only agrees with this function
on the closed cube $\|\mathbf r\|_\infty\le4a$ for each $t\ge0$.
[Aperture.lean](Aperture.lean) proves integrability of the fourth
moment and the weighted form of the swap identity.
[BoxProbe.lean](BoxProbe.lean) computes the symbols of the signed
differences and averages. [SpatialProbe.lean](SpatialProbe.lean)
implements those operations on the correlator, proves locality and
passes through the Fourier integral. [BoxStability.lean](BoxStability.lean)
bounds the error by $4\epsilon/a^4$ at each tested time.
`Shear.Box.Observation` requires continuous approximate slices and
both upper bounds at the same arbitrarily large times. No condition
on the actual error outside the cube is needed.

Corollary 11 has different inputs. Fix the spacing $a>0$ and damping
$b>0$ with $2b>a$. The structure `Planar.Matrix` has three entries
corresponding to the real symmetric two-point matrix of $(T_{02},T_{12})$
in Euclidean indices. Its `Law` gives the two axial functions $f,g$
with the indicated derivatives on positive arguments, the axial values,
and their transformations under planar rotations. The symmetric
off-diagonal entry vanishes on the axis. The measured paths are just
the shear entry at the two positions in (31). The extra identity `hw`
identifies the reflected double curl at separation $t+2b$ with the
Hilbert space correlator of `v` for $t\ge0$. The vector data
`Probe A b v` are those of the finite-rotation proof in Section 5.

[PlanarShear.lean](PlanarShear.lean) differentiates the rotated matrix
and obtains the primitive $s^2 h(s^2)$ of $sF(s)$.
[TwoPositions.lean](TwoPositions.lean) obtains (32) by integration and
two mean value arguments. [PositionError.lean](PositionError.lean)
bounds the error by $(1+4/a^2)\epsilon$ for interval-integrable readings.
[PositionRate.lean](PositionRate.lean) proves the logarithmic and sparse
tests with the explicit polynomial factor in (32). The two direct gap
statements require no spin-support covariance. Exact identification with
$D_*$ uses `A.SpinBoosts` and a nonempty excitation space.
`Planar.Observation` allows separate approximations on each tested
window. At arbitrarily large times the measured upper bound and the
uniform error bound must both hold at rate $D$. In particular a
time-independent positive error bar would not suffice.

### 5.3. Shear and energy density at the same point

Take `L : KL.Law A ρ σ`, `S : Shear.ShellLaw σ ν` and
`R : Shear.Realization A τ ν` as in Section 5.1. The data
`P : Shear.Point.Readings τ ν B C` give the connected shear and
energy-density correlators at zero spatial displacement. The full
Euclidean separation is $t+2$. These are separate equalities for $t\ge0$.
The shear is the integral of (24). For the energy density the respective
numerators in (24) are $|k|^4$ and $2|k|^4/3$.

[AngularIdentity.lean](AngularIdentity.lean) uses linear isometries in
Euclidean coordinates to prove the angular integral and includes the
case of a null scalar. [PointDifference.lean](PointDifference.lean)
checks the energy-density projector, subtracts the two integrals and
proves strict positivity and sharp decay from the unaveraged numerator
$15[M^4+M^2(k_1^2+k_2^2)]/2$ of the spin contribution. Formula (34)
also averages this last numerator over directions.

`T.one_point` identifies the exact rate of $15 B(t)-C(t)$ in a theory
with excitations. `T.point_gap` assumes only the separate readings,
the spectral data just described, $D>0$ and `Point.Observed`. This
last hypothesis is the existence of a fixed $c>0$ and arbitrarily
large common times when
$$
 \epsilon(t)\ge0,\quad B(t)\le B'(t)+\epsilon(t),\quad
 C(t)\ge C'(t)-\epsilon(t),\quad
 15B'(t)-C'(t)+16\epsilon(t)\le c e^{-Dt}.
$$
It concludes vanishing of the open low-energy projection and the
inclusion for the reduced Hamiltonian spectrum, also when there are
no excitations.

## 6. Scope of the verification

The abstract implication above has been checked in Lean. **The full proof
from the Wightman axioms and the additional Ward assumption is not yet
formalized.** See Sections 11.1–11.3 of the paper. The derivation
of the spectral and Schwinger inputs from Wightman theory, the general
tube continuation theorem, and the Fock and Wick construction of the
saturating example are arguments in the [paper](submission/proof.md).
[ScalarPair.lean](ScalarPair.lean) checks the free vertex and the exact
onsets of the associated two-particle measure. [Optimal.lean](Optimal.lean)
checks saturation of the analytic inequality. See [LEAN.md](LEAN.md)
for reproduction commands and the verification reports.
