# A sharp mass bound from the spin-two spectrum of the stress tensor

**Grigory I. Rubtsov**  
Institute for Nuclear Research of the Russian Academy of Sciences  
[ORCID 0000-0002-6106-2673](https://orcid.org/0000-0002-6106-2673)

*[Physics Commons PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141). Conditional contribution to [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/) and [YM-E11](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E11/). Manuscript for review, 22 December 2026.*

**Abstract.** In four spacetime dimensions, a timelike spin-two stress threshold $D>0$
forces the Hamiltonian spectrum off the vacuum to start at or above $D/2$, provided
the stress tensor satisfies an integrated translation Ward identity. The free massive
scalar saturates the bound. It suffices to control a countable family of
compact fluxes from below at arbitrarily large time separations. The proof
converts the compact Ward flux to the first
moment of a trace-adjusted curl. This removes the scalar and null channels before
any boundary is sent to infinity. A transverse truncation then gives a holomorphic
family on a twice-cut plane. Two maximum-modulus comparisons give the factor $1/2$,
including when the putative spectral bottom is zero. A single reflected two-point
function measures the exact spin-two edge. Even without derivatives or
spatial averaging, two connected autocorrelations at the same point give
the edge. The combination $15 G_{12,12}-G_{00,00}$ has a positive spin-two
measure and cancels all scalar weight. With only $T_{12}$ available, two
fixed spatial positions and short time integrals suffice. Lean verifies
the analytic and spectral implication from explicit input data.
The derivation of these inputs from the Wightman axioms and the
Ward hypothesis is given in writing and remains to be formalized.

## 1. Statement

Use Minkowski metric $g=\operatorname{diag}(1,-1,-1,-1)$, $P^0=H$,
$U(x)=\exp(iHx^0-i\mathbf P\cdot\mathbf x)$ and inner products linear on the right.
Use the following assumptions.

* **Fields.** A four-dimensional Wightman theory of finitely many Hermitian bosonic
  tensor fields has tempered vacuum distributions, a common invariant field domain,
  locality, proper orthochronous Poincaré covariance, joint spectrum in the closed
  forward cone and a cyclic invariant unit vacuum $\Omega$. The translation-invariant
  subspace is $\mathbb C\Omega$.
* **Stress tensor.** A field $T_{ab}=T_{ba}$ satisfies $\partial^aT_{ab}=0$.
* **Translation identity.** The compact Euclidean Ward identity (1) below holds
  with a fixed $\kappa\ne0$.

Here and below repeated tensor indices are summed when contracted. At distinct
Euclidean points write $S$ for the Schwinger functions. Take $x^0=it$ and a factor
$i$ for each covariant time index. Reflection $\Theta$ acts on words by the
antilinear adjoint, reversing order, reflecting the points and acting on the
tensor indices. Each normal index gives a minus sign, also for a spatial
reflecting plane in the corresponding quantization.

A word $F$ is an ordered list of components smeared with a real smooth test of
compact support in $0<t_1<\cdots<t_n$. It determines a vector $\psi_F$. Write
$F^c=F-S(F)\,1$, $u_F=\psi_F-\langle\Omega,\psi_F\rangle\Omega$ and
$F_+=\tau_{s/2}F$, $F_-=\Theta F_+$, where $\tau$ shifts Euclidean time.
Center the two words separately. For an insertion off their supports put
$$
 [B]_s(y)=S(F_-^c,B(y),F_+^c),\qquad
 C_F(s)=S(F_-^c,F_+^c)=\langle u_F,e^{-sH}u_F\rangle .
$$
For every such word, every $s>2$ and every real $\chi\in C_c^\infty(\mathbb R^4)$
equal to one near all points of the positive word and zero near all points
of its mirror, the required identity is
$$
 Q_F(s):=-C_F'(s)
   =\kappa\int \partial_c\chi(y)\,[T_{0c}]_s(y)\,d^4y .                 \tag{1}
$$
Only gradients supported away from the word points occur. It suffices
to impose (1) on a total family of words, for all sufficiently large $s$
depending on the word, and for **one** such cutoff per word and $s$.
Indeed the difference of any two cutoffs is a compact test away from
the external points. Integration by parts against stress conservation
makes the difference of the fluxes zero. Conservation here follows by
continuing the distributional field equation to separated points
and differentiating under the compact word integrals. The Euclidean
time factor $i$ converts the Minkowski divergence to the Euclidean
one up to an overall nonzero factor. No real-time local commutator
implementing translations is assumed.

Let $M$ be the positive matrix measure of the stress two-point function.
On a positive-mass shell, go to rest. Conservation leaves a symmetric spatial
matrix. Its traceless part is the spin-two space. Write $\sigma_2$ for the
mass measure of this part, specified in Section 2. Use $D$ for a proposed
lower threshold in mass units. The hypothesis at $D$ is
$\sigma_2((0,D))=0$. It places no lower bound on the scalar stress spectrum.

**Theorem 1.** Under these assumptions, for every $D>0$ satisfying the spin-two
hypothesis,
$$
 \boxed{\quad \operatorname{spec}(H|_{\Omega^\perp})\subset [D/2,\infty) .\quad}
$$
Equivalently, $\|e^{-tH}v\|\le e^{-tD/2}\|v\|$ for $v\perp\Omega$ and $t\ge0$.
The coefficient is optimal in this class.

In a nontrivial theory let $m=\inf\operatorname{spec}(H|_{\Omega^\perp})$ and
let $D_*=\Delta_2$ denote the exact edge, the infimum of the positive
masses in the support of $\sigma_2$,
with empty infimum $+\infty$. An equivalent quantitative statement, valid also
without assuming $D_*>0$, is
$$
                         m\le D_*\le 2m.                                \tag{2}
$$

**Theorem 1a (local tests and sparse times).** In Theorem 1, including
(2), the translation identity may be weakened as follows. For each
ordered list of field components choose any nonempty open patch of
ordered configurations, in the variables of Section 3. In this patch
choose a sequence of nonnegative smooth compact tests of integral one
such that every nonempty open subset of the patch contains the support
of at least one test. One can do this using a countable base and one
bump per basis element. There are only countably many lists. For each
resulting word denote the right side of (1) by $\Phi_F(s)$. Assume only
that, for every $\epsilon>0$ and arbitrarily large $s$,
$$
                 |\Phi_F(s)|\ \ge\ e^{-\epsilon s}Q_F(s).             \tag{1a}
$$
The quantifiers are per word and per $\epsilon$. No common grid, lower
bound on spectral weights, or phase of the flux is required. For example,
$|\Phi_F(s_n)|\ge c_F Q_F(s_n)$ with $c_F>0$ and $s_n\to\infty$ suffices.
All the other field and conservation assumptions are retained. For the
empty word the inequality is automatic. We prove the two versions together.

### 1.1. Comparison with earlier work

**The sharp constant.** In [#693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693), Hollenbeck [1] obtained
$m\ge 0.252846772\ldots D$ and proposed $1/2$ in Conjecture 3.
Our field and stress assumptions reproduce his (W1), (W2) and (T1).
Equation (1) is his (T2) with the same separate centerings, since
$T_{0c}=T_{c0}$. Section 2 identifies his timelike condition with
the mass-axis condition used here. We use the adjoint and tensor
reflection convention stressed by Zhang and Cui [2] in [#2714](https://github.com/OpenRSI-Foundation/physics-commons/issues/2714).
Each index normal to the reflecting plane contributes a minus sign.

Hollenbeck's comparison uses the strip $|\operatorname{Im}q|<D$.
Here we cut off the two transverse coordinates at $s^2$. The error
on the real line decreases faster than every exponential in $s$.
The spatial resolvent continues the truncated
transform to the plane cut along $i[D,\infty)$ and $-i[D,\infty)$.
This extra domain permits the substitution $q=D\sinh z$ and the
two finite maximum-modulus comparisons in Section 8.

In [#4925](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925), Ragin [7] also proposes the sharp coefficient
under the assumptions of [1]. Both proofs use a compact flux identity
of the form (6). Ragin uses analytic discs and causal Fourier completion
to bound the **sum of the invariant masses** on the two sides of a local
insertion. Our argument uses the energy inequality (4) and the above
continuation. It is independent of that local support result. We make
no priority claim for the coefficient. Theorem 1a also allows lower
bounds on a countable family of fluxes at arbitrarily late times
in place of the full Ward equality.

**The role of the stress component.** The [companion paper](https://github.com/rgbeast/ym-e10/blob/ec5668bc8151bb25fd819328c6562914b4fa2aa6/phase.pdf)
to [#5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096) obtains a lower bound of half the spin-two
energy edge in each vacuum phase of the November Wilson construction [3, Section 10].
That argument uses a local real-time translation charge. Proposition 1b
derives (1) from that normalization in the present Wightman setting.
We use only the forward implication. The observable $T_{01}$ in [3]
can have scalar weight. Here the reflected $K_{012}$ measures the exact
spin-two edge. Corollaries 11 and 12 give two ways to recover it without
derivatives. One uses $T_{12}$ at two spatial positions and short time
integrals. The other uses $15G_{12,12}-G_{00,00}$ at zero spatial
displacement and a common time separation. Section 10 illustrates the
difference between these rates in a free theory.

The timelike decomposition into scalar and spin-two spectral measures
is standard. See Karateev [9, equations (3.49)–(3.51)]. Our application
of the projectors gives a positive spectral law for the difference
in (33). Section 2 eliminates possible null weight. We
also give a sharp resolution criterion for positive momentum averages
(Corollary 9) and a finite-time upper bound for the edge (35).

**Other spectral questions.** Yu [12] gives a conditional test for
nonzero timelike spin-two weight in three dimensions. A nonzero measure
can have support arbitrarily close to zero. Our hypothesis in four
dimensions requires an interval $(0,D)$ free of such weight. Chen [13]
obtains strong-coupling gap bounds at fixed Wilson lattice spacing.
A continuum application of Theorem 1 requires a threshold in physical
mass units in a specified continuum phase.

### 1.2. Place on the PC-141 roadmap

**Direct continuum route.** On the [Yang–Mills roadmap](https://openrsi.foundation/openrsi-physics/yang-mills/)
[10], the full-gap targets are [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/) for $SU(2)$ and [YM-E11](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E11/) for the other
compact simple groups. We give a **conditional reduction** of both targets.
The required lower bound may depend on the group. Fix the physically identified vacuum phase required
by [YM-D15](https://openrsi.foundation/openrsi-physics/yang-mills/YM-D15/). Assume it has the fields, vacuum and Ward properties of
Theorem 1 or 1a and a nonzero vacuum complement. In particular, the
chosen field family must be cyclic on the **full physical space**.
Cyclicity in the subspace generated by stress insertions alone would
only give a conclusion on that subspace. Corollary 12 reduces the
remaining infrared question in this phase to the existence of $C,D>0$
and $t_n\to\infty$ such that
$$
 15 G_{12,12}(t_n+2)-G_{00,00}(t_n+2)\le C e^{-D t_n}
$$
for the connected correlators of (33). This yields $0<D/2\le m<\infty$.
Conversely a positive $m$ implies such an estimate for some $D>0$.
Neither the field identification nor the positive rate is obtained
here. Both are needed for the full problem [YM-E6](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E6/) [11].

**Related blocks.** The [roadmap data](https://openrsi.foundation/openrsi-physics/data/yangmills.json) list [#693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693)
next to [YM-E2](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E2/) and discuss it under [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/). The trace criterion
in YM-E2 concerns one nonzero state created by the centered **trace**. A spin-two
threshold in the same phase would imply the required decay once that
state is constructed. A bound for the trace state alone does not
supply our hypothesis. The abstract criterion [YM-A7](https://openrsi.foundation/openrsi-physics/yang-mills/YM-A7/) uses a common
decay rate on a dense family. Here the Ward flux links that family to
one stress channel. The passage from mixed Wilson data to the selected
phase belongs to [YM-E10](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E10/) and is studied separately in [3]. We start
within one phase. None of these open Yang–Mills blocks is claimed
as solved.

## 2. Removing the other stress channels

Define in Minkowski components
$$
 K_{abc}=\partial_a T_{bc}-\partial_b T_{ac}
     -\tfrac13(g_{bc}\partial_a-g_{ac}\partial_b)\,g^{ij}T_{ij}.       \tag{3}
$$
The Euclidean expression uses $\delta$ in both metric positions. In particular
there is no trace term in $K_{012}$.

**Lemma 2.** Each $K$ component applied to the vacuum, with any positive heat
damping at a point, has energy support in $[D,\infty)$. This holds after
Euclidean rotation and in every coordinate quantization used below.

*Proof.* Positivity and temperedness give the matrix measure $M$ by the spectral
theorem, or equivalently by positive type and polarization. With the covariant
index action denoted by $L$, the convention for the density is
$M(\Lambda B)=L(\Lambda)M(B)L(\Lambda)^*$. Conservation puts its range in
$p^a t_{ab}=0$. The atom at the origin is killed by the momentum in (3).

We detail the orbit decomposition to allow singular mass laws. Off the origin
weight $\operatorname{tr} M$ by a strictly positive integrable function to
obtain a finite measure. Disintegrate over $M_0=\sqrt{p^2}$ and restore the
inverse weight and the matrix Radon–Nikodym density. This gives positive matrix
measures on shells, locally finite for almost every mass by a countable
compact exhaustion. The null orbit, if present, is the fiber at zero. Choose
the weight continuous and bounded below on compact sets, for instance a
sufficiently high inverse power of $1+|p|^2$ in Euclidean norm.

The base variable is invariant. Uniqueness of disintegration, tested on compact
sets and arbitrary mass sets, gives shell covariance for each fixed Lorentz
transformation. Use countably many compactly supported continuous tests dense
on each compact exhaustion and a countable dense subgroup. Continuity of the
action on these tests, with supports locally in a common compact set, gives
covariance under the whole group on the same full-measure set of masses.

On each such orbit the measure has a smooth covariant density relative to
$d^3\mathbf p/(2p^0)$. Here is a justification that does not require pointwise
values of a measurable representative at rest. Average the covariantly
transformed orbit measure with a smooth compactly supported function of
integral one on the Lorentz group. Covariance leaves the measure fixed.
The averaged kernel is smooth in source and target. In fact the map
$(\Lambda,p)\mapsto(\Lambda p,p)$ is a submersion onto the product of the
orbit with itself, since the infinitesimal group action spans its tangent space.
In local submersion charts the kernel is an integral of a smooth function in
the remaining coordinates. For target in a compact neighborhood only source
in a compact set contributes, by compactness of the group cutoff support.
A finite partition of unity there justifies differentiation at every order.
Thus the density is smooth, and covariance and transversality hold everywhere
by continuity.

For $M_0>0$, at rest regard the positive density $N$ as an operator on
symmetric spatial tensors with the Hilbert–Schmidt inner product. It commutes
with $SO(3)$. For each real unit vector $n$, the rotations fixing $n$
force $N(nn^{\mathsf T})=\alpha nn^{\mathsf T}+\beta I$. In fact the mixed
entries change sign under a half-turn and the symmetric transverse block
is scalar by a quarter-turn. Transitivity makes $\alpha,\beta$ independent
of $n$. The rank-one matrices span the complex symmetric matrices by
polarization. Hence $N(S)=\alpha S+\beta\operatorname{tr}(S)I$, or
$N=a_0 P_0+a_2 P_2$ with $P_0,P_2$ the trace and traceless orthogonal
projectors and $a_0,a_2\ge0$. The coefficient $a_2$ times the disintegration base
measure on positive masses is $\sigma_2$. These coefficients are measurable,
for example by pulling the tensor density back by standard boosts and averaging
against a positive compact momentum weight on each shell. Equivalent choices
of shell normalization give the same null sets.

In particular let $\Sigma_2$ denote the spin-two coefficient as a measure
on the open timelike future cone, the convention of [1]. It is the integral
of the invariant shell measures against $\sigma_2$. For any Borel mass
set $I\subset(0,\infty)$,
$$
 \Sigma_2\{p:\sqrt{p^2}\in I\}=0\quad\Longleftrightarrow\quad
 \sigma_2(I)=0.
$$
Each shell has positive measure, as one sees already by restricting to
$|\mathbf p|<1$. This also explains why we use a measure class on masses.
Pushing the entire invariant measure onto masses can give infinite weight
on every set of positive mass measure.

For $p\ne0$ null, the range lies in $\operatorname{Sym}^2 p^\perp$
after raising indices. Null rotations preserve the positive density $N$
by $LNL^*=N$. Factor $N=BB^*$ with finitely many columns. Choose a
null frame with transverse unit vectors $e_1,e_2$. The null rotations fix
$p$ and send $e_j$ to $e_j+r_j p$. They complete to Lorentz transformations
by sending the dual null vector $n$, with $p\cdot n=1$, to
$n+\sum_j r_j e_j+|r|^2p/2$. On $\operatorname{Sym}^2 p^\perp$ let $\ell$
extract the coefficient of $p\otimes p$ in this frame, extending the
functional linearly to the ambient tensor space. Each entry of
$\ell LB$ is a polynomial of degree at most two in $r$, and
$$
 \|\ell LB\|^2=\ell LNL^*\ell^*=\ell N\ell^*=\|\ell B\|^2 .
$$
Hence each polynomial is bounded and its linear and quadratic terms
must vanish. Varying both entries of $r$ kills all mixed and transverse
coefficients of $B$. The only possible range is the line through $p\otimes p$.
The matrix density is a nonnegative multiple of the outer product of this
amplitude with itself.

The massive scalar and the null amplitudes therefore both have the form
$$
 t_{ab}=z(p_a p_b-g_{ab}p^2),\qquad g^{ab}t_{ab}=-3zp^2.
$$
Inserting this into the Fourier symbol of (3) gives zero. On the remaining
timelike support, $p^0\ge M_0\ge D$. Heat damping makes point vectors finite
because the measure is tempered on the forward cone. Rotations of the
Euclidean tensor only take finite linear combinations of the corresponding
components in the new time frame. This proves the lemma. $\square$

## 3. Euclidean vectors and the two spectral gaps next to an insertion

We recall precisely the standard Wightman background used here [4,5]. The
forward tube of ordered differences gives Fourier–Laplace values of the
vacuum distributions. At distinct Euclidean points, locality and complex
Lorentz covariance give a common real-analytic, permutation-symmetric and
Euclidean-covariant section. We use the direction from Wightman distributions
to Euclidean functions. No reconstruction from a lattice measure is involved.

**Ordered vectors.** For a field product on the vacuum, use as successive
coordinates the first translation from the origin and then the translations
between consecutive fields. Their momenta lie in the forward cone. One way
to check this is to smear the individual fields and translate the block on
one side of a gap by a common real spacetime vector. The translation is
then a single unitary between two domain vectors. Testing its Fourier
transform away from the joint spectrum gives zero by the spectral theorem.
Arbitrary product tests determine the distribution. In detail, convolution
in this translation against a Schwartz function with forbidden Fourier
support vanishes on all product tests, hence on the entire Schwartz space.
Passing to difference variables gives multiplication by the corresponding
one-gap Fourier multiplier. Such multipliers cover the complement of
the allowed support.

The vacuum product is also a Hilbert-valued tempered distribution. Its
squared norm is controlled by the doubled vacuum distribution on the
adjoint and original tests. The Schwartz kernel theorem, or completion of
finite sums of product tests using this bound, gives the joint statement.
In the open cone of strictly positive time gaps the exponential factors
are Schwartz after a smooth cutoff equal to one around the forward support
and zero at distance greater than one. One can obtain this cutoff by
convolving a slightly enlarged indicator with a compact bump.
This defines the continued vectors by distributional evaluation. Pairing
two of them continues the doubled distribution, with conjugation on the
first vector. This yields
$$
 S(\Theta F,\tau_s G)=\langle\psi_F,e^{-sH}\psi_G\rangle
       \qquad(s\ge0).
$$
The times include positive distances to the reflection plane.

**Totality, including the local version.** Use the successive spacetime
gaps as real coordinates $y$. The set $U$ of strictly positive time gaps
is open and convex. If a vector $v$ annihilates all the sampled words for
a list, it annihilates the continued product at every point of the chosen
patch. Indeed integrals against the normalized bumps converge in norm to
the point vector as their supports shrink to the point. The norm error
is bounded by the maximum variation of the vector on each support.
The same argument on all of $U$ applies if all words are available.
The scalar pairing with $v$ is real analytic on $U$, by the open tube,
and thus vanishes on $U$ even in the patch case.

To reach the boundary choose arbitrary real time gaps $t_j$, any real
spatial gaps and $\delta>0$. Replace the Euclidean time gaps by
$\delta-zt_j$ with a single complex variable $z$. The pairing is
holomorphic on the convex domain $\operatorname{Re}z\,t_j<\delta$ for
all $j$. It vanishes for real $z$ near zero and hence at $z=i$. This
last value has Minkowski times $t_j+i\delta$. Integrate against an
arbitrary Schwartz test of the real gaps and take the weak distributional
boundary limit $\delta\downarrow0$. Thus $v$ is orthogonal to every
real-time test product. Cyclicity gives $v=0$. The empty list includes
the vacuum, and its centered readings can all be taken zero.

**Totality at fixed positive damping.** We give a second proof to
specify exactly what is needed of momentum distributions. It derives
the requisite holomorphy and avoids taking a boundary value. In the
notation of the first proof, let $W$ be the scalar tempered distribution
in the gap momenta after pairing with $v$. Its support lies in the
closed cone $A$ where $p_j^0\ge\|\mathbf p_j\|_\infty$ for each $j$.
The coordinate norm simply enlarges the usual forward cone.

For a complex-valued real-linear form $L$ with
$\operatorname{Re}L(p)\le-c\|p\|$ on $A$ for some $c>0$, put
$g_L(p)=\chi_A(p)\exp L(p)$. Use the smooth cutoff just constructed,
equal to one on a neighborhood of $A$, with bounded derivatives of
all orders. Strict damping holds with $c/2$ throughout a small ball
of forms. On the support of the cutoff it then holds up to a uniform
additive constant in the real part. Differentiating the exponential
in $p$ multiplies it by copies of $L$. These estimates make $L\mapsto g_L$
continuous in every Schwartz seminorm. On a complex affine line use the
scalar Cauchy formula for each $p$ and interchange the circle integral
with $W$. Thus $W(g_L)$ is holomorphic on the open convex domain of
strict damping on that line.

Use $L_y(p)=-\sum_j y_j^0 p_j^0+i\sum_j\mathbf y_j\cdot\mathbf p_j$,
choosing the sign of the spatial Fourier variables accordingly. The
positive time gaps give strict damping. Vanishing on the patch extends
to every such $y$ by a line from an interior point of the patch. Starting
at a fixed positive set of time gaps and arbitrary spatial gaps, take a
line in the time variables and continue its scalar parameter to $i$.
This gives $W(g_{L+i\ell})=0$ for a fixed strictly damped $L$ and every
real-linear form $\ell$.

For $f$ smooth of compact support take $F=f\exp(-L)$, still a smooth
compact test. In Euclidean linear coordinates, Fourier inversion gives
$$
 \chi_A f=\int \widehat F(\xi)\,g_{L+2\pi i\langle\xi,\cdot\rangle}\,d\xi .
$$
In the seminorm with polynomial weight $k$ and derivative order $j$ the
second factor is bounded by $C_{k j}(1+|\xi|^j)$, since its real
exponent is fixed. The integral therefore converges in Schwartz space
and can be paired with $W$. This proves $W(f)=W(\chi_A f)=0$.
Compact tests are dense in Schwartz space, so $W=0$. Cyclicity again
implies $v=0$. This proof also works for the empty list. The same
interchange argument is used later in the transverse Fourier analysis.

**Positive configurations without time ordering.** On a compact set of
noncoincident configurations a positive distance inside the positive
half-space, a mirror kernel $S(\Theta y,z)$ is bounded and continuous.
The two halves cannot collide. Cut out shrinking neighborhoods of equal
times and partition by time order. The resulting vectors are Cauchy
because the squared norm of a difference is at most the kernel supremum
times the squared $L^1$ difference. Permutation symmetry identifies all
limits. The pairing formula survives by continuity. A point insertion
strictly inside the half-space is obtained by approximation with bumps
of mass one. Continuity of the doubled kernel gives norm convergence.
These arguments work about any coordinate plane by Euclidean covariance.

**Spectral bottom.** Suppose $\Omega^\perp\ne0$. Its joint translation
spectrum $\Sigma$ is closed and Lorentz invariant. Since $p^0=0$ on the
forward cone forces $p=0$, the zero-energy projection is exactly the vacuum
projection. More explicitly, if a vector is invariant under all real
time translations, then $e^{iE/n}=1$ for almost every energy of its law
simultaneously for all positive integers $n$. For $E>0$ taking $n>E$
contradicts the strictly positive sine. Conversely the zero-energy fiber
is fixed by all translations. The triangular functions
$\max(0,1-n|E|)$ tend boundedly to its indicator. This constructs the
projection from continuous multipliers alone. Likewise, boost covariance
of the vector laws on $E>0$ implies invariance of $\Sigma$. An open
set is absent if and only if every such law gives it measure zero, and
a neighborhood of a boosted point pulls back to one of the original
point. The number $m$ in (2) is finite and nonnegative. For
$p=(E,\mathbf p)\in\Sigma$,
$$
 E\ge\sqrt{m^2+|\mathbf p|^2}.
$$
Indeed a timelike point may be boosted to rest, while boosts take the
energy of a nonzero null point arbitrarily close to zero. The origin itself
also forces $m=0$. Thus for two points of $\Sigma$,
$$
 \frac{E_L+E_R}2\ \ge \sqrt{m^2+|\mathbf p_R-\mathbf p_L|^2/4}
 \ \ge\ g(q):=\sqrt{m^2+q^2/4},
 \qquad q=p_{R,1}-p_{L,1}.                                         \tag{4}
$$
Use the triangle inequality on $(m,\mathbf p_R)$ and $(m,-\mathbf p_L)$.

The open-interval projection can be obtained from the bounded continuous
calculus alone. The functions
$\min(1,\max(0,n\min(E,b-E)))$ tend pointwise to $\mathbf1_{(0,b)}(E)$.
Dominated convergence against each vector law gives strong convergence,
including the correct value zero at both endpoints.

For every $b>m$, the spectral projection of $H$ on $(0,b)$ is nonzero.
Otherwise the spectrum on $\Omega^\perp$ is contained in $\{0\}\cup[b,\infty)$,
and an isolated zero there would be an eigenvalue. By totality some
word has $\mu_F((0,b))>0$, where $\mu_F$ is the energy law of $u_F$.
The spectral theorem and differentiation for $s>0$ give
$$
 Q_F(s)=\int E e^{-sE}\,d\mu_F(E)
 \ \ge\ e^{-sb}\int_{(0,b)} E\,d\mu_F(E).                            \tag{5}
$$
The last integral is strictly positive for this word. Adding back a
vacuum atom does not change either side of the derivative identity or
the restricted moment. In particular (5) requires no normalized vector
at the edge.

### 3.1. An alternative real-time hypothesis

**Proposition 1b.** The translation identity (1) follows, with
$\kappa=-1$, from the following local real-time normalization. For any
one field component $B$ and real smooth compact tests take
$$
 H_{\alpha,b}=\int \alpha(h)b(\mathbf y)T^{\rm M}_{00}(h,\mathbf y)
                 \,dh\,d^3\mathbf y,\qquad \int\alpha=1.
$$
Assume on the common field domain that
$$
 i[H_{\alpha,b},B(f)]=B(-\partial_0 f)                               \tag{5a}
$$
when $b$ is one on a ball and the exterior of the ball during
$\operatorname{supp}\alpha$ is spacelike to $\operatorname{supp}f$.
Here $b$ is compactly supported, $\alpha$ can be supported in any
sufficiently small interval about zero, and $f$ can be supported in a
sufficiently small neighborhood of the origin. Vacuum matrix elements
with arbitrary further field products on the two sides suffice.
This is the pure time-translation part of the charge condition used in
[3,8], in the present field conventions. The implication proved here
goes from the real-time normalization to the Euclidean one. We make
no converse assertion.

*Proof.* Fix a configuration with strictly ordered Euclidean times.
Select one insertion $B$ and translate it to the origin. Choose $R>0$
smaller than its time distance to all the other insertions. Choose $b$
as above, equal to one on a ball of radius greater than $2R$.
Let $\theta$ be smooth, supported inside $(-R,R)$ and one near zero.
For the configuration without any stress insertion write $S_0$ for
its Schwinger value and $\partial_{\tau_B}$ for the derivative moving
only the selected point, taken before fixing the origin.

Insert $T^{\rm M}_{00}(z,\mathbf y)$ and integrate in $\mathbf y$
against $b$. Denote the result by $g(z)$, with the external Wick
factors retained. For $-R\le\operatorname{Im}z<0$ the stress precedes
$B$ and for $0<\operatorname{Im}z\le R$ it follows $B$. These two
holomorphic readings have the weak jump
$$
 \lim_{\epsilon\downarrow0}\int\alpha(h)
     \{g(h-i\epsilon)-g(h+i\epsilon)\}\,dh
                     =-\partial_{\tau_B}S_0                           \tag{5b}
$$
for each real smooth $\alpha$ of integral one supported in $(-R,R)$.

We justify the boundary assertion. First take the other insertions at
real spacetime with arbitrary product tests. Smearing all fields except
$B$ leaves a smooth function of its real translation, since that
translation can be moved onto the other Schwartz tests. Thus the
distributional equality (5a) holds at the origin after this smearing.
This fixes the commutator with $B$ at zero as $-i\partial_{x_B^0}$
on the product without the stress insertion. It is an equality of
tempered distributions in all the remaining external differences.
Use the ordered differences of the list with $B$ fixed, deleting the
stress point. The external Fourier support is still forward in each gap.

In detail, inserting the stress before $B$ splits one such gap, with
momenta $p_L$ on the left of the stress and $p$ between the stress and
$B$. In the external difference ending at $B$ the momentum is $p_L$.
The additional real translation of the stress carries $p_L-p$. Thus
the transform of $\alpha b$ is rapidly decreasing in the difference
$p_L-p$. The factor for $-i\epsilon$ in the stress time is
$e^{\epsilon(p_L^0-p^0)}$. The other ordering gives the same estimates
with the neighboring momentum on the right. At an outer endpoint take
the missing neighboring momentum to be zero. The external time gaps
give fixed exponential damping in all external momenta and absorb
$e^{\epsilon p_L^0}$ with room to spare. On the enlarged forward cones
of Section 3 the inequality $|p|\le |p-p_L|+|p_L|$ then controls every
remaining weight. The same bounds hold for derivatives, with arbitrary
extra polynomial decay. These tests converge in Schwartz topology as
$\epsilon\downarrow0$, by first restricting to compact momentum sets.
Consequently the real distributional equality continues to the desired
external Euclidean points. The Wick factors are common to both sides.
Since $\partial_{\tau_B}=i\partial_{x_B^0}$, this proves (5b).

Next, conservation moves the derivative of $g$ onto the spatial rim,
$$
 g'(z)=-\int(\partial_j b)(\mathbf y)
           \langle\cdots T^{\rm M}_{j0}(z,\mathbf y)\cdots\rangle
           \,d^3\mathbf y .
$$
The rim is separated from $B$ even at $z=0$. At its compact set of
Euclidean configurations the two orderings are restrictions of the
same analytic function in a complex neighborhood by Section 3.
In particular $g'$ extends continuously near zero. This step concerns
the rim only. No regular value of the unsmeared charge at equal time
has been assumed.

Let $J$ be **minus** the Euclidean integral of $\partial_c\chi$
against the insertion $T^{\rm E}_{0c}$ with
$\chi(t,\mathbf y)=\theta(t)b(\mathbf y)$. The time integrand is
continuous across zero because only the rim contributes there.
For $t\ne0$ it equals
$$
 \theta'(t)g(it)+i\theta(t)g'(it)
             =\frac{d}{dt}\{\theta(t)g(it)\}.
$$
Indeed $T^{\rm E}_{00}=-T^{\rm M}_{00}$ and
$T^{\rm E}_{0j}=iT^{\rm M}_{0j}$. Integrating first outside
$(-\epsilon,\epsilon)$ gives
$J=\lim_{\epsilon\downarrow0}\{g(-i\epsilon)-g(i\epsilon)\}$.
On a small rectangle $|g'|\le C$ on both open halves. The difference
between this last jump and the jump at real offset $h$, before taking
the limit, is bounded by $2C|h|$. Test (5b) with nonnegative unit bumps
in arbitrarily small intervals. The resulting bound proves
$J=-\partial_{\tau_B}S_0$.

Sum these identities over the points of the positive group. The sum
of the individual cutoffs equals one near each such point and zero
near all negative points. Conservation allows replacement by the one
common separator in (1), tuple by tuple before smearing. A term with
no positive points has zero flux. The sum of the derivatives translates
the positive group as a whole. For the centered terms the subtracted
expectations are unchanged by this translation. After compact smearing,
translation invariance identifies the result with $-C_F'(s)$, since
moving both groups by opposite half-shifts has the same effect. This
proves (1). $\square$

The argument also allows summation and smearing before the last
one-variable step. On a compact ordered support one can use a common
$R$, $b$ in relative coordinates and $\theta$. The external gaps are
uniformly positive, so the Schwartz estimates above and the rim bound
are uniform. This gives a single weak jump and a single normalized
flux for the word.

## 4. A compact flux identity

**Lemma 3.** For every admissible $\chi$,
$$
 \int y_a\partial_c\chi\,[K_{a0c}]_s\,d^4y
        =-2\int\partial_c\chi\,[T_{0c}]_s\,d^4y.                     \tag{6}
$$

*Proof.* All quantities in this computation are Euclidean. Suppress the
brackets and write $\Theta_T=\sum_jT_{jj}$. Use the superpotential
$$
 \begin{aligned}
 B_{acb}={}&y_aT_{bc}-y_cT_{ba}
     +\delta_{bc} y_d T_{da}-\delta_{ba} y_d T_{dc}\\
   &-\tfrac13 (y_a\delta_{bc}-y_c\delta_{ba})\Theta_T .
 \end{aligned}
$$
It is antisymmetric in $a,c$. On the open set avoiding all word supports,
symmetry and conservation give
$$
                        \partial_a B_{acb}=2T_{bc}+y_a K_{abc}.       \tag{7}
$$
Indeed the first two terms give $3T_{bc}+y_a\partial_a T_{bc}$.
The next two give $\delta_{bc}\Theta_T-T_{bc}-y_a\partial_b T_{ac}$.
The last line cancels the undifferentiated trace and contributes precisely
the trace derivatives of (3). Pair (7) with $\partial_c\chi$ and integrate
by parts. Contraction with the symmetric Hessian of $\chi$ vanishes.
This is a local distributional calculation on the support of the gradient.
It never differentiates a time-ordered product through a word. Taking
$b=0$ proves (6). $\square$

Choose a smooth real step $\vartheta$ valued in $[0,1]$, zero below
$-1/2$ and one above $1/2$. Then $\eta=\vartheta'$ is supported in
$[-1/2,1/2]$ and has integral one. Use $s\ge5$ and put
$$
 f_{j,s}(x)=\int \eta(t)[K_{j00}]_s(t,x)\,dt,\qquad
 a_s(x)=-i\sum_{j=1}^3 x_j f_{j,s}(x),\qquad x\in\mathbb R^3.
$$
For the moment keep $s$ fixed. Write $|\cdot|_\infty$ for the maximum
coordinate norm. Beyond a large cube in spacetime,
$$
                   |[K_{abc}]_s(y)|\le C_s e^{-D|y|_\infty}.          \tag{8}
$$
Choose a coordinate of maximal modulus and orient it toward the insertion.
Put a plane normal to that axis a fixed distance beyond the two compact
words. Their reflected configuration defines a finite-norm vector by
Section 3. Move one unit of heat damping onto the point insertion, which
is now a vector from Lemma 2. Changing the coordinates parallel to the
plane acts on it by unitary translation. The separating distance left over
is $|y|_\infty-L_s$ with $L_s$ fixed. Cauchy–Schwarz and the spectral
theorem give (8), taking the maximum over eight choices. In particular
$a_s$ is integrable.

Take $0\le\rho\le1$
smooth on the real line, one on $[-1,1]$ and zero outside $[-2,2]$. Use
$$
 \chi_R(y)=\vartheta(y_0)\prod_{j=0}^3\rho(y_j/R).
$$
This is admissible for sufficiently large $R$ at fixed $s$. In (6) the
terms in which a derivative hits the product have bounded coefficients
$y_a\partial_c\prod_j\rho(y_j/R)$ and support in $R\le |y|_\infty\le2R$.
Their total contribution is $O_s(R^4e^{-DR})$. When the derivative
hits $\vartheta$, $c=0$ and the term $a=0$ vanishes by antisymmetry of
$K$. Dominated convergence on the remaining slab and (6) give
$$
 G_s(0):=\int a_s(x)\,d^3x=\frac{2i}{\kappa}\Phi_F(s).                \tag{9}
$$
Here $\Phi_F(s)=Q_F(s)$ under (1). For (1a) we only need (9) at
the selected separations. Thus the scalar stress channel has disappeared before the limit in $R$.
No rate for the full stress two-point function near zero mass is needed.

## 5. Uniform spatial reflection and the ordered representation

Fix one word for the next three sections. Constants may depend on it.
Two different time directions will be used for the same Schwinger function.

### 5.1. Spatial quantization

Put all spatial supports of $F$ inside $|x|_\infty<c-1$, with $c>1$,
and put $L=c+1$. Write $x=(\sigma(L+r),u)$ in a chosen coordinate
direction, where $\sigma=\pm1$, $r\ge0$ and $u$ denotes the other two
spatial coordinates. Permute the notation when needed. Quantizing through
the plane $\sigma x_1=c$ gives
$$
 f_{j,s}(\sigma(L+r),u)
     =\langle A_{s,\sigma},e^{-rH} B_{j,\sigma}(u)\rangle.              \tag{10}
$$
The right vector contains the unit heat damping and the $\eta$ smearing,
now in a direction parallel to the plane. Its energy is at least $D$ by
Lemma 2. It depends norm-continuously on $u$ with uniformly bounded norm
by unitary translations. Equation (10) holds for all $u$, including when
a transverse coordinate is larger than the longitudinal one.

The left vector comes from reflecting the pair of centered words across
this plane. We justify the uniformity in $s$. Denote spatial reflection
of the full word by $\Theta_\sigma$. The square of the left norm is the
Euclidean reading of the pair and its reflected pair. Regroup the four
factors in original time. Because perpendicular reflections commute on
points, coefficients and tensor labels, the positive-time group is
$\tau_{s/2}(F^c\,\Theta_\sigma F^c)$ and the other group is precisely its
time mirror. Spatial reflection here acts in the original coordinates
and commutes with time translation. The two positive configurations are
spatially disjoint. The unordered construction in Section 3 therefore
provides a fixed vector $W_\sigma$ with
$$
 \|A_{s,\sigma}\|^2=\langle W_\sigma,e^{-sH}W_\sigma\rangle
                  \le\|W_\sigma\|^2.
$$
The same proof applies on all six faces. Choosing a maximal coordinate
now yields the bound uniform in $s$
$$
 |a_s(x)|\le C |x|_\infty e^{-D|x|_\infty}
                      \qquad (|x|_\infty\ge L).                       \tag{11}
$$

### 5.2. Original time and momentum support

**Lemma 4.** There is a tempered distribution $W$ in the two adjacent
four-momenta $z=(p_R,p_L)$, independent of $s,x$, supported in
$\Sigma\times\Sigma$, such that
$$
 \begin{aligned}
  a_s(x)&=W\!\left[\exp\{-\lambda E(z)+iP(z)\cdot x\}\right],\\
  \lambda&=s-4,\quad E(z)=(E_R+E_L)/2,\quad P(z)=\mathbf p_R-\mathbf p_L .
 \end{aligned}                                                       \tag{12}
$$
Brackets denote evaluation on any Schwartz extension agreeing on a
neighborhood of the support.

*Proof.* Start with a component of $K$ between the two uncentered words.
Take the Fourier transform in all consecutive position differences,
including the two gaps adjacent to the insertion. In each of those gaps
one may also insert the vacuum projector $P_\Omega$. In real spacetime
the resulting distribution is then a product of vacuum distributions in
disjoint sets of field variables. This also holds for two insertions.
Each product is tempered. Translation invariance allows passage to
differences, and its Fourier–Laplace value is the product of the
corresponding continued factors. Thus putting $1-P_\Omega$ in both
gaps, by expansion into four distributions, gives exactly the two
separate word centerings after continuation. No domain of an unsmeared
field between two arbitrary Hilbert vectors is used.

Here is the one-gap support argument explicitly. Test the distribution
in real spacetime on products in the individual field variables. After
integrating out a common translation and Fourier transforming the
differences, finite sums of these tests give a dense set in the full
Schwartz space of the gap momenta. Indeed the product span is dense in
the original Schwartz space by the Schwartz kernel theorem. Integration
in the common translation coordinate is continuous and onto, with a
right inverse obtained by multiplying by a fixed Schwartz density of
integral one. Linear coordinate changes and Fourier transformation are
isomorphisms.

Let $\pi$ pick a gap momentum and let $h$ be a smooth compact multiplier
of that momentum. Translating the block to the right of this gap gives
one $U$ between two Hilbert vectors. Any already imposed projector in
another gap belongs to one of the blocks, by the factorization above.
Averaging this translation against the inverse Fourier kernel of $h$
shows that on a product test $\varphi$ the value on
$(h\circ\pi)\varphi$ is $\langle u,h(P)v\rangle$. Here $P$ denotes
the four-momentum. Inserting the vacuum projector in the chosen
gap replaces $v$ by $P_\Omega v$ with the same pair $u,v$ for every
$h$. The formula extends by addition to finite sums. Thus subtracting
this flag kills the reading if $h$ vanishes on $\Sigma$. In an internal
gap any multiplier vanishing on the forward cone kills each flag.
Multiplication by $h\circ\pi$ is continuous on Schwartz space by
the product rule. The vanishing therefore extends to every test.

If a compact momentum test is supported off the inverse image of the
relevant closed set, its projected support is compact and disjoint from
the set. Choose $h$ equal to one on the projection and zero on the closed
set. This proves each asserted support restriction. Grouping the four
flags in either order gives the intersection of the two adjacent
restrictions, with all internal momenta forward. The consequence for
Schwartz tests vanishing near this intersection follows by multiplying
by expanding compact cutoffs, which converge to the identity on each
Schwartz test.

All internal time gaps on the support of the smearing are bounded below
by a positive constant. For insertion time $t$ with $|t|<1$, the two
adjacent gaps at $s=4$ are $2+\tau_L+t$ and $2+\tau_R-t$ with
$\tau_L,\tau_R>0$. Keep their full damping at this reference separation,
and all internal damping, in the fixed distribution. More explicitly,
for a Schwartz test $h(z)$ pull it back by the projection onto the two
gaps, multiply by the ordered exponential at $s=4,x=0$, the smearing
weights and the forward-cone cutoffs of Section 3, then apply the full
momentum distribution and integrate over the compact word parameters
and $t$. The exponential absorbs every polynomial weight on the enlarged
cones. The differentiated factors grow at most polynomially there, with
degrees fixed by the seminorm and coefficients bounded on the parameter
set. The product rule bounds every resulting Schwartz seminorm uniformly
by finitely many seminorms of $h$. Truncating momentum first to compact
sets and using the extra exponential decay gives continuity in the
parameters in those seminorms. The construction therefore produces a
tempered distribution $W_j$ supported in $\Sigma\times\Sigma$.

Increasing $s$ from $4$ inserts $e^{-\lambda E(z)}$. The spatial
phases at the adjacent gaps are $e^{-i\mathbf p_L\cdot(x-x_L)}$ and
$e^{-i\mathbf p_R\cdot(x_R-x)}$, giving the factor $e^{iP(z)\cdot x}$.
This proves (12) for $f_{j,s}$ with $W_j$. Finally set
$W=\sum_j\partial_{p_{R,j}}W_j$. Differentiation of the phase in the
distributional pairing produces $-i x_j$ and preserves support. $\square$

**Compact spatial bound.** For each fixed $L$,
$$
             \sup_{|x|_\infty\le L}|a_s(x)|\le C(1+s)^N.             \tag{13}
$$
Indeed choose a single Schwartz extension
$h_y(z)=\zeta(z)e^{-E(z)+iP(z)\cdot y}$ with cutoff one around the
product of the full forward cones. This family has uniformly bounded
Schwartz seminorms for $|y|_\infty\le L$. In (12) use
$h_{x/\lambda}(\lambda z)$, since the forward cones are invariant under
positive scaling. Each derivative costs at most a factor $\lambda$ and
each polynomial weight only decreases for $\lambda\ge1$. Finite order
of $W$ proves (13). This scaling avoids exponential growth of a fixed
cutoff at slightly negative energies.

## 6. Sharp real-momentum decay

For $k\in\mathbb R^3$ put
$\widehat a_s(k)=\int a_s(x)e^{-ik\cdot x}\,d^3x$ and $G_s(q)=\widehat a_s(qe_1)$.
We prove, for every compact real interval $I$ and every $\epsilon>0$,
$$
 |G_s(q)|\le \exp\{s(\epsilon-g(q))\},\qquad
                  q\in I,\quad s\text{ sufficiently large}.           \tag{14}
$$
This step uses no point evaluation of a momentum distribution.

Fix a smooth test $\varphi$ supported in the Euclidean unit ball, and
let $\varphi_r(v)=r^{-3}\varphi(v/r)$ for $0<r\le1$.
Fourier inversion and (12) give
$$
 \int\widehat a_s(k)\varphi_r(qe_1-k)\,d^3k
    =(2\pi)^3 W\!\left[e^{-\lambda E(z)}\varphi_r(qe_1-P(z))\right].
                                                                         \tag{15}
$$
For justification, first write the left side as the pairing of $a_s$
with the Fourier transform of the translated packet. This uses (11)
and (13). The Schwartz extension of the exponential in (12), for fixed
$s$, grows at most polynomially in $x$ in each Schwartz seminorm.
Multiplying by the transformed packet gives an integrable bound in every
seminorm. Integration can then pass through $W$ by completeness of
Schwartz space and continuity, giving (15) with the displayed normalization.

Let $N$ bound both derivative order and weight order for $W$. Multiply the
test in (15) by a smooth cutoff equal to one near $\Sigma\times\Sigma$,
supported within distance $\tau$ of it, $0<\tau<1$. Obtain it by
convolving the indicator of the $\tau/2$ neighborhood with a smooth
unit-mass bump of radius $\tau/4$. Its derivatives are bounded independently
of $s,r,q$. At points contributing to any derivative, (4), the linearity
of $P,E$ and the $1/2$-Lipschitz bound on $g$ give
$$
 E(z)\ge g(q)-C_0\tau-r,\qquad 1+|z|\le C_1(2+E(z)).
$$
Here the second inequality follows from the two forward cones, with
Euclidean distance in momentum coordinates. Reserve a single factor
$e^{-E(z)}$ to absorb every weight. The product rule gives the uniform
bound on (15)
$$
 C_{\tau,\varphi}(1+s)^N r^{-3-N}
         \exp\{-(s-5)(g(q)-C_0\tau-r)\}.                             \tag{16}
$$
The order $N$ is fixed by $W$ before the packet shape is chosen.

For any integer $l\ge1$ we can arrange integral one and vanishing moments
of orders $1,\ldots,l-1$. Take a linear combination of normalized dilates
of one unit-mass bump at $l$ distinct scales in $(0,1]$. Cancellation
reduces to interpolation at zero on those scales for polynomials of
degree less than $l$. By (11) and (13) all derivatives of order $l$ of
$\widehat a_s$ are bounded by $C_l(1+s)^{N_l}$, using the integrals of
$|x|^l|a_s(x)|$. Taylor expansion therefore bounds the difference between
the left side of (15) and $G_s(q)$ by $C'_l(1+s)^{N_l} r^l$.

Choose $\tau,\alpha>0$ so that $C_0\tau+(3+N)\alpha<\epsilon/3$,
then $l$ with $l\alpha>1+\max_I g$ and set $r=e^{-\alpha s}$.
The remaining factors in (16) cost $o(s)$ in the exponent on $I$.
The Taylor error is exponentially smaller. This proves (14).

## 7. Holomorphic continuation after transverse truncation

Define $J_s(q)$ for real $q$ by the integral for $G_s(q)$ with
$u=(x_2,x_3)$ restricted to $|u|_\infty\le s^2$. From (11),
$$
 |J_s(q)-G_s(q)|\le C\int_{s^2}^\infty r^3e^{-Dr}\,dr                 \tag{17}
$$
uniformly on the entire real axis for large $s$. Indeed the complement
of the transverse square is outside the cube of radius $s^2$, whose
shell volume element is $24r^2\,dr$. Thus (14) still holds with $J_s$
after first using half the error tolerance. Fix $b>m$ and choose
$m<b'<b$. Apply (5) with $b'$ to get a single word. Using (1a) with
$\epsilon=b-b'$ in (9), and absorbing (17), gives
$$
                |J_s(0)|\ge c_F e^{-sb},\qquad c_F>0                 \tag{18}
$$
for arbitrarily large $s$. Under (1) this holds for every sufficiently
large $s$.

**Lemma 5.** The truncated functions extend to
$$
 \mathcal D_D=\mathbb C\setminus\{it:\ |t|\ge D\}
$$
and grow at most polynomially in $s$ on each compact subset.

*Proof.* On $|x_1|\le L$ the integral is entire. The part in the fixed cube
is controlled by (13) and the rest by (11). On $x_1=\sigma(L+r)$, $r\ge0$,
use (10). Let $H_D$ be the restriction to the spectral projection on
$[D,\infty)$ and $R_\sigma(q)=(H_D+i\sigma q)^{-1}$. For real $q$ the
spectral theorem replaces the integral in $r$ of
$e^{-rH_D}e^{-i\sigma qr}$ by $R_\sigma(q)$ and its first moment by
$R_\sigma(q)^2$. Absolute convergence follows from $e^{-Dr}$ and the
finite transverse area. With $\alpha=(\sigma L,u_1,u_2)$ and
$\beta=(\sigma,0,0)$ the contribution is
$$
 -i e^{-i\sigma qL}\sum_j\int_{|u|_\infty\le s^2}
 \langle A_{s,\sigma},
   (\alpha_j R_\sigma(q)+\beta_j R_\sigma(q)^2)B_{j,\sigma}(u)\rangle
 \,d^2u .
$$
In this expression the left vector may be projected to the same subspace.
The resolvent is holomorphic off the corresponding cut and its norm is
bounded by $1/\operatorname{dist}(-i\sigma q,[D,\infty))$. On any compact
subset of $\mathcal D_D$, the area and linear weight thus cost at most
$C(1+s^6)$. The transverse integrals are holomorphic by local domination.
This proves the lemma. $\square$

The order is important. Extending a bound uniform in $u$ over an infinite
transverse plane would not give an integrable estimate. We only need
the continuation of $J_s$.

## 8. Two finite rectangles

*Proof of Theorems 1 and 1a.* The assertion is vacuous if $\Omega^\perp=0$. Suppose
otherwise and assume $m<A:=D/2$. Set
$$
 h=\pi/2,\qquad d=A-m,\qquad c=d/(2h)>0,\qquad \epsilon=c/8 .
$$
Choose $m<b<m+c/2$ and then the word in (18). Put
$F_s(z)=J_s(D\sinh z)$. For $z=x+iy$, $|y|<h$, the real part of
$\sinh z$ vanishes only at $x=0$, where the imaginary part has modulus
less than one. Thus $F_s$ is holomorphic on this strip. On any fixed
compact subrectangle Lemma 5 gives $|F_s|\le e^{s\epsilon}$ for large $s$.
On its real segment (14) and (17) give
$$
 |F_s(x)|\le e^{s(\epsilon-A\cosh x+d)} .
$$
Indeed $A\cosh x-d\ge0$ and
$$
 m^2+A^2\sinh^2 x-(A\cosh x-d)^2=2Ad(\cosh x-1)\ge0.
$$

In the upper half-strip use the entire barrier $B(z)=(z-ih)\sinh z$.
Its real part is
$$
 B_R(x,y)=x\sinh x\cos y+(h-y)\cosh x\sin y\ge0
                         \qquad (0\le y\le h).
$$
First choose $\gamma>0$ small enough that $\gamma B_R\le c/4$ on
$|x|\le1$, $0\le y\le1$. Next choose $X\ge1$ with $\gamma X\ge2A$.
Finally choose $1<u<h$ so that $A\cosh X\cos u<\epsilon$.
These choices are independent of $s$.

![The strip maps into the plane cut along the two rays. The first comparison controls the upper rectangle and its reflection. The second uses the inner square. The finite dimensions are schematic.](strip.png)

On $|x|\le X$, $0\le y\le u$, set
$$
 V(z)=A\cosh z-d-i(d/h)z-\gamma B(z).
$$
At the bottom, $\operatorname{Re}V\le A\cosh x-d$. At the top,
$\operatorname{Re}V\le\epsilon$. On the sides,
$\cosh X\le2\sinh X$ gives $\operatorname{Re}V\le0$.
Apply the maximum-modulus principle to $F_s e^{sV}$ on this rectangle.
For all sufficiently large $s$,
$$
                      |F_s(z)e^{sV(z)}|\le e^{2s\epsilon}.           \tag{19}
$$

The second comparison uses $W_0(z)=A\cosh z-d-cz^2$. On the upper
half of the boundary of the unit square $|x|,|y|\le1$,
$$
 \operatorname{Re}(V-W_0)=c(2y+x^2-y^2)-\gamma B_R\ge 3c/4.
$$
Indeed either $|x|=1$ or $y=1$. Equations (19) and $2\epsilon=c/4$
give $|F_s e^{s W_0}|\le e^{-sc/2}$ there. Apply the upper comparison
to $F_s(-z)$ to obtain the same estimate on the lower half, using
evenness of $W_0$. The second maximum-modulus application now gives
$$
                   |J_s(0)|\le e^{-s(m+c/2)} .
$$
The upper bound holds at every sufficiently large $s$. Thus it
contradicts (18) since $b<m+c/2$. The argument includes $m=0$
and never requires a logarithm at a zero of a holomorphic function.
The spectral theorem gives the semigroup bound. For
$\operatorname{Re}z<D/2$ the same calculus gives the reduced resolvent
estimate $\|(H-z)^{-1}\| \le (D/2-\operatorname{Re}z)^{-1}$ on
$\Omega^\perp$. $\square$

### 8.1. Spectra of the generator and the transfer operator

In the nontrivial case there are no holes in the energy half-line.
Write $P=P_\Omega$ and $U_t=e^{-tH}$. For every $t>0$,
$$
 \begin{aligned}
 \operatorname{spec}(H|_{\Omega^\perp})&=[m,\infty),\\
 \|U_t-P\|&=e^{-tm},\\
 \operatorname{spec}(U_t-P)&=[0,e^{-tm}],\\
 \operatorname{spec}(U_t)&=\{1\}\cup[0,e^{-tm}].
 \end{aligned}                                                       \tag{19a}
$$
Indeed, for any $b>m$, Section 3 gives a joint spectral point with
$0<E<b$. Boost in a coordinate direction with sign chosen so that the
energy increases continuously from $E$ to infinity. This gives energy
$b$. Closedness of the energy spectrum supplies the endpoint $m$.
The spectral theorem now gives (19a), with zero included by closure.
This argument applies even to isolated mass shells. In particular, by
(2), a positive spin-two edge is equivalent to $\|U_t-P\|<1$ at one
positive time. In the trivial theory $U_t=P$ and the gap inclusion in
Theorem 1 holds for every $D$.

## 9. Exact edge and a single measurement

**Corollary 6.** In a nontrivial theory satisfying the field, stress and
Ward assumptions, (2) holds. In particular the timelike spin-two measure
cannot be empty. For any $a>0$ let $\Phi_a=e^{-aH}K_{012}(0)\Omega$
in Minkowski component notation. Then
$$
 D_*=-\lim_{t\to\infty}\frac1t
             \log\langle\Phi_a,e^{-tH}\Phi_a\rangle .                \tag{20}
$$
For $\lambda\ge0$ the following three statements are equivalent.

* The spin-two mass measure vanishes on $(0,\lambda)$.
* The energy law of $\Phi_a$ vanishes on $[0,\lambda)$.
* For some $C>0$ and all sufficiently large $t$,
  $\langle\Phi_a,e^{-tH}\Phi_a\rangle\le C e^{-\lambda t}$.

In particular this last estimate gives $m\ge\lambda/2$.

*Proof.* The stress spectral support away from the origin belongs to
$\Sigma$. Indeed spectral projections annihilating that sector annihilate
every centered, smeared stress vector. Equivalently, each damped stress
component has spectral measure obtained by multiplying the corresponding
diagonal measure by $e^{-2p^0}$. The weight is strictly positive.
Boosting to rest gives $m\le D_*$. Every finite $D$ with $0<D<D_*$
satisfies Theorem 1. As $m$ is finite this excludes $D_*=+\infty$ and
proves $D_*\le2m$ also when $D_*=0$. The lower bound $D_*$ on spin-two
masses itself holds almost everywhere, by taking a countable limit from
below. No atom at the infimum is required.

For the single measurement we give a finite rotation argument. It addresses
the possibility that a particular component misses part of the spectrum.
In a spectral representation let $t$ be a stress amplitude, and use $K$
also for the symbol of (3) at $(p,t)$, omitting its common factor $i$.
Set $C_{ij}=K_{0ij}$ for spatial $i,j$. Let $u=p^2$ and $\tau=g^{ab}t_{ab}$.
Symmetry and conservation give
$$
 \sum_{i=1}^3 C_{ii}=0,\qquad p^c K_{abc}=0,\qquad
 p^a K_{abc}=u\,t_{bc}+\tfrac13(p_bp_c-u g_{bc})\tau .
$$
For example the first sum is $p_0t_{00}-\sum_i p_i t_{i0}$.
At $u>0$ the last expression is $u$ times the spin-two part of $t$.
Also $p_0 K_{abc}=p_a K_{0bc}-p_b K_{0ac}$ since $K$ is a curl.

If the energy projection below $\lambda$ kills $\Phi_a$, it kills
every spatial rotation of this vector. Indeed rotations fix the vacuum,
commute with $H$ and carry the two spatial slots to the corresponding
ordered orthonormal pair. Heat damping has no zeros. Taking the six
ordered pairs of distinct coordinate axes therefore gives $C_{ij}=0$
for $i\ne j$ almost everywhere at $p^0<\lambda$. Taking also the pairs
$(e_i+e_j)/\sqrt2,(e_i-e_j)/\sqrt2$ gives
$(C_{ii}-C_{ij}+C_{ji}-C_{jj})/2=0$ there. Each pair extends to a proper
rotation. These finitely many identities hold together off a common null
set. The zero trace now gives every $C_{ii}=0$. At $p^0>0$ contraction
in the last slot gives $K_{0i0}=0$, hence the curl identity gives $K=0$.
Thus there is no timelike spin-two amplitude with energy below $\lambda$.

The closed support of the timelike spin-two contribution is invariant
under boosts. Indeed on $u>0$ project by the covariant expression in
the last contraction and take the support of the resulting positive
matrix measure. Invertible changes of tensor basis preserve its open
null sets. Taking the closure preserves invariance as well. Boosting a
timelike point of this support to rest shows that its mass is at least
$\lambda$. Conversely, Lemma 2 gives the energy bound from the mass
bound, with $\lambda=0$ immediate. This proves the first equivalence.

The finite energy law $\nu_a$ of $\Phi_a$ is therefore supported on
$[D_*,\infty)$ and $\nu_a([0,b))>0$ for every $b>D_*$. For $t\ge0$,
$$
 0<\nu_a([0,b))e^{-bt}\le
 \langle\Phi_a,e^{-tH}\Phi_a\rangle\le\|\Phi_a\|^2 e^{-D_*t}.
$$
Taking logarithms, dividing by $-t$ for $t>0$ and letting $b\downarrow D_*$
proves (20) and the last equivalence. The Euclidean measurement is at
time separation $t+2a$ with the reflected adjoint, including the
normal-index sign. $\square$

**Exact spectral weight.** One can also read off the equivalence directly
from the Källén–Lehmann coefficients. For real contravariant test vectors
$a,b$, write $\pi(a,b)=p(a)p(b)/p^2-g(a,b)$, where $p(a)=p_\mu a^\mu$. On the open timelike cone the two-point
measure of $T(a,b)$ is
$$
 \pi(a,b)^2\,d\Sigma_0+
 \left(\tfrac12\pi(a,a)\pi(b,b)+\tfrac16\pi(a,b)^2\right)d\Sigma_2 .
$$
Here $\Sigma_0$ uses the scalar normalization $\pi\otimes\pi$.
Indeed at rest symmetrizing $a\otimes b$ gives squared norm
$(\pi(a,a)\pi(b,b)+\pi(a,b)^2)/2$ on the transverse space. Removing
the trace subtracts $\pi(a,b)^2/3$. Covariance extends the formula to
each shell. This is a pointwise contraction of a matrix measure, so
continuous momentum-dependent test vectors are allowed, by compact
exhaustion for unbounded weights.

Choose $a=p_0 e_1-p_1 e_0$, $b=e_2$. Then $\pi(a,b)=0$ and the
derivative phase has modulus one. The full vacuum measure of the curl is
$$
 dM_{K_{012}}(p)
   =\tfrac12(p_0^2-p_1^2)\left(1+\frac{p_2^2}{p^2}\right)d\Sigma_2(p)
                    \qquad (p^2>0),                                  \tag{21}
$$
with zero contribution elsewhere by Lemma 2's algebra. The multiplier
is strictly positive throughout the open timelike cone. For the damped
correlator in (20) integrate (21) against $e^{-(t+2a)p^0}$, where $a$
again denotes the damping time. This proof identifies even the null
sets in **four-momentum**, before projection onto the energy axis.

**A shorter sufficient test.** The implication from the large-time
estimate to the half-gap also works without identifying the invariant
support of the spin submeasure. For $\lambda>0$ any positive spectral
weight below $\lambda$ gives positive weight below some $b<\lambda$,
contradicting the estimate by the lower Laplace bound. The finite
rotation argument then kills all components of $K$ at $0<p^0<\lambda$.
At the origin the derivative kills the amplitude. This energy bound in
each coordinate quantization is exactly the input used after Lemma 2.
Sections 3–8 apply with $D=\lambda$. This route still uses the
relativistic spectrum of the **whole** theory in (4).

### 9.1. A measurement with no derivatives

The off-diagonal spatial stress $T_{12}$ provides two more tests. They use
the same hypotheses as Theorem 1. At a single spatial point, scalar weight
can lower the observed rate. At zero spatial momentum, an appropriate
limiting procedure removes that weight.

**Corollary 7.** Let $v_a=e^{-aH}T_{12}(0)\Omega$ for $a>0$.

1. If $\langle v_a,e^{-tH}v_a\rangle=O(e^{-Dt})$ as $t\to\infty$
   with $D>0$, the reduced spectrum is contained in $[D/2,\infty)$.
2. Let $\mathsf E_{\mathbf P}$ be the spatial momentum projection measure.
   In the following normalization the spatial momentum measure
   $B\mapsto\langle v_1,e^{-tH}\mathsf E_{\mathbf P}(B)v_1\rangle$
   has a continuous density $C_t(k)$ with respect to $d^3 k$ for $t\ge0$.
   For any probability density $w$ on $\mathbb R^3$ the limit
   $$
    R(t)=\lim_{\epsilon\downarrow0}\int w(k)C_t(\epsilon k)\,d^3k
    =\frac14\int_{(0,\infty)} e^{-(t+2)M}\,\frac{d\sigma_2(M)}{M}       \tag{22}
   $$
   exists. In a theory with excitations, $-\log R(t)/t\to D_*$.
   For $D>0$, $R(t)=O(e^{-Dt})$ is equivalent to
   $\sigma_2((0,D))=0$ and implies $m\ge D/2$.

*Proof.* Put $p=(E,k)$, $M=\sqrt{p^2}>0$. The diagonal formula preceding
(21) gives the following timelike weights of $T_{12}$ against the scalar
and spin-two coefficients, respectively,
$$
  \frac{k_1^2k_2^2}{M^4},\qquad
  \frac12+\frac{k_1^2+k_2^2}{2M^2}+\frac{2 k_1^2 k_2^2}{3M^4}.        \tag{23}
$$
Both are nonnegative and the second is at least $1/2$. There is no vacuum
term since spatial rotations force $\langle T_{12}\rangle=0$. The first
assertion follows from positivity of the energy law. The bound excludes
any energy below $D$ in this vector. By (23) there is no spin-two measure
there either, so the curl has energy at least $D$ in every quantization.
The argument after Lemma 2 applies. Conversely a positive physical gap
gives exponential decay of this correlator because $v_a\perp\Omega$.

To prove (22), write $d\Sigma_j=d\sigma_j(M)\,d^3k/(2E)$ in the
disintegration of Section 2, with $E=\sqrt{M^2+|k|^2}$ and
$j=0,2$. Define the following two measures on $[0,\infty)$,
$$
 d\theta_j(M)=\frac{e^{-M}}{M^4}d\sigma_j(M)\quad (M>0),\qquad
 \theta_2\{0\}=0 .
$$
Place the null-orbit coefficient of the longitudinal tensor in
$\theta_0\{0\}$, with shell measure $d^3k/(2|k|)$. This coefficient
is finite by local finiteness on a compact patch away from zero.

Both measures are finite, including in the absence of a mass gap. Indeed
integrate the $T_{12}$ measure against $e^{-E/2}$ on the patch
$1\le k_1,k_2\le2$, $0\le k_3\le1$. This integral is finite by temperedness.
On the patch $E\le M+3$, and both weights in (23) dominate
$2/(3M^4)$. The product $e^{-(M+3)/2}/(M+3)$ is bounded below by a
positive constant times $e^{-M}$. This proves the assertion simultaneously
at small and large mass.

Put $N_0=k_1^2 k_2^2$ and
$N_2=M^4/2+M^2(k_1^2+k_2^2)/2+2k_1^2k_2^2/3$.
The density at time separation $t+2$ is
$$
 C_t(k)=\sum_{j=0,2}\int_{[0,\infty)}
             e^{M-(t+2)E}\frac{N_j(M,k)}{2E}\,d\theta_j(M).            \tag{24}
$$
Define the integrand to be zero at $E=0$. Since $0\le N_j\le 2E^4$,
it is bounded by $E^3e^{-E}\le27$ and tends to zero at the origin.
It is continuous in $k$ for every mass, including zero. Dominated
convergence first against $\theta_j$ and then against $w(k)d^3 k$ proves
(22). At $k=0$ only $N_2=M^4/2$ survives on positive masses. Thus the
Laplace measure of $R$ has the same null sets as $\sigma_2$.
The bounds used for (20) now give the asserted rate and equivalence.
$\square$

For a uniform density on the unit cube, (22) is the limit of the spectral
weight in a shrinking cube divided by its volume. The width tends to zero
**at fixed time**. A fixed nonzero width can retain scalar weight at lower
energies. No interchange of these two limits is used.

### 9.2. A fixed spatial momentum measurement

There is a way to keep the momentum region **fixed** and still recover
the exact spin-two threshold from the $T_{12}$ two-point function. Use
fixed reference units of energy and inverse time as in (24). Let $\omega$
be normalized Lebesgue measure on $Q=(-1,1)^3$. For $k=(x,y,z)$ put
$k'=(z,y,x)$ and $\delta(k)=z^2-x^2$.

**Corollary 8.** In a theory with excitations the single reading
$$
 B(t)=2\int_Q z^2(z^2-x^2)\,C_t(x,y,z)\,d\omega(k)                       \tag{25}
$$
is positive at every $t\ge0$, has logarithmic rate $D_*$ and satisfies
$$
 B(t)=O(e^{-Dt})\quad\Longleftrightarrow\quad\sigma_2((0,D))=0
 \quad\Longrightarrow\quad m\ge D/2
$$
for every $D>0$. This uses just a bounded signed multiplier on $Q$.
In particular it can be applied to the spatial spectral measure in
Corollary 7, with the same constant volume normalization.

*Proof.* Change variables by $k\mapsto k'$ in half the integral. Then
$B(t)$ is the $\omega$-average of the following expression,
$$
 \begin{aligned}
 &\delta(k)\bigl[z^2 C_t(k)-x^2 C_t(k')\bigr]\\
 &\hspace{1em}=\int_{(0,\infty)}e^{M-(t+2)E}
 \frac{\delta(k)^2(M^4+M^2 y^2)}{4E}\,d\theta_2(M).
 \end{aligned}                                                         \tag{26}
$$
Indeed $E$ is unchanged. The terms in $x^2y^2$ cancel, for both channels
and also at zero mass. The remaining numerator in (24) gives (26).
Thus the signed measurement is a positive Laplace transform. Its value
at zero is finite by the uniform bound in (24). Its energy support is
bounded below by $D_*$. For any $b>D_*$ choose $D_*<b'<b$. The interval
$(0,b')$ has positive $\theta_2$ mass. For $M$ in this interval and
$\|k\|_\infty<(b-b')/2$, one has $E<b$. In that open cube intersected
with $Q$ the set $\delta(k)\ne0$ has positive volume, and the integrand
there is strictly positive. Retaining this region at time zero gives
a constant $c_b>0$ such that
$$
             c_b e^{-tb}\le B(t)\le B(0)e^{-tD_*}.
$$
This also works for $D_*=0$. Taking logarithms, then $b\downarrow D_*$,
proves the claims by Theorem 1. $\square$

Equation (26) also works with a different fixed probability law on the
cube if the paired expression on its left is used directly. It suffices
that every neighborhood of zero give positive weight to $\delta\ne0$.
The signed version (25) uses invariance under the coordinate interchange.
Positivity holds for the combined exact reading. Subtraction can amplify
relative errors in data with a large scalar contribution.

### 9.3. Unweighted windows at finite resolution

If the measurement must use only positive averages, the required momentum
resolution can be quantified. Let $\omega$ now be any probability law on
$[-1,1]^3$ and let $r(t)>0$ tend to zero. Write
$$
 A_r(t)=\int C_t(r(t)k)\,d\omega(k),\qquad
 r_\beta(t)=e^{-\beta t}.
$$
For the uniform law this divides the weight in the cube of half-width
$r(t)$ by its volume.

**Corollary 9.** In a theory with excitations the following hold for $D>0$.

1. For **any** such $r$, $A_r(t)=O(e^{-Dt})$ implies $D\le D_*$
   and hence $m\ge D/2$.
2. If $\beta\ge D/8$, then
   $$
     A_{r_\beta}(t)=O(e^{-Dt})\quad\Longleftrightarrow\quad
                       \sigma_2((0,D))=0 .                             \tag{27}
   $$
   The constant $1/8$ is optimal uniformly over these theories, even
   for the uniform cube.
3. More precisely, for $\int x^2y^2\,d\omega>0$ and $\beta>0$ the
   exponential bound on the left of (27) is equivalent to
   $$
      D\le D_*\quad\text{and}\quad M+4\beta\ge D
                   \quad\text{for }\theta_0\text{-almost every }M.     \tag{28}
   $$
   A rate independent of prior knowledge of $D_*$ can be read with
   $r(t)=e^{-t^2}$, for which $-\log A_r(t)/t\to D_*$.

*Proof.* Fix $D_*<b'<b$. For large $t$, all $M\in(0,b')$ obey
$E(M,r(t)k)\le b$ on the cube. In (24) retain only this spin-two mass
interval and replace the time factor $e^{-tE}$ by $e^{-tb}$. The
remaining time-zero average tends by (22), with the restricted mass
measure, to a strictly positive number. Thus $A_r(t)\ge c_b e^{-tb}$
eventually for some $c_b>0$. This proves the first part.

Now suppose $D\le D_*$. The spin term in the average is at most
$27\|\theta_2\|e^{-tD}$, where $\|\theta_j\|$ denotes total mass. Even
without using Theorem 1 the scalar part is at most
$\|\theta_0\|r(t)^3/2$. Indeed $E\ge |r(t)x|$ and
$e^{M-(t+2)E}\le 1$. This proves the reverse implication for
$r(t)=e^{-Dt/3}$ and, by taking $D=D_*$ in these two estimates, the
logarithmic limit for $e^{-t^2}$.

For the sharper bound use Theorem 1. All positive-energy invariant
masses are at least $D/2$, by boosts. This includes $\theta_0$-almost
every mass. To see this directly, use the positive-energy mass marginal
of the shear vector at separation $1/2$. It is given by integrating (24)
at $t=-3/2$ over all momenta and restricting both mass integrals to the
tested set. This formula at positive separation follows from the same
shell decomposition. On the patch used in Section 9.1, both reweighted
kernels at this separation dominate $e^{-3}/8$. Indeed $N_j\ge1/2$ and
$e^{M-E/2}\ge e^{-3}e^{E/2}\ge e^{-3}E/2$. Hence a null marginal on a mass
set forces both measures to vanish there.

For $r=r_\beta$ we can therefore bound the scalar integrand by
$$
                  D^{-1} e^{-t(M+4\beta)}.
$$
This proves sufficiency in (28), even without a mixed moment condition.
If $\beta\ge D/8$, then $M+4\beta\ge D/2+4\beta\ge D$ almost everywhere,
giving (27).

Conversely, suppose the exponential bound holds. The first part and
Theorem 1 again give $M\ge D/2$ for $\theta_0$-almost every $M$.
If (28) fails, there are $b'<b<D-4\beta$ with $\theta_0((0,b'))>0$.
For large $t$ the corresponding energies are at most $b$ and the
scalar integrand is at least
$$
              \frac{e^{-2b}}{2b} x^2 y^2 e^{-t(b+4\beta)} .
$$
The mixed moment makes the integrated prefactor positive, contradicting
the bound. This needs no isolated scalar particle. For the uniform cube
the mixed moment is $1/9$. Section 10 gives the example for optimality.
$\square$


### 9.4. A fixed spatial cube

Fourier measurements can be replaced by position-space data in
an arbitrarily small fixed cube. At time separation $t+2$ use
$$
 G_t(\mathbf r)=\langle v_1,e^{-tH}e^{i\mathbf P\cdot\mathbf r}v_1\rangle
             =\int_{\mathbb R^3} e^{ik\cdot\mathbf r} C_t(k)\,d^3 k .
$$
Fix any length $a>0$. For each coordinate $j$ define
$$
 P_j F(\mathbf r)=\frac{1}{2a}\int_{-a}^a F(\mathbf r+u e_j)\,du,\qquad
 D_j F(\mathbf r)=\frac{F(\mathbf r+a e_j)-F(\mathbf r-a e_j)}{2a}.
$$
Use $B_z=P_1^2P_2^2D_3^2$, $B_x=P_1D_1P_2^2P_3D_3$ and
$F^\#(\mathbf r)=\overline{F(-\mathbf r)}$. Set
$$
 Y_i(t)=\operatorname{Re}\{ B_i[(B_iG_t)^\#]\}(0),\qquad
 L_a(t)=2\big(Y_z(t)-Y_x(t)\big).                                    \tag{29}
$$

**Corollary 10.** In a nontrivial theory $L_a$ is positive for $t\ge0$,
has logarithmic rate $D_*$ and uses only $\|\mathbf r\|_\infty\le4a$.
For every $D>0$, the spin-two hypothesis at $D$ is equivalent to
$L_a(t)=O(e^{-Dt})$. Even an upper bound $C e^{-Dt}$ at arbitrarily
large times is equivalent. For continuous data with uniform error at
most $\epsilon$ on the cube at one time, the error in (29) is at most
$4\epsilon/a^4$.

*Proof.* Each $B_i$ moves every coordinate by at most $2a$ and has
supremum norm bound $1/a^2$, since an average has norm one and the
endpoint difference has norm at most $1/a$. This proves locality and
the error estimate. On a plane wave the two one-coordinate operations
multiply by $p(u)=\sin(au)/(au)$, $p(0)=1$, and $iu p(u)$ respectively,
with $u$ the momentum component. Hence the two blocks multiply by
$-z^2 P^2$ and $-xz P^2$, where $P=p(x)p(y)p(z)$. Reflection and
conjugation take a multiplier to its complex conjugate. Consequently
$$
 L_a(t)=2\int_{\mathbb R^3} z^2(z^2-x^2)|P|^4 C_t(k)\,d^3k .           \tag{30}
$$
Fubini applies because the original spectral measure is finite and
the operations use finite signed measures. The fourth moments are
also finite. Multiplying the kernel bound $E^3e^{-E}$ in Section 9.1
by $\|k\|_\infty^4(1+\|k\|_\infty)^n$ costs at most
$\exp(1)(n+7)!$ for any integer $n>3$, since $\|k\|_\infty\le E$.

The weight $|P|^4$ is unchanged under $x\leftrightarrow z$, lies
between zero and one, and is positive near zero. Equation (26)
therefore gives a positive Laplace transform. Its lower estimate
in the proof of Corollary 8 uses only an arbitrarily small open
momentum patch near zero, so it is unchanged up to a positive
constant. In particular every $b>D_*$ gives a lower bound
$c_b e^{-bt}$ for all $t\ge0$. Taking $D_*<b<D$ excludes even a
sparse upper bound at $D$. The same argument works with any continuous
weight in $[0,1]$ invariant under the swap and equal to one at zero.
$\square$

For approximate data, suppose that at the same arbitrarily large times
both the observed reading and the absolute uniform error are bounded
above by $C e^{-Dt}$. Then $D\le D_*$, hence $m\ge D/2$. This follows
with the enlarged constant $(1+4/a^4)C$ in the exact upper bound.


### 9.5. Two fixed spatial positions

There is a second construction which avoids the spatial integral
altogether. It uses two short time intervals. The only observable
is the real part $G(s,x)$ of the Euclidean $T_{12},T_{12}$ two-point
function at displacement $(s,x,0,0)$. Here $s$ denotes the full time
separation. Fix $a>0$, choose $c>a$, and use time units in which
the integration step is one. At matched Euclidean radius $u>a$ take
$$
 A(u)=G(u,0),\qquad B(u)=G(\sqrt{u^2-a^2},a),\qquad
 Z(u)=A(u)+\frac{u^2}{a^2}\big(B(u)-A(u)\big).
$$
Define the measured quantities
$$
 \begin{aligned}
 I(s)&=(s+1)A(s+1)-sA(s)-\int_s^{s+1} Z(u)\,du,\\
 r&=t+c,\qquad J_a(t)=\frac{I(r+1)-I(r)}{(r+2)^2}.
 \end{aligned}\tag{31}
$$

![Left, the measured time windows at two spatial positions. Dashed arcs match points at equal Euclidean radius. Right, the equivalent positive weight on the reflected curl correlator $F$.](positions.png)

**Corollary 11.** For every $t\ge0$ there is a $\xi\in(r,r+2)$ such that
$$
 J_a(t)=\frac{\xi}{(r+2)^2}
       \langle\Phi_{c/2},e^{-(\xi-c)H}\Phi_{c/2}\rangle .              \tag{32}
$$
Thus in any nontrivial theory $J_a(t)>0$,
$-\log J_a(t)/t\to D_*$, and for every $D>0$
$$
 J_a(t)=O(e^{-Dt})\quad\Longleftrightarrow\quad
 \sigma_2((0,D))=0\quad\Longrightarrow\quad m\ge D/2 .
$$
An upper bound by $C e^{-Dt}$ at arbitrarily large times suffices.
The error in $J_a(t)$ is at most $(1+4/a^2)\epsilon$ when both input
functions are known to absolute error $\epsilon$ on $[r,r+2]$.

*Proof.* In the $01$ plane use the real symmetric part $W$ of the
two-point matrix of the pair $(T_{02},T_{12})$ in Euclidean components.
This pair transforms as a vector under rotations in the plane. At
$(s,0)$ the mixed entry is zero by a spatial half-turn reversing the
first and third axes. Write $W_{11}(s,0)=f(s^2)$ and
$W_{00}(s,0)=f(s^2)+s^2g(s^2)$. Both functions are smooth at positive
argument. Rotating the axial configuration to $(s,x)$ gives, with
$q=s^2+x^2$,
$$
 W_{11}= f(q)+x^2g(q),\qquad W_{00}=f(q)+s^2g(q),\qquad
 W_{01}=sxg(q).
$$
In particular $G=W_{11}$, $A(u)=f(u^2)$ and $Z(u)=W_{00}(u,0)$.
Thus (31) uses no time-index measurement.

Apply the curl in both slots. The two derivatives on opposite slots
give a minus sign by translation invariance. Reflection contributes
another minus sign because $K_{012}$ has one time index. The real
symmetric part suffices since the two mixed derivatives agree.
With $h(q)=2f'(q)-g(q)$ the reflected curl correlator is
$$
 \begin{aligned}
 F(s)&=\left[\partial_s(\partial_s W_{11}-\partial_x W_{01})
          +\partial_x(\partial_x W_{00}-\partial_s W_{01})\right]_{x=0}\\
     &=\left[\partial_s(s h(q))+\partial_x(x h(q))\right]_{x=0}
       =2h(s^2)+2s^2h'(s^2).
 \end{aligned}
$$
The two reflected insertions are separated, so (20) uses precisely this correlator. In detail,
$F(s)=\langle\Phi_{c/2},e^{-(s-c)H}\Phi_{c/2}\rangle$ for $s\ge c$.
Define $P(s)=s A(s)-\int_r^s Z(u)\,du$. Direct differentiation gives
$$
 P'(s)=s^2h(s^2),\qquad P''(s)=s F(s).
$$
Now $I(s)=P(s+1)-P(s)$. The mean value theorem applied first to
$I$ and then to $P'$ proves (32). Equivalently the numerator of
(31) is the integral of $P''(r+u+v)$ over the unit square. Grouping by $s=r+u+v$ gives the triangular
weight $w_r(s)=1-|s-r-1|$ on $[r,r+2]$ in Figure 2.

Apply Corollary 6. The upper bound at $D_*$ is preserved and, for
each $b>D_*$, the lower bound in (32) is at least
$r c_b e^{-(t+2)b}/(r+2)^2$. The polynomial loss can be absorbed
by any further increase in $b$. This proves the rate, including
$D_*=0$, and the sparse equivalence. The implication to the half-gap
can also be read directly from (32). Any positive spectral weight of
$\Phi_{c/2}$ below $D$ would give the same lower bound with some
$b<D$. The shorter sufficient test in Section 9 then applies.

Finally, since $u>a$, the sum of the absolute coefficients of $A,B$
in $Z$ is $2u^2/a^2-1$. The total absolute coefficient at the three
endpoints in the numerator of (31) is $4(r+1)\le(r+2)^2$. Each of
the two unit intervals costs at most $2(r+2)^2\epsilon/a^2$ in
integral error. This proves the stated stability bound. Thus the
approximate-data implication after Corollary 10 holds also for (31),
including piecewise constant inputs. The error must be controlled
on each sampled window. No inference from a single finite window
is claimed. $\square$

### 9.6. Two components at a single spatial point

If one can also measure the connected energy-density autocorrelation,
there is a simpler option. Use the same stress normalization for both
components. For $t\ge0$ set
$$
 \begin{aligned}
 B(t)&=G_{12,12}(t+2),\qquad C(t)=G_{00,00}(t+2),\\
 G_{ab,ab}(u)&=\langle T_{ab}(u,\mathbf 0)T_{ab}(0)\rangle_{\rm conn},
 \qquad Y(t)=15B(t)-C(t).
 \end{aligned}                                                       \tag{33}
$$
Here the indices are fixed and the separation is Euclidean. Both
components are even under time reflection. The two Wick factors
in $T_{00}$ give one minus sign at each insertion, which cancel in
the product. Centering removes the vacuum atom, in particular from $C$.

**Corollary 12.** For the measures in (24) one has
$$
 \boxed{\displaystyle
 Y(t)=\int_{(0,\infty)}\!\int_{\mathbb R^3}
  e^{M-(t+2)E}\frac{15 M^4/2+5 M^2|k|^2}{2E}\,d^3 k\,d\theta_2(M).}
                                                                        \tag{34}
$$
In a theory with excitations $Y(t)>0$ and $-t^{-1}\log Y(t)\to D_*$.
An upper bound $Y(t)\le c e^{-Dt}$ for arbitrarily large $t$ at fixed
$c>0$ is equivalent to the spin-two threshold at $D>0$. It implies
$m\ge D/2$. The data consist of two ordinary autocorrelations at one
time separation and zero spatial displacement for each $t$.

*Proof.* The $00$ projector is $\pi_{00}=|k|^2/M^2$ on a timelike
shell. The diagonal spin-two coefficient is $2\pi_{00}^2/3$.
Consequently $C$ is the integral over $k$ of (24) with numerators
$|k|^4$ and $2|k|^4/3$. The scalar formula includes the atom at zero
mass, since on the null orbit $p_0^4=|k|^4$. These integrals are finite
by the same heat bounds as in Section 9.1. For any radial integrable
weight with finite fourth moment,
$$
  \int |k|^4 w(|k|)\,d^3 k=15\int k_1^2 k_2^2 w(|k|)\,d^3k .
$$
For a direct verification sum
$3x^2y^2+2[(x+y)/\sqrt2]^2[(x-y)/\sqrt2]^2$ over the three cyclic
pairs $(x,y)$ of coordinates. This gives $|k|^4$. Each of the six
products has the same integral by orthogonal changes of variables.
This proves the identity without choosing a direction at $k=0$.

Subtracting cancels both the scalar term and the quartic part of
the spin-two term. The remaining numerator is
$15[M^4+M^2(k_1^2+k_2^2)]/2$. Replacing $k_1^2+k_2^2$ by
$2|k|^2/3$ under radial integration gives (34). For any $b>D_*$
choose $D_*<b'<b$. The positive measure of $0<M<b'$ and a sufficiently
small ball of $k$ give a strictly positive weight at $E<b$. The
integrand is positive on every massive shell, and $E\ge M$. Hence
$c_b e^{-bt}\le Y(t)\le Y(0)e^{-D_* t}$ for all $t\ge0$. These bounds
prove the assertions, including the case $D_*=0$. $\square$

**Errors.** Suppose the observed pair is $\widehat B,\widehat C$.
For an upper certificate it suffices that
$B\le\widehat B+\epsilon$ and $C\ge\widehat C-\epsilon$ on the common
sampled times. Use
$$
                 15\widehat B-\widehat C+16\epsilon\le c e^{-Dt}.
$$
With two-sided errors of at most $\epsilon$ the absolute error in $Y$
is at most $16\epsilon$. Cancellation can produce a small difference
of much larger signals. This is an absolute error estimate and gives
no fixed relative accuracy as time increases.

**Finite-time upper bounds.** For a theory with excitations fix $h>0$
and put $u=t+2$. The following corrected effective mass gives a tighter
upper bound than the ordinary logarithmic ratio,
$$
 m\le D_*\le
 L_h(t):=-\frac1h\log\frac{Y(t+h)}{Y(t)}
      -\frac{3}{2h}\log\frac{u+h}{u},
 \qquad L_h(t)\downarrow D_* \quad(t\to\infty).                       \tag{35}
$$
Thus a test $L_h(t)\ge D$ at arbitrarily large times is equivalent
to $D_*\ge D$. A single finite pair supplies only the upper bound
in (35). In particular if $0<b\le Y(t+h)$ and $Y(t)\le a$, one may
replace the ratio in (35) by $b/a$ for an upper certificate.
The preceding error estimate gives such $a,b$ whenever the lower
estimate at the later time is positive.

To prove (35), put $Z(t)=u^{3/2}Y(t)$. In (34) use radial coordinates
and change variables to $z=u(E-M)$. Since
$4\pi |k|^2\,d|k|/(2E)=2\pi\sqrt{E^2-M^2}\,dE$, this gives
$$
 Z(t)=10\pi\int_{(0,\infty)}\!\!\int_0^\infty
 M^2 e^{M-uM-z}\sqrt{z}\sqrt{2M+z/u}
 \left[(M+z/u)^2+M^2/2\right]dz\,d\theta_2(M).
$$
For fixed $M,z>0$ the last two factors depending on $u$ are decreasing
and log-convex. Indeed $u^{-j}$ is log-convex for $j\ge0$, positive
sums preserve log-convexity by Hölder's inequality, and positive powers
preserve it as well. Consequently $e^{tD_*} Z(t)$ is nonincreasing and
$Z$ is log-convex, by the same integral inequality. Increments of
$\log Z$ over intervals of fixed length $h$ are nondecreasing. Thus
$L_h(t)$ is nonincreasing and at least $D_*$. Its limit equals $D_*$
since the average of $L_h(jh)$ for $0\le j<n$ is
$(\log Z(0)-\log Z(nh))/(nh)$, which tends to $D_*$ by (34).
The term $3/2$ comes from the three spatial momentum coordinates.

## 10. Optimality

Take the real free scalar field of mass $M>0$ and its normal-ordered
symmetric stress tensor. We recall the properties needed for this
example. In the symmetric Fock representation on the positive mass
shell the vacuum is the unique translation-invariant vector. The one-particle
Hamiltonian is multiplication by $\sqrt{M^2+|\mathbf p|^2}$ and adds on
tensor products. Thus $m=M$. Products of smeared scalar fields generate
the finite symmetric tensors densely.

The usual finite-particle Schwartz domain works for the fundamental
field, its derivatives and the smeared quadratic tensor. Indeed the
two-creation and two-annihilation kernels have a Schwartz factor at the
sum of the two positive shell momenta, times polynomially bounded smooth
factors. The total energy controls both momenta. The mixed kernel has
the Fourier test at the momentum difference. Rapid decrease in that
difference together with the Schwartz input gives rapid decrease of the
output, also after differentiation. This gives common-domain continuity
and temperedness. Normal ordering respects proper Poincaré covariance.
Locality follows by commuting the factors at spacelike separation, or
by point splitting within disjoint spacelike neighborhoods. The free
equation gives conservation. These are the standard free-field and
Wick constructions [5,6].

For clarity we check the precise Ward assumption, including external
stress insertions. With our Euclidean conventions,
$$
 T_{ab}={:}\partial_a\phi\,\partial_b\phi
  -\tfrac12\delta_{ab}\big((\nabla\phi)^2+M^2\phi^2\big){:}.
$$
In a Wick pairing attach the two legs of the insertion to external
points $z,w$. For distinct endpoints and before any external derivatives,
write $u(y)=G_M(y-z)$, $v(y)=G_M(y-w)$ with
$(-\Delta+M^2)G_M=\delta$. The two assignments give
$$
 P_{ab}=\partial_a u\,\partial_b v+\partial_b u\,\partial_a v
        -\delta_{ab}(\nabla u\cdot\nabla v+M^2uv).
$$
Its divergence in $a$ is
$-\delta_z\partial_b v-\delta_w\partial_b u$ by the Green equation.
Consequently
$$
 \int \partial_a\chi\,P_{ab}\,d^4y
   =\chi(z)\partial_{z_b}G_M(z-w)+\chi(w)\partial_{w_b}G_M(z-w).
$$
The first term uses the derivative of $v$ evaluated at $y=z$, and
the second uses the derivative of $u$ at $y=w$. External derivatives commute with the rule because the
cutoff is locally constant at each endpoint.

To see the counting, each contraction of the external product can be
cut at one edge and attached to the insertion in the two possible orders.
Summing the resulting identities differentiates every edge once.
The two legs can also end at the same quadratic Wick vertex. Split those
endpoints inside its constant neighborhood first. The sum of their
translations on the internal contraction is zero. The left-hand side
on the support of the cutoff gradient is smooth through their coincidence
limit, so this contribution is zero as well. The remaining contractions
use no internal edge of a Wick vertex. All these computations can be
smeared over the compact separated word supports. Centering is a linear
combination with constants invariant under translation of each whole word.

Only the translation of the positive group remains. By simultaneous
translation invariance its derivative equals $C_F'(s)$ when the two
groups are moved by opposite half-shifts. The flux is therefore $C_F'(s)$ and (1) holds with $\kappa=-1$.
For example at fixed momentum, the two differentiated time propagators on
opposite sides contribute $-E^2$, and the spatial and mass terms contribute
$-(|\mathbf p|^2+M^2)$. Multiplication by $(2E)^{-2}e^{-sE}$ gives
$-e^{-sE}/2=\partial_s(e^{-sE}/(2E))$.

**Spectral saturation.** The centered stress applied to the vacuum has
only two-particle support. Write the covariant on-shell momenta as
$k=(E_k,\mathbf k)$ and $l=(E_l,\mathbf l)$, with
$E_k=\sqrt{M^2+|\mathbf k|^2}$. The sign of the spatial labels here
corresponds to covariant components. We have $(k+l)^2\ge4M^2$ by
Cauchy–Schwarz on $(M,\mathbf k)$ and $(M,\mathbf l)$. Thus $D=2M$
is admissible and $m=D/2$. This proves sharpness.

One can also see the onset directly in the single component. Up to common
normalization the stress vertex and the signal with its phase removed are
$$
 \begin{aligned}
 V_{ab}&=g_{ab}(k\cdot l+M^2)-k_a l_b-l_a k_b,\\
 L&=(E_k+E_l)V_{12}-(k_1+l_1)V_{02}
   =(E_k l_1-E_l k_1)(l_2-k_2).
 \end{aligned}
$$
Here $k\cdot l$ denotes the Minkowski product, and $(k+l)^a V_{ab}=0$.
The damped probe has positive measure proportional to
$$
 e^{-2a(E_k+E_l)}|L|^2\frac{d^3\mathbf k\,d^3\mathbf l}{4 E_k E_l}.
$$
At $\mathbf k=(r,r,0)$, $\mathbf l=-\mathbf k$ the signal is
$4E_k r^2$. Given any $b>2M$, take $r>0$ so small that $2E_k<b$.
Continuity gives a nonempty open set of positive weight with energy and
invariant mass both below $b$. This avoids assigning spectral weight to
the lower-dimensional set of exactly back-to-back pairs. The exact edge
is $D_*=2M$.

**Sharpness of the resolution scale.** To see the difference between
the two window tests, add a linear improvement to the free stress,
$$
 T'_{ab}=T_{ab}+\alpha(\partial_a\partial_b-g_{ab}\Box)\phi,
                         \qquad 0\ne\alpha\in\mathbb R.
$$
This is a local symmetric conserved tensor on the same domain. In
Euclidean variables its extra term is
$\alpha\partial_c(\delta_{cb}\partial_a\phi-\delta_{ab}\partial_c\phi)$,
with the expression in parentheses antisymmetric in $c,a$. Its compact
flux is zero by integration by parts against the symmetric Hessian of
the cutoff. This applies off all external points. For external $T'$
insertions the preceding Wick proof applies termwise to the additional
derivatives of the linear field. Hence (1) still holds with $\kappa=-1$.

On the vacuum this improvement produces an orthogonal one-particle
contribution with tensor proportional to $p_a p_b-g_{ab}M^2$. It is
purely scalar and has shear amplitude proportional to $\alpha xy$.
Thus $m=M$, $D_*=2M$ and $\theta_0\{M\}>0$. At $D=2M$, (28) for the
uniform cube is equivalent to $\beta\ge D/8$. The signed measurement
(25) retains rate $2M$ for any $\alpha$. The unsmeared-in-space
point correlator of $T'_{12}$ has rate $M$, since $xy\ne0$ on open
sets arbitrarily close to zero momentum.

The same example clarifies the comparison with [3]. For $T'_{01}$
the extra amplitude is proportional to $\alpha p_0 p_1$ and is also
nonzero in open sets arbitrarily close to rest. Its reflected
point autocorrelation therefore has rate $M$. The one-particle
contribution cancels in (33) and the remaining rate is $2M$.
Thus a half-rate lower bound from this single mixed-index component
would give $M/2$, whereas Corollary 12 gives $M$, the exact gap.
This is a comparison of observables in the free theory. It makes
no assertion about which rates occur on a Wilson family.


**Analytic saturation.** The separate extremal example
$J_s(q)=\exp[-s\sqrt{D^2/4+q^2/4}]$ meets the analytic input of
Section 8 at $m=D/2$. On $\mathcal D_D$ the radicand avoids the closed
negative real axis. Its principal square root has positive real part,
so $|J_s|\le1$ for $s\ge0$. On the real axis it achieves the exact
exponential rate $g(q)$, including at the origin.

## 11. The Lean formalization and its scope

**What has been proved in Lean.** The formal result is the implication
from specified spectral, Euclidean and Ward data to the gap of the
self-adjoint Hamiltonian. The theory data do not depend on the proposed
threshold $D$. The only gap input to Theorem 1 is the spin-two measure
condition. Lean derives the analytic estimates of Sections 6–8. **Formalization from the Wightman
axioms is incomplete.** Sections 2, 3 and 5 and the construction below
explain in ordinary mathematics how a field theory supplies the inputs.
The written theorem takes the translation Ward identity, or its
weakened form (1a), as an additional physical hypothesis.

### 11.1. Construction of the proof

The full archive contains the public statements in `Theorem1.lean`
under `SpinGap.Theory` and a dictionary of assumptions in `THEOREM.md`.
The following steps indicate where a reader can check the main argument.

1. **Spectral and local data.** `Diagonal.lean` describes a multiplication
   representation of translations and stress amplitudes. `SpinMeasure.lean`
   constructs a finite representative of the timelike spin-two measure.
   `Universal.lean` assembles the vacuum, boost covariance and a total
   family of words. The local entry point `momentum_gap` derives totality
   using cone support, cyclicity and Fourier inversion at fixed damping.
2. **From a compact flux to the real axis.** The Ward and support
   arguments eliminate scalar and null contributions, subtract the vacuum
   on both sides of the insertion and control the first moment. A packet
   estimate in momentum space and Taylor extrapolation yield the sharp
   real-axis rate. The proof allows the word-dependent times in (1a).
3. **The complex argument.** `Operator.lean` constructs the resolvent
   representation. `Continuation.lean` proves the transverse truncation
   error, holomorphy and compact growth estimates. `SpinGap.lean` proves
   the two comparisons and the sharp analytic inequality. The continuation
   and the coefficient $1/2$ are conclusions of this part of the proof.
4. **Operator spectrum and observables.** `mass_gap` gives the projection
   cut and heat estimate, `operator_gap` the generator and resolvent bound,
   and `kl_gap` the result for the usual timelike coefficient. `two_sided`
   gives (2). `one_point` and `point_gap` cover the two-component test
   and its one-sided error bound subject to the shell data below.

**Verification.** Lean 4.12.0 with Mathlib v4.12.0 checked 76 project
modules. The checker `verification/Replay.lean` replayed 4,094
declarations, including generated auxiliaries, in a fresh environment
initialized with upstream imports. The only axioms reached were
`propext`, `Classical.choice` and `Quot.sound`. No excluded unsafe or
partial project declaration occurred in that dependency closure. The
audit matched 568 axiom reports and checked 20 external applications
in `verification/Contract.lean`. These checks use the same Lean kernel.
The report and reproduction commands are in `LEAN.md`. Independent
algebra checks in `checks.py` complement the formal proof.

### 11.2. Realizing the spectral data

The following construction identifies the operators and measures in
the formal statements with the physical quantities. Theorems
`transfer_gap`, `full_spectra` and `contraction_iff` cover the
transfer operator and (19a), using Mathlib's complex spectrum.
The sufficient single-component test is `direct_probe`. With boost
covariance of the spin support, `one_component` gives the equivalences
at positive thresholds and the limit (20).

**The Hamiltonian.** To make the meaning of the spectral claim precise,
the formalization uses a closed, densely defined linear operator. In a
multiplication representation write $\psi_u$ for the amplitude of $u$
and $E=p^0$. Let $B$ multiply by $(1+E)^{-1}$. Its kernel is zero.
Define the graph by $(u,v)\in\operatorname{graph}H$ if $B(u+v)=u$,
equivalently $\psi_v=E\psi_u$ almost everywhere. Its domain is the dense
range of $B$. Symmetry follows from $B=B^*$ and testing the adjoint
against the graph pairs $(Bw,w-Bw)$ gives the reverse inclusion of
graphs, hence self-adjointness. For a graph pair, dominated convergence
in the squared norm gives the right derivative $-v$ of the heat orbit
at zero, since $|1-e^{-tE}|\le tE$. Conversely, if that derivative is
$-v$, applying $B$ and using its commutation with heat gives
$Bv=u-Bu$. This identifies the domains as well as the actions.

On $\Omega^\perp$ the reduced spectrum is defined by failure of a bounded
two-sided inverse. If $E\ge\delta$ on this subspace, multiplication by
$(\max(\delta,E)-z)^{-1}$ supplies an inverse for $H-z$ off
$[\delta,\infty)$, with the indicated bound for $\operatorname{Re}z<\delta$.
For every $\epsilon>0$ in the nontrivial case, a nonzero vector $u$ in
the open window $(0,m+\epsilon)$ belongs to the domain and satisfies
$\|(H-m)u\|\le\epsilon\|u\|$. A bounded inverse at $m$ is impossible.
These checks identify the infimum of the joint energies with the
operator edge even when $m=0$.

For (19a) Lean uses the same argument on thin bands $[a,b)$ with
$m\le a<b$. The difference of the two open cuts is nonzero by the boost
argument. A unit vector $u$ there would satisfy $u=g(H)Ru$ for a bounded
right inverse $R$, where $g(E)=E-a$ or $g(E)=e^{-ta}-e^{-tE}$. Restricting
to the band gives $1\le \sup_{[a,b)}|g|\,\|R\|$, impossible as $b\downarrow a$.
Positivity follows by squaring the self-adjoint centered operator at
half the time. For $z\ne0,1$ use
$zI-U_t=(zI-(U_t-P))(I-P/z)$ with invertible last factor.

**The mass measure.** We explain the link to the multiplication
representation in the code. Use the shell base times the shell measure
from Section 2, together with the atom at the origin if necessary.
Take a measurable square root $B$ of the positive matrix density $N$,
so $N=BB^*$. With $A$ a tensor-component label, assign to a smeared
stress vector the amplitudes $\widehat f(p)\overline{B_{Aj}(p)}$, where
$j$ labels copies of the scalar measure and the Fourier convention uses
the phase of $U$. The two-point formula makes this an isometry on
the span, intertwining translations. It extends to its closure, a
reducing subspace. The conjugation is due to right linearity. The
orthogonal complement admits a scalar spectral realization as well,
with the stress amplitudes extended by zero. Countably many copies
suffice by separability, which follows from cyclicity and the separable
test spaces. Thus no finite multiplicity assumption on the translation
representation is required. Damped point vectors are limits in this
representation by temperedness. A low timelike fiber carries only the
scalar channel precisely when every column is scalar.

For clarity, a concrete representative $\widehat\sigma_2$ of the mass
measure class is as follows. Let $x$ include the multiplicity label,
let $\mu$ be the scalar measure of the resolution, write $p=p(x)$,
$t=t(x)$, $u=p^2$ and set
$$
 P_{ab}(p,t)=3u\,t_{ab}+(p_ap_b-u g_{ab})g^{cd}t_{cd}.
$$
Push the following measure forward by $x\mapsto\sqrt u$ on $u>0$,
$$
 \mathbf 1_{\{u>0\}} e^{-4p^0}\sum_{a,b}|P_{ab}(p,t)|^2\,d\mu(x).
$$
At rest the spatial part of $P$ is exactly $3u$ times the traceless
spatial part of $t$. This statement and covariance show that the sum of
squares over all columns is zero on a timelike shell precisely when its
spin-two coefficient vanishes. The remaining factors are strictly positive
there. The two measures thus have the same Borel null sets, also for
singular mass spectra. Finiteness of this representative follows from the
damped stress vectors since each multiplier $e^{-p^0}p_ap_b$ is bounded on
the future cone. The normalization of the measure does not enter the bound.

There is a second formal entry point, `kl_gap`. Its input is $\Sigma_2$
in four-momentum and the diagonal Källén–Lehmann formula of Section 9,
for every continuous first leg and constant second leg. Lean derives
(21), proves equality of null mass sets with $\widehat\sigma_2$, and
transfers the bound. The direct test `kl_direct` needs just this law and
one damped vector. For the exact rate `kl_exact` uses invariance of
$\Sigma_2$ under boosts on open sets.

For the shear test, `shear_point` gives the pointwise implication.
The versions through Corollary 10 use the shell disintegration of the spin-two measure.
Starting with (24), Lean checks the numerator identities, uniform bound,
continuity even at zero mass, the normalized limit, and the exact rate
in `shear_rest`. The conclusion for a measured limit is `shear_gap`.
For (25) it proves the coordinate change, (26), strict positivity and
the logarithmic rate in `fixed_shear`. Theorems `packet_gap` and
`packet_exact` treat general shrinking windows. In the physical
version the auxiliary shear marginal at separation $1/2$ is given as
part of the spectral data. Lean proves the patch bound, finiteness
of both reweighted measures and the scalar lower bound from the
Hamiltonian gap. It then proves (27), (28) and sharpness in the presence
of a scalar atom at $D/2$ in `sharp_window`, `window_criterion` and
`uniform_scale_iff`. The identification of (24) and the auxiliary
marginal with the physical shear law is proved in the paper.
For (29) the proofs include the fourth moment, Fourier multipliers,
Fubini steps, spatial support and error bound in `compact_shear`
and `approximate_shear`.

There is a separate proof for the two positions. The formal inputs
are smooth axial functions with their derivatives, the rotation law
in one plane, and the equality of the reflected double curl with a
Hilbert space reading. Starting there Lean derives the radial formula,
both curl differentiations, (32), stability and the sharp exponential
bounds. The direct implications `positions_gap` and
`approximate_positions` need the finite rotations of the curl vectors.
They use neither a shell density nor invariance of the spin support.
The exact rate in `two_positions` also uses the latter invariance.

For Corollary 12 the inputs include (24) and the corresponding connected
energy-density formula, together with the same shell and auxiliary
marginal data as in the fixed-cube test. Lean proves the 00 projector
and the fourth angular moment by a measure-preserving coordinate
change. It derives the positive integral for (33) with the numerator
$15[M^4+M^2(k_1^2+k_2^2)]/2$, before the last radial simplification
in (34). It proves the rate and sparse equivalence in `one_point`
and the one-sided observation criterion in `point_gap`.
The finite-time refinement (35) is a written argument.

### 11.3. Remaining steps from the field axioms

**Field realization.** A formal deduction from Section 1 must still
construct the joint spectral representation of translations and the
disintegration of the stress measure in Section 2. It must also
continue the Wightman distributions to separated Euclidean configurations
and identify the resulting objects in the same Hilbert space.
The present formal inputs include a multiplication representation,
the null-frame Gram identity, identities on dense sets of product
tests, ordered Fourier–Laplace readings, reflected configurations
and the local stress insertion with its compact Ward flux.

**What is derived from these inputs.** The basic version uses totality,
the vacuum projection and support covariance directly. The theorem
`local_gap` derives them using real-time cyclicity, continuation on
complex lines, the weak boundary limit, real analyticity on the
ordered section, vacuum uniqueness and covariance of vector laws.
It constructs countable samples in each open patch. In `momentum_gap`
the data for totality are cyclic Hilbert-valued momentum distributions
supported in coordinate cones. Lean then constructs ordered vectors
and proves the required holomorphy and uniqueness by Fourier inversion
at fixed damping. One-gap matrix elements on dense sets also suffice
for the support condition.

Both local versions construct the vectors of Section 5.1 from limits
of scalar readings of ordered approximants. Symmetry of the four-block
reading, commutation of perpendicular reflections and commutation of
spatial reflection with the time shift yield the regrouping identity.
Lean derives the weak Ward identities on tests vanishing near the
insertions, proves independence of the cutoff and reduces (1) or
the fixed-fraction sequence hypothesis to (1a). In the Taylor step
it combines dyadic scales by extrapolation. In Section 7 the bounded
reciprocal of $\max(D,H)$ on the full space gives the same resolvent
on the right vectors of (10) as restriction to energies at least $D$.

**Charge and free field.** For Proposition 1b the theorem
`Charge.Slice.identity` takes the holomorphic half-strips,
continuity of the lateral derivative at zero, the weak jump (5b)
and the separated time integrand. It proves the horizontal estimate,
vertical integration and agreement of the limits. Obtaining these
inputs from (5a) by continuation and conservation remains a written
step. In Section 10 the Fock construction and its Ward identity are
also written arguments. Lean checks the free two-particle vertex,
the two thresholds of its measure and the analytic saturation example.

## References

1. J. Hollenbeck, [A spin-two edge in the stress tensor forces a mass gap](https://github.com/JHollenb/physics-commons-results/blob/1ea97df7f0575841cb8b8a5344927349856627cc/PC-141/continuum-criterion.md),
   Conjecture 3, [Physics Commons 693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693).
2. X. Zhang and Z. Cui, [review of the conditional criterion](https://github.com/OpenRSI-Foundation/physics-commons/issues/2714),
   Physics Commons 2714.
3. G. I. Rubtsov, [Physics Commons 5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096),
   [Spectral support from mixed Wilson correlations](https://github.com/rgbeast/ym-e10/blob/ec5668bc8151bb25fd819328c6562914b4fa2aa6/phase.pdf), Sections 1 and 10–11.
4. K. Osterwalder and R. Schrader, [Axioms for Euclidean Green's functions](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-31/issue-2/Axioms-for-Euclidean-Greens-functions/cmp/1103858969.pdf),
   *Communications in Mathematical Physics* **31** (1973), 83–112, [DOI](https://doi.org/10.1007/BF01645738). We use the direction from relativistic to Euclidean functions.
5. R. F. Streater and A. S. Wightman, [PCT, Spin and Statistics, and All That](https://press.princeton.edu/books/paperback/9780691070629/pct-spin-and-statistics-and-all-that),
   Princeton University Press, [digital edition](https://doi.org/10.1515/9781400884230), especially the Wightman framework and tube analyticity.
6. K. Sanders, [Essential self-adjointness of Wick squares in quasi-free Hadamard representations on curved spacetimes](https://arxiv.org/abs/1010.3978),
   for background on differentiated Wick squares.
7. A. Ragin, [The sharp spin-two threshold criterion](https://github.com/antonragin-icl/pc141-spin-two/blob/1d1285dbe30526b6bee93f6912ed563a596f30e1/PC141_Spin_Two_v2.tex),
   [Physics Commons 4925](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925), Sections 1–3.
8. [Translation implementation in the November field data](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L50-L87),
   `ContinuedStress.implements`, specialized to pure time translations.
9. D. Karateev, [Two-point Functions and Bootstrap Applications in Quantum Field Theories](https://arxiv.org/abs/2012.08538), [equations (3.49)–(3.51)](https://arxiv.org/pdf/2012.08538#page=21) on the timelike stress decomposition.
10. OpenRSI Foundation, [Physics Commons PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141), [Yang–Mills roadmap](https://openrsi.foundation/openrsi-physics/yang-mills/) and [block descriptions and community assignments](https://openrsi.foundation/openrsi-physics/data/yangmills.json). Map dated 19 December 2026, consulted 22 December 2026.
11. A. Jaffe and E. Witten, [Quantum Yang–Mills Theory](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf), Section 4, Clay Mathematics Institute.
12. H.-M. Yu, [Physics Commons #4794](https://github.com/OpenRSI-Foundation/physics-commons/issues/4794), Theorem 4 on the three-dimensional spin-two test.
13. B. Chen, [Physics Commons #1760](https://github.com/OpenRSI-Foundation/physics-commons/issues/1760), strong-coupling estimates at fixed lattice spacing.

**Acknowledgment.** OpenAI Codex assisted with the research, manuscript,
checks and Lean formalization. The argument awaits mathematical review.
No official verification of PC-141 is claimed.
