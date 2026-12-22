# From a spin-two threshold to a mass gap

**Grigory I. Rubtsov**  
Institute for Nuclear Research of the Russian Academy of Sciences  
[ORCID 0000-0002-6106-2673](https://orcid.org/0000-0002-6106-2673)

A reader’s guide to *A sharp mass bound from the spin-two spectrum of the
stress tensor*. Stage I of our work on [PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141), 22 December 2026.

## 1. What one spectral channel tells us

A light state can be invisible in the two-point function of a given field.
Its matrix element with that field may vanish. The stress tensor $T$ has
one extra property. Through a translation Ward identity it measures the
energy of **any locally prepared state**. This lets us use one part of
the stress spectrum to bound the energy of every excitation.

**Assumptions.** Consider a four-dimensional Wightman theory of finitely
many Hermitian bosonic tensor fields. Assume locality, Poincaré covariance,
temperedness, the spectrum condition, a common invariant field domain and
a cyclic vacuum $\Omega$. The translation-invariant vectors form
$\mathbb C\Omega$. The fields include a symmetric conserved stress tensor
obeying the integrated Euclidean Ward identity in Section 2 of this guide.

On a timelike mass shell, go to the rest frame. Conservation leaves a
symmetric spatial matrix. Its traceless part carries spin two. Write
$\sigma_2$ for its measure in the mass variable $\sqrt{p^2}$ and $H$
for the Hamiltonian. The measure can be continuous right down to its
threshold, with no particle at the threshold itself.

**Theorem.** For every $D>0$,
$$
 \boxed{\quad \sigma_2((0,D))=0
 \quad\Longrightarrow\quad
 \operatorname{spec}(H|_{\Omega^\perp})\subset[D/2,\infty).\quad}
$$
Thus $\|e^{-tH}v\|\le e^{-tD/2}\|v\|$ for $v\perp\Omega$ and $t\ge0$.
We assume no lower mass bound in the scalar stress channel.

**How to use the bound.** If there are excitations, set
$m=\inf\operatorname{spec}(H|_{\Omega^\perp})$. Then $\sigma_2\ne0$.
Its exact lower edge $\Delta_2=\inf\operatorname{supp}\sigma_2$ (written
$D_*$ in the paper) satisfies
$$
 m\le\Delta_2\le 2m,\qquad\text{or equivalently}\qquad
 \Delta_2/2\le m\le\Delta_2 .
$$
Knowing only that $(0,D)$ carries no spin-two weight gives the lower bound
$m\ge D/2$. Knowing the exact edge gives both bounds, even if $m=0$.
A massive free scalar attains $m=\Delta_2/2$.

**Where to start.** Sections 2–4 explain the proof of Theorem 1.
Sections 7–8 discuss weaker flux data and a real-time alternative.

| Available data | Guide | Full paper |
| :--- | :--- | :--- |
| Reflected curl or momentum data | 5–6 | Corollaries 6–9 |
| Shear inside a fixed cube | 9 | Corollary 10 |
| Shear at two spatial positions | 10 | Corollary 11 |
| Shear and energy density at one point | 11 | Corollary 12 |

Section 12 shows why the constant is sharp. Sections 13–14 explain
the conditional applications to [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/) and [YM-E11](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E11/) and the scope of the Lean proof.

## 2. Connecting energy to the spin-two channel

*Full paper, Sections 1, 2 and 4, especially Lemmas 2 and 3.*

Let $F$ be a product of fields smeared with a real smooth test of compact
support in $0<t_1<\cdots<t_n$. Subtract the vacuum projection from the
associated vector to obtain $u_F$. Shift the configuration forward by
$s/2$ in Euclidean time and reflect it about zero. Reflection takes the
adjoint, reverses the order and gives a minus sign for every index normal
to the reflecting plane. Write $[B]_s(y)$ for an insertion of $B(y)$
between the two separately centered configurations.

Choose a smooth compactly supported $\chi$ equal to one near the positive
configuration and zero near its mirror. The **Ward identity** reads
$$
 Q_F(s)=-\frac{d}{ds}\langle u_F,e^{-sH}u_F\rangle
       =\kappa\int \partial_c\chi(y)[T_{0c}]_s(y)\,d^4y,\qquad\kappa\ne0 .
$$
A total family of words, all sufficiently large $s$ for each word and one
such cutoff per $s$ suffice. Conservation away from the insertions makes
the flux independent of the cutoff.

**Removing scalar weight.** Use the trace-adjusted curl
$$
 K_{abc}=\partial_aT_{bc}-\partial_bT_{ac}
          -\tfrac13(\delta_{bc}\partial_a-\delta_{ac}\partial_b)
          \operatorname{tr}T .
$$
In Minkowski coordinates replace $\delta$ by the metric $g$ of signature
$(+,-,-,-)$. The scalar amplitude is proportional to $p_ap_b-g_{ab}p^2$.
For a nonzero null momentum, positivity and little-group invariance leave
only $p_ap_b$. The symbol of $K$ kills both forms. At zero momentum the
derivative suffices. Every heat-damped vector $K_{abc}(0)\Omega$ thus
has energy support in $[D,\infty)$.

**Why the order matters.** Keep $\chi$ compact. The tensor
$$
 \begin{aligned}
 B_{acb}={}&y_aT_{bc}-y_cT_{ba}+\delta_{bc}y_dT_{da}-\delta_{ba}y_dT_{dc}\\
 &-\tfrac13(y_a\delta_{bc}-y_c\delta_{ba})\operatorname{tr}T
 \end{aligned}
$$
is antisymmetric in $a,c$ and satisfies $\partial_a B_{acb}=2T_{bc}+y_a K_{abc}$.
Integration by parts against $\partial_c\chi$ cancels the Hessian term.
With $b=0$ this gives
$$
 \int y_a\partial_c\chi\,[K_{a0c}]_s\,d^4y=-2Q_F(s)/\kappa .
$$
We can now remove the outer boundary. At fixed $s$, choose a coordinate
of maximal modulus as Euclidean time and separate the insertion from the
two words by a plane. One unit of heat damping regularizes the insertion.
The remaining distance gives $e^{-D(R-L_s)}$ at radius $R$, with $L_s$
fixed. The boundary error is $O_s(R^4e^{-DR})$, regardless of the
low-mass scalar spectrum. We next need a bound uniform in $s$.

## 3. Two estimates for the same function

*Full paper, Sections 4–7, equations (9), (14) and (17)–(18).*

Choose a smooth time step rising from zero to one inside $(-1,1)$ and
denote its derivative by $\eta$. Removing the outer boundary leaves a
spatial moment and its Fourier transform,
$$
 \begin{aligned}
 a_s(x)&=-i\sum_{j=1}^3x_j\int\eta(t)[K_{j00}]_s(t,x)\,dt,\\
 G_s(q)&=\int_{\mathbb R^3}e^{-iqx_1}a_s(x)\,d^3x .
 \end{aligned}
$$
The Ward identity fixes $G_s(0)=2iQ_F(s)/\kappa$. For any $b>m$ there
is a word with spectral weight in $(0,b)$. The corresponding projection
is nonzero and the word vectors are total. If $\mu_F$ is the energy
measure of this vector, then
$$
 Q_F(s)\ge e^{-sb}\int_{(0,b)} E\,d\mu_F(E)>0 .
$$
This supplies a lower bound at zero momentum even when $m=0$.

**Use the original time direction.** Centering removes the vacuum in
both intervals adjacent to the insertion. Write $E_L,E_R$ and
$\mathbf p_L,\mathbf p_R$ for their energies and momenta. Covariance of
the spectrum and the triangle inequality give, for $q=p_{R,1}-p_{L,1}$,
$$
 \frac{E_L+E_R}{2}\ge
 \sqrt{m^2+|\mathbf p_R-\mathbf p_L|^2/4}
 \ge g(q)=\sqrt{m^2+q^2/4}.
$$
On every fixed real segment, for each $\epsilon>0$ and all large $s$,
$$
 |G_s(q)|\le e^{s(\epsilon-g(q))}.
$$
The Fourier transform of the multipoint function may be a distribution.
First average over a ball of momentum radius $r$. Finite distributional
order costs a power of $r^{-1}$. A combination of several scales cancels
as many Taylor terms as needed. Set $r=e^{-\alpha s}$, choosing $\alpha$
small first and then the order of cancellation large.

**Use a spatial axis as time.** Place a plane beyond both sets of external
points. Double reflection gives the squared norm of the vector on one
side. Regrouping in the original time direction makes this
$\|A_s\|^2=\langle W,e^{-sH}W\rangle\le\|W\|^2$ for a fixed $W$.
The insertion on the other side has threshold $D$. Uniformly in $s$,
$$
 |a_s(x)|\le C|x|_\infty e^{-D|x|_\infty},\qquad |x|_\infty\ge L.
$$

**Truncate the two transverse directions** to $|x_2|,|x_3|\le s^2$ and
call the resulting transform $J_s$. For real $q$ the error is at most
$C'\int_{s^2}^\infty r^3e^{-Dr}\,dr$. It decays faster than every
exponential in $s$, preserving both the upper bound and the lower bound
at zero up to arbitrarily small losses.

**Why go into the complex plane?** At $q=0$ the upper estimate sees
$g(0)=m$. This is compatible with every lower bound above, since $b>m$.
At nonzero $q$ the decay is faster. Section 4 uses holomorphy to show
that, if $m<D/2$, the faster decay away from zero would force a strictly
better exponent even at zero. That is where the contradiction occurs.

## 4. Where the factor of one half comes from

*Full paper, Lemma 5 and Section 8. The two comparisons are in `SpinGap.lean`.*

On each tail $x_1=\pm(L+r)$ the longitudinal integral involves
$e^{-rH_D}$ and its first moment in $r$, where $H_D$ is the restriction
to energies at least $D$. Fourier transformation gives $(H_D\pm iq)^{-1}$
and its square. Thus $J_s$ is holomorphic on the twice-cut plane
$$
 \mathcal D_D=\mathbb C\setminus\{iy:|y|\ge D\}.
$$
A uniform resolvent bound on a compact subset of this plane cannot be
integrated over an infinite transverse plane. Our square has area of
order $s^4$ and the linear moment costs at most another $s^2$.
Including the central region gives polynomial growth in $s$ on compacts.

Suppose $m<A=D/2$. Set $h=\pi/2$, $d=A-m$, $c=d/(2h)$ and
$\epsilon=c/8$. Choose $m<b<m+c/2$ and the word of Section 3.
The substitution $q=D\sinh z$ maps $|\operatorname{Im}z|<h$ into
$\mathcal D_D$. For $F_s(z)=J_s(D\sinh z)$ on fixed compact rectangles
we have $|F_s|\le e^{s\epsilon}$ for large $s$. On the real axis,
$$
 |F_s(x)|\le e^{s(\epsilon-A\cosh x+d)}
$$
because $m^2+A^2\sinh^2x-(A\cosh x-d)^2=2Ad(\cosh x-1)\ge0$.

![The upper rectangle, its reflection and the inner square map into the cut plane.](strip.png)

**First comparison.** In the upper half-strip take
$$
 V(z)=A\cosh z-d-i(d/h)z-\gamma(z-ih)\sinh z .
$$
For $0\le y\le h$, the real part of $(z-ih)\sinh z$ is nonnegative.
Choose $\gamma>0$ so the last term changes the real part by at most $c/4$
on the upper half of the unit square. Next choose $X\ge1$ with
$\gamma X\ge2A$, then $1<u<h$ with $A\cosh X\cos u<\epsilon$.
On $|x|\le X$, $0\le y\le u$, we have $\operatorname{Re}V\le0$ on
the sides and $\operatorname{Re}V\le\epsilon$ on top. The real-axis
bound controls the base. Maximum modulus gives $|F_s e^{sV}|\le e^{2s\epsilon}$.

**Second comparison.** Put $W(z)=A\cosh z-d-cz^2$. On the upper half
of the boundary of $|x|,|y|\le1$, $\operatorname{Re}(V-W)\ge3c/4$.
Apply the first comparison to $F_s(-z)$ for the lower half. Maximum
modulus for $F_s e^{sW}$ and $W(0)=m$ now give
$$
 |J_s(0)|\le e^{-s(m+c/2)} .
$$
This contradicts $|J_s(0)|\ge c_F e^{-sb}$ with $c_F>0$ and
$b<m+c/2$. Hence $m\ge D/2$.

## 5. Measuring the threshold with one component

*Full paper, Section 9 and Section 9.1, Corollaries 6 and 7.*

Let $\Phi_a=e^{-aH}K_{012}(0)\Omega$ for $a>0$, using Minkowski
components. The curl $K_{012}=\partial_0 T_{12}-\partial_1 T_{02}$
has no trace term. Write $\Sigma_2$ for the spin-two measure on
four-momenta, normalized by the orthogonal projector onto traceless
symmetric spatial matrices in the rest frame. On the timelike spectrum,
$$
 dM_{K_{012}}(p)=
 \tfrac12(p_0^2-p_1^2)\left(1+\frac{p_2^2}{p^2}\right)d\Sigma_2(p).
$$
The multiplier is strictly positive for $p^2>0$. Contract the spin-two
projector with $p_0e_1-p_1e_0$ and $e_2$. The first vector is orthogonal
to both $p$ and the second vector, so the scalar contribution vanishes.
The curl also kills any null contribution.

Lorentz invariance of the support lets us pass from the lowest energy
to the lowest mass. If there are excitations, then
$$
 \boxed{\quad \Delta_2=-\lim_{t\to\infty}
 \frac{1}{t}\log\langle\Phi_a,e^{-tH}\Phi_a\rangle .\quad}
$$
The Euclidean separation is $t+2a$. Reflection contributes the sign of
the normal index. An upper bound $C e^{-Dt}$ for all sufficiently large
$t$ gives $m\ge D/2$. The opposite bound $m\le\Delta_2$ holds because
the spin-two support lies in the excitation spectrum.

**Why the logarithm finds the edge.** Write $L(t)=\int e^{-tE}\,d\nu(E)$
for a nonzero finite positive measure with lower edge $\lambda\ge0$.
For every $b>\lambda$ the interval $[\lambda,b)$ has positive weight, so
$\nu([\lambda,b))e^{-tb}\le L(t)\le L(0)e^{-t\lambda}$.
Taking logarithms, letting $t\to\infty$ and then $b\downarrow\lambda$
gives $-\log L(t)/t\to\lambda$. The argument needs no atom at the edge.
It also explains why an exponential upper bound along one unbounded
sequence is enough to exclude weight below the proposed rate.

**If derivatives are unavailable.** Take $v=e^{-H}T_{12}(0)\Omega$.
A bound $\langle v,e^{-tH}v\rangle\le C e^{-Dt}$ for all large $t$
also gives $m\ge D/2$. On every timelike shell the spin-two weight
of the spatial shear $T_{12}$ is
$$
 \frac12+\frac{k_1^2+k_2^2}{2M^2}+
             \frac{2k_1^2 k_2^2}{3M^4},\qquad M=\sqrt{p^2},\quad k=\mathbf p .
$$
It is at least $1/2$. The scalar weight $k_1^2k_2^2/M^4$ can lower
the observed decay rate at one spatial point.

**Recovering the exact edge.** Let $\mathsf E_{\mathbf P}$ be the
spectral measure of spatial momentum and $B_\epsilon=[-\epsilon,\epsilon]^3$.
At fixed $t\ge0$,
$$
 R(t)=\lim_{\epsilon\downarrow0}
 \frac{\langle v,e^{-tH}\mathsf E_{\mathbf P}(B_\epsilon)v\rangle}{(2\epsilon)^3}
 =\frac14\int_{(0,\infty)}e^{-(t+2)M}\,\frac{d\sigma_2(M)}{M}.
$$
The scalar contribution, including any massless part, disappears.
Any normalized window density works. Now
$\Delta_2=-\lim_{t\to\infty}t^{-1}\log R(t)$. The order of the limits
matters. Shrink the window at fixed time first. At finite width a light
scalar contribution can change the answer.

## 6. What finite momentum resolution costs

*Full paper, Sections 9.2–9.3, Corollaries 8 and 9.*

Let $C_t(k)$ be the density of
$\langle v,e^{-tH}\mathsf E_{\mathbf P}(d^3k)v\rangle$ with respect to
$d^3k$. It is continuous, including at zero. Work in fixed momentum
units and put $Q=(-1,1)^3$, $k=(x,y,z)$, $k'=(z,y,x)$. Let
$d\omega=d^3k/8$ on $Q$.

**One fixed signed weight.** In a theory with excitations the quantity
$$
 B(t)=2\int_Q z^2(z^2-x^2)C_t(k)\,d\omega(k)
$$
is positive for all $t\ge0$ and
$$
 \boxed{\qquad \Delta_2=-\lim_{t\to\infty}t^{-1}\log B(t).\qquad}
$$
There is no need to improve the resolution as time increases.

To see why, exchange $k$ and $k'$ in half of the integral. The result
is the average of $(z^2-x^2)[z^2 C_t(k)-x^2 C_t(k')]$. The energies
$E=\sqrt{M^2+|k|^2}$ agree. The scalar contribution cancels identically,
even at $M=0$. Inserting the weights of Section 5 leaves the integrand
$$
 \int_{(0,\infty)}e^{-(t+2)E}
 \frac{(z^2-x^2)^2}{4E}\left(1+\frac{y^2}{M^2}\right)d\sigma_2(M).
$$
It is positive wherever $z^2\ne x^2$. Such momenta occupy positive
volume in every neighborhood of zero. Thus for each $b>\Delta_2$ there
is a $c_b>0$ with $c_b e^{-tb}\le B(t)\le B(0)e^{-t\Delta_2}$.
Subtraction can amplify relative errors in approximate data.

**Positive averages.** Put $A_r(t)=\int_Q C_t(r(t)k)\,d\omega(k)$.
For every positive $r(t)\to0$, the bound $A_r(t)=O(e^{-Dt})$ implies
$m\ge D/2$. The reverse direction from a spin-two threshold has a sharp
resolution requirement. If $r(t)=e^{-\beta t}$ and $\beta\ge D/8$, then
$$
 A_r(t)=O(e^{-Dt})\quad\Longleftrightarrow\quad
        \sigma_2((0,D))=0 .
$$
Indeed, a spin-two threshold $D$ implies $M\ge D/2$ in the scalar
channel by the main theorem. The factor $r^4 x^2 y^2$ adds $4\beta$
to the decay exponent. The sum $D/2+4\beta$ reaches $D$ at $\beta=D/8$.

**Sharpness.** Improve the stress tensor of a free scalar of mass $M$
by adding $\alpha(\partial_a\partial_b-g_{ab}\Box)\phi$, $\alpha\ne0$.
This preserves the Ward identity and creates a scalar one-particle
contribution at $M$. For $D=2M$ and $0<\beta<D/8$ this contribution to
the uniform average decays more slowly than $e^{-Dt}$, although the
spin-two edge remains $D$.

## 7. How much of the Ward identity is needed?

*Full paper, Theorem 1a, Sections 3 and 8.1. Lean entries include
`local_gap` and `momentum_gap`.*

**A local version.** Keep the assumptions of Section 1 except for the
exact flux equality. Write $\Phi_F(s)$ for the right side of the Ward
identity in Section 2. For each ordered list of field components choose
any nonempty open patch of strictly ordered configurations. Take a
countable family of nonnegative smooth tests of integral one with compact
support in the patch. Every nonempty open subset must contain the entire
support of at least one test. One bump per element of a countable base
suffices.

For every resulting word $F$ and every $\epsilon>0$, it suffices that
at arbitrarily large $s$,
$$
 |\Phi_F(s)|\ge e^{-\epsilon s}Q_F(s).
$$
For example, a bound $|\Phi_F(s_n)|\ge c_F Q_F(s_n)$ with any $c_F>0$
along any sequence $s_n\to\infty$ works. The times may depend on the word.

**Why these words are total.** A vector orthogonal to all the tests is
orthogonal to the point configurations throughout the chosen patch.
Shrink the supports and use norm continuity. Real analyticity extends
the zero matrix element throughout the convex domain of positive time
gaps.

Fix arbitrary real time differences $t_j$ and spatial differences.
Substitute $\delta-zt_j$ for the Euclidean gaps, with $\delta>0$.
The holomorphic function of $z$ vanishes on a real interval around
zero. The convex domain given by $(\operatorname{Re}z)t_j<\delta$
for all $j$ contains $i$. There the Minkowski times are $t_j+i\delta$.
Taking weak boundary values as $\delta\downarrow0$ and using vacuum
cyclicity proves totality.

Alternatively, work directly with momentum distributions. At fixed
$\delta>0$, continuation along two complex lines gives zero for every
Fourier mode damped by $e^{-\delta\sum_j p_j^0}$. On compactly supported
tests one can undo the damping. Fourier inversion and density of these
tests give zero for the original distribution.

**Why sparse times suffice.** Choose $m<b'<b$ and use Section 3 at $b'$
with $\epsilon=b-b'$. Now $G_s(0)=2i\Phi_F(s)/\kappa$. The truncation
error is superexponentially small, so $|J_s(0)|\ge c_F' e^{-sb}$ for
some $c_F'>0$ at arbitrarily large $s$. The upper bound in Section 4
holds at every sufficiently large $s$. Choosing $b<m+c/2$ still gives
a contradiction.

**Operator consequence.** If there are excitations, boosts and closure
of the spectrum give all energies from $m$ to infinity. For $t>0$ and
$P=|\Omega\rangle\langle\Omega|$,
$$
 \operatorname{spec}(e^{-tH})=\{1\}\cup[0,e^{-tm}],\qquad
 \|e^{-tH}-P\|=e^{-tm}.
$$
Thus $\Delta_2>0$ precisely when $\|e^{-tH}-P\|<1$ for some $t>0$.

## 8. From a real-time charge to Euclidean flux

*Full paper, Proposition 1b, equations (5a)–(5b). The implication runs
from the local charge to the integrated Ward identity.*

The local implementation of translations used in [#5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096)
can serve as a starting assumption here. For a smeared field component
$B(f)$, set
$$
 H_{\alpha,b}=\int \alpha(h)b(\mathbf y)T^{\rm M}_{00}(h,\mathbf y)
                 \,dh\,d^3\mathbf y,\qquad \int\alpha(h)\,dh=1 .
$$
Assume on the common field domain that
$$
 i[H_{\alpha,b},B(f)]=B(-\partial_0 f).
$$
All three tests are smooth with compact support. The spatial cutoff
$b$ equals one on a ball. During the support of $\alpha$ the exterior
of this ball is spacelike to the support of $f$. It suffices to allow
$\alpha$ and $f$ supported in sufficiently small neighborhoods of zero.

**How the flux arises.** Choose one point $B$ in a Euclidean product
and translate it to the origin. Choose $R>0$ smaller than its time
separation from all other points. Take the radius of the ball greater
than $2R$. Insert $T^{\rm M}_{00}$ smeared in space with $b$. Use $g(z)$
for the two holomorphic functions on opposite sides of real time. Let
$S_0$ be the Schwinger function without the insertion.

After the other points are continued, the commutator gives a weak jump,
$$
 \lim_{\eta\downarrow0}\int\alpha(h)
       \big[g(h-i\eta)-g(h+i\eta)\big]\,dh
       =-\partial_{\tau_B} S_0 .
$$
The sign follows from $x^0=i\tau$. Conservation expresses $g'$ through
an integral involving $\nabla b$. On its support the points remain
separated even at $z=0$. Thus $g'$ stays bounded near zero. Replacing
$h$ by zero in the jump costs at most $2C|h|$.

**Integrating the jump.** Take $\chi(\tau,\mathbf y)=\theta(\tau)b(\mathbf y)$,
where $\theta=1$ near zero and is supported in $(-R,R)$. Away from
$\tau=0$ the time density of the negative flux is
$\frac{d}{d\tau}[\theta(\tau)g(i\tau)]$. Integrating outside
$[-\eta,\eta]$ leaves $g(-i\eta)-g(i\eta)$. Shrinking the support
of $\alpha$ identifies the limit with the weak jump. Summing over the
positive points and centering the two words gives the Ward identity of
Section 2 with $\kappa=-1$.

**Formal scope.** Given the weak jump, regularity of the lateral flux
and the separated integrand, Lean proves the integral identity.
The continuation that produces these data from the commutator is
a written argument in Section 3.1 of the paper.

## 9. Measuring inside a fixed spatial cube

*Full paper, Section 9.4, Corollary 10. The spatial window can be
arbitrarily small once its size is fixed.*

Suppose the only available field is $T_{12}$ and measurements are
confined to a bounded region. Write $G_t(\mathbf r)$ for the shear
correlator at time separation $t+2$ and spatial displacement $\mathbf r$.
For $a>0$, take an average $P_j$ and an endpoint difference $D_j$
along the $j$th axis,
$$
 \begin{aligned}
 P_j F(\mathbf r)&=\frac1{2a}\int_{-a}^a F(\mathbf r+u e_j)\,du,\\
 D_j F(\mathbf r)&=\frac{F(\mathbf r+a e_j)-F(\mathbf r-a e_j)}{2a}.
 \end{aligned}
$$
Set $B_z=P_1^2 P_2^2 D_3^2$, $B_x=P_1 D_1 P_2^2 P_3 D_3$ and
$F^\#(\mathbf r)=\overline{F(-\mathbf r)}$. Form the single number
$$
 L_a(t)=2\operatorname{Re}\left\{
 B_z[(B_zG_t)^\#] (0)-B_x[(B_xG_t)^\#] (0)\right\}.
$$
Each $B_i$ shifts any coordinate by at most $2a$. Applying it twice
requires only displacements $\|\mathbf r\|_\infty\le4a$.

**Why it works.** Write $p(s)=\sin(as)/(as)$ with $p(0)=1$, and
$P=p(x)p(y)p(z)$ for the momentum $k=(x,y,z)$. The multipliers of
$B_z$ and $B_x$ are $-z^2P^2$ and $-xzP^2$. Hence
$$
 L_a(t)=2\int_{\mathbb R^3} z^2(z^2-x^2)|P|^4 C_t(k)\,d^3k .
$$
The factor $|P|^4$ is symmetric under exchange of $x,z$ and positive
near the origin. As in Section 6, exchanging these coordinates cancels
the entire scalar contribution. A positive measure with the same spin-two
edge remains. In a theory with excitations, for every $a>0$,
$$
 L_a(t)>0,\qquad \lim_{t\to\infty}-\frac{\log L_a(t)}{t}=\Delta_2 .
$$
A bound $L_a(t)\le C e^{-Dt}$ at arbitrarily large times implies
$m\ge D/2$.

**The cost of localization.** In the supremum norm an average has norm
one and an endpoint difference has norm at most $1/a$. Each $B_i$ thus
has norm at most $1/a^2$. A uniform input error of $\epsilon$ on the
cube gives
$$
 |\widehat L_a(t)-L_a(t)|\le 4\epsilon/a^4 .
$$
The estimate holds separately at each time. Halving the linear size
of the cube multiplies this worst-case error bound by sixteen.

## 10. Two fixed spatial positions suffice

*Full paper, Section 9.5, Corollary 11, equations (31)–(32).*

Use only the real part $G(s,x)$ of the $T_{12}$ correlator at Euclidean
displacement $(s,x,0,0)$. Fix $a>0$ and $c>a$. At the two spatial
positions, match the Euclidean radius $u$ by choosing different times,
$$
 A(u)=G(u,0),\quad B(u)=G(\sqrt{u^2-a^2},a),\quad
 Z(u)=A(u)+\frac{u^2}{a^2}\big(B(u)-A(u)\big).
$$
Use a unit time step. For $r=t+c$ and $t\ge0$, form
$$
 \begin{aligned}
 I(s)&=(s+1)A(s+1)-s A(s)-\int_s^{s+1} Z(u)\,du,\\
 J_a(t)&=\frac{I(r+1)-I(r)}{(r+2)^2}.
 \end{aligned}
$$
The arcs join points of equal radius. The triangle is the weight $w_r$
in the equivalent average of $sF(s)$, with $F$ the reflected curl correlator.

![Matching two spatial positions and averaging the reflected curl.](positions.png)

**Exact identity.** For some $\xi\in(r,r+2)$,
$$
 J_a(t)=\frac{\xi}{(r+2)^2}
   \langle\Phi_{c/2},e^{-(\xi-c)H}\Phi_{c/2}\rangle,\qquad
 \Phi_b=e^{-bH}K_{012}(0)\Omega .
$$
Take the real symmetric part $W$ of the two-point matrix of
$(T_{02},T_{12})$ at $y=(s,x)$ in the $01$ plane. Rotations give
$W_{ij}=f(q)\delta_{ij}+g(q)y_i y_j$ with $q=s^2+x^2$.
Then $A(u)=f(u^2)$ and $Z(u)=W_{00}(u,0)$. Including the reflection
sign gives $F(s)=2h(s^2)+2s^2h'(s^2)$ with $h=2f'-g$.

Put $P(s)=sA(s)-\int_r^s Z(u)\,du$. Then $P'(s)=s^2 h(s^2)$ and
$P''(s)=sF(s)$. Applying the mean value theorem twice to the second
difference of $P$ proves the identity. In a nontrivial theory,
$J_a(t)>0$ and $-\log J_a(t)/t\to\Delta_2$.

**Errors and the gap.** A uniform error $\epsilon$ in $A,B$ on $[r,r+2]$
costs at most $(1+4/a^2)\epsilon$ in $J_a(t)$. If the observed value
and the input error are both bounded above by $C e^{-Dt}$ on the same
arbitrarily late windows, then $m\ge D/2$. A single finite series of
measurements cannot establish this conclusion.

## 11. Two components at one spatial point

*Full paper, Section 9.6, Corollary 12 and equations (33)–(35).*

If the energy density is also available, we can dispense with spatial
averaging, derivatives and time integrals. Measure two **connected**
Euclidean autocorrelations with the same stress normalization, zero
spatial displacement and the same time separation $u=t+2$,
$$
 B(t)=\langle T_{12}(u)T_{12}(0)\rangle_c,\qquad
 C(t)=\langle T_{00}(u)T_{00}(0)\rangle_c .
$$
In a theory with excitations,
$$
 \boxed{\quad Y(t)=15B(t)-C(t)>0,\qquad
       -\lim_{t\to\infty}\frac{\log Y(t)}t=\Delta_2.\quad}
$$
If $Y(t)\le c e^{-Dt}$ at arbitrarily large $t$ with fixed $c,D>0$,
then $m\ge D/2$.

**Why fifteen?** Absorb $M^{-4}$ into the common massive scalar measure.
The scalar numerators are $k_1^2 k_2^2$ for $B$ and $|\mathbf k|^4$
for $C$. On every sphere the average of $k_1^2 k_2^2$ is
$|\mathbf k|^4/15$. To check this, sum
$$
 3x^2y^2+2\left(\frac{x+y}{\sqrt 2}\right)^2
          \left(\frac{x-y}{\sqrt 2}\right)^2
$$
over the three cyclic coordinate pairs. The sum is $|\mathbf k|^4$.
The six products have equal integrals by rotational invariance. This
cancels the scalar contribution. The same numerator identity also
cancels any atom at zero mass on the light cone.

The quartic momentum term in the spin-two part cancels as well. With
$E=\sqrt{M^2+|\mathbf k|^2}$ and $d\theta_2(M)=e^{-M}M^{-4}d\sigma_2(M)$,
$$
 Y(t)=\int_{M>0}d\theta_2(M)\int_{\mathbb R^3}
    \frac{e^{M-(t+2)E}}{2E}
    \left(\frac{15M^4}{2}+5M^2|\mathbf k|^2\right)d^3k .
$$
The weight is positive on every massive shell. Small momenta give
energies arbitrarily close to $M$, proving the limit.

**Error control.** An absolute error at most $\epsilon$ in each input
gives error at most $16\epsilon$ in $Y$. A sufficient test at the same
arbitrarily late times is $15\widehat B-\widehat C+16\epsilon\le c e^{-Dt}$.
Near cancellation of the two large terms demands high absolute precision.

**Two finite times give an upper bound.** For every fixed $h>0$,
$$
 m\le\Delta_2\le -\frac{1}{h}\log\frac{Y(t+h)}{Y(t)}
 -\frac{3}{2h}\log\frac{t+2+h}{t+2}.
$$
The right side decreases to $\Delta_2$. The correction accounts for
three spatial dimensions. A certified lower bound on the gap requires
control at arbitrarily late times.

**Numerical example.** In `submission/point_example.py` the scalar mass
is 1 and the spin-two masses are 1.6 and 3. At $t=8$ with $h=1$, the
correction lowers the upper bound from $1.75703$ to $1.61406$. By $t=48$
the bound is $1.60059$, but the relative error amplification factor
$(15B+C)/Y$ exceeds $10^{10}$. These are model spectral measures.
The example tests the measurement formulas only.

## 12. Sharpness and related results

*Full paper, Sections 1.1 and 10. The free example also distinguishes
a shear decay rate from the spin-two edge.*

**Why the factor is optimal.** For a free real scalar of mass $M>0$,
the one-particle edge is $M$. The normal-ordered stress tensor creates
pairs of invariant mass at least $2M$ from the vacuum. For spatial momenta
$(r,r,0)$ and $(-r,-r,0)$ the $K_{012}$ amplitude is proportional to
$4\sqrt{M^2+2r^2}\,r^2$. For $r>0$ it is nonzero in a neighborhood of
the pair. Taking $r\downarrow0$ gives $\Delta_2=2M$ and $m=M$.

**Conjecture 3.** In [#693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693), Hollenbeck obtained
$m\ge 0.252846772\ldots D$ and conjectured the sharp factor $1/2$.
His [criterion](https://github.com/JHollenb/physics-commons-results/blob/1ea97df7f0575841cb8b8a5344927349856627cc/PC-141/continuum-criterion.md) uses a transform in the strip
$|\operatorname{Im}q|<D$. We follow Zhang and Cui’s
[review #2714](https://github.com/OpenRSI-Foundation/physics-commons/issues/2714) on the adjoint and on how reflection acts
on tensor indices.

**Two arguments for $D/2$.** Ragin also proposed a proof of Conjecture 3
in [#4925](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925). Both arguments use a compact flux identity.
[His paper](https://github.com/antonragin-icl/pc141-spin-two/blob/1d1285dbe30526b6bee93f6912ed563a596f30e1/PC141_Spin_Two_v2.tex) uses analytic discs to bound the sum of the invariant
masses on either side of an insertion. Our proof is independent of that
estimate. The cutoff at $s^2$ and the resolvent give continuation to a
twice-cut plane. Substitution of $q=D\sinh z$ and two maximum-modulus
comparisons yield the coefficient. We make no priority claim for $1/2$.
Section 7 of this guide also weakens the flux condition.

**Connection with [#5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096).** [Section 10 of the companion paper](https://github.com/rgbeast/ym-e10/blob/ec5668bc8151bb25fd819328c6562914b4fa2aa6/phase.pdf)
derives a half-edge bound from a real-time local charge. Here the
Euclidean Ward identity suffices. Section 8 explains how the
[charge condition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L50-L87) implies it. We assume no converse.

**Why the observable matters.** Add the conserved improvement
$$
 \alpha(\partial_a\partial_b-g_{ab}\Box)\phi,\qquad \alpha\ne0 .
$$
It preserves the Ward flux and adds a one-particle scalar contribution
of mass $M$. Its amplitude is proportional to $p_0p_1$ for the $T_{01}$
used in #5096, and to $p_1p_2$ for $T_{12}$. Both can be nonzero arbitrarily
close to rest. The separate correlators have rate $M$, while
$15G_{12,12}-G_{00,00}$ retains rate $2M$. Halving the measured rate
then gives the exact gap $M$ in place of $M/2$. The timelike decomposition
is standard. See [Karateev](https://arxiv.org/abs/2012.08538), [equations (3.49)–(3.51)](https://arxiv.org/pdf/2012.08538#page=21).

| Improved free scalar | Decay rate | Lower bound from half the rate |
| :--- | :---: | :---: |
| $T_{01}$ or $T_{12}$ separately | $M$ | $M/2$ |
| $15G_{12,12}-G_{00,00}$ | $2M$ | $M$ |

**Other spectral questions.** [Yu in #4794](https://github.com/OpenRSI-Foundation/physics-commons/issues/4794) gives a conditional
test for nonzero spin-two weight in three dimensions. A nonzero measure
can reach arbitrarily close to zero. Here we need an empty interval
$(0,D)$ in four dimensions. [Chen in #1760](https://github.com/OpenRSI-Foundation/physics-commons/issues/1760) obtains strong-coupling
bounds at fixed lattice spacing. Our continuum application requires a
threshold in physical units in a specified vacuum phase.

## 13. Where this fits on the PC-141 roadmap

*Full paper, Section 1.2. “Stage I” is our name for this part of the work.*

**Direct continuum route.** On the [Yang–Mills roadmap](https://openrsi.foundation/openrsi-physics/yang-mills/) the
full mass-gap targets are [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/) for $SU(2)$ and [YM-E11](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E11/) for the other
compact simple groups. The result gives a **conditional reduction** of
both targets to a decay estimate for one combination of correlators.
The lower bound can depend on the group.

**What remains to be proved.** Work in a single physically identified
vacuum phase as required by [YM-D15](https://openrsi.foundation/openrsi-physics/yang-mills/YM-D15/). We need a nonzero vacuum complement,
the hypotheses in Section 1 or Section 7 of this guide, and a positive
spin-two threshold in this same phase. Under the field and Ward
hypotheses, the last condition is equivalent to finding constants
$C,D>0$ and a sequence $t_n\to\infty$ such that
$$
 15G_{12,12}(t_n+2)-G_{00,00}(t_n+2)\le C e^{-Dt_n}.
$$
Both correlators are connected and at zero spatial displacement.
This would give $0<D/2\le m<\infty$. The paper leaves this decay
estimate open for Yang–Mills theory. The construction and identification
of the fields and the proof of a positive rate remain necessary for the
[full Clay problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) in [YM-E6](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E6/).

**Why the map associates #693 with [YM-E2](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E2/).** The [roadmap data](https://openrsi.foundation/openrsi-physics/data/yangmills.json)
list Hollenbeck’s work under that block and also discuss it under [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/).
YM-E2 asks for a positive threshold for one nonzero state produced by
the centered trace of the stress tensor. This is a scalar observable.
Our conclusion covers the whole vacuum complement, including that state
once it has been constructed in the same phase. A bound for the trace
state alone does not supply a spin-two threshold.

**Transferring estimates.** The abstract criterion [YM-A7](https://openrsi.foundation/openrsi-physics/yang-mills/YM-A7/) uses a common
decay rate on a dense family of states. The Ward identity connects this
family to a single spectral channel. Transferring estimates from mixed
Wilson correlators to a selected phase is the separate [YM-E10](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E10/) question
studied in [#5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096). The present theorem starts within the
selected phase.

**Which Hilbert space?** Products of the chosen fields acting on the
vacuum must span a dense subspace of the full physical Hilbert space.
If cyclicity holds only in the subspace generated by stress insertions,
the argument bounds the spectrum only in that subspace. This is why
identifying the fields matters even after the analytic estimate is proved.

## 14. What Lean proves

*Full paper, Section 11. The public statements in the full archive are
in `Theorem1.lean` under `SpinGap.Theory`.*

**The formal theorem.** Lean 4.12.0 with Mathlib v4.12.0 derives a
spectral bound for the self-adjoint Hamiltonian from explicit spectral,
Euclidean and Ward data and the spin-two threshold. The gap, holomorphy
of the truncated transform and the factor $1/2$ are conclusions.

1. **Spectral measure and totality.** The proof constructs the spin-two
   measure from spectral amplitudes. In `momentum_gap` it derives
   totality of ordered field products from cyclicity and momentum
   distribution support, using Fourier inversion at fixed damping.
2. **The real-axis estimate.** The proof removes scalar and null
   contributions, establishes the compact flux identity, takes the
   outer boundary to infinity and bounds the transform on the real
   axis. The `local_gap` version allows the sparse times of Section 7.
3. **The complex argument.** `Operator.lean` and `Continuation.lean`
   construct the resolvent representation, control the transverse
   truncation and prove holomorphy. `SpinGap.lean` carries out both
   rectangle comparisons.
4. **Spectrum and measurements.** In `Theorem1.lean`, `mass_gap`,
   `operator_gap` and `two_sided` give the spectral projection bound,
   the Hamiltonian bound and $m\le\Delta_2\le2m$. With the stated
   spectral data, Lean also checks the $D/8$ resolution bound, the
   two-position test, the spin-two subtraction in `one_point` and
   error control in `point_gap`.

**The formalization from the Wightman axioms is incomplete.** One must
still construct the joint spectral representation of translations,
disintegrate the stress measure and continue general Wightman functions
to Euclidean configurations. The resulting ordered matrix elements,
reflections and flux data must all be identified in the same theory.
The paper supplies a written argument. The Ward condition remains an
additional physical assumption. The free Fock-space construction, the
passage from the commutator to the boundary data and the finite-time
correction in Section 11 of this guide also await full formalization.

**Reproducibility.** The project has 76 modules. Kernel replay checked
4,094 declarations, including auxiliaries. The only axioms used were
`propext`, `Classical.choice` and `Quot.sound`. The audit matched 568
axiom reports and checked 20 external applications. See `THEOREM.md`
for the hypotheses and `LEAN.md` for the required tools. From the
root of the unpacked full archive, run

```sh
export TMPDIR="$PWD"
sha256sum -c verification/sources.sha256
python3 verification/audit.py --cache
```

The manifest checks that the formal sources match the release.
The audit builds the project, checks example applications and
replays the project declarations in a fresh environment using the same
Lean kernel. The upstream dependencies are trusted.

For background see [Osterwalder and Schrader](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-31/issue-2/Axioms-for-Euclidean-Greens-functions/cmp/1103858969.pdf) ([DOI](https://doi.org/10.1007/BF01645738)),
[Streater and Wightman](https://press.princeton.edu/books/paperback/9780691070629/pct-spin-and-statistics-and-all-that) ([digital edition](https://doi.org/10.1515/9781400884230)) and
[Sanders](https://arxiv.org/abs/1010.3978). OpenAI Codex assisted with the work, which awaits
expert review.
