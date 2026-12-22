# Spectral input and the verified continuation

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

The intermediate theorem is `SpinGap.spectral_gap` in [Continuation.lean](Continuation.lean).
It proves $D/2\le m$ for $D>0$ and $m\ge0$ from the following data for each
$\delta>0$, with $b<m+\delta$. The index $b$ corresponds to the lower energy
edge of a nonzero centered word in [the mathematical note](submission/proof.md).
Large-$s$ quantifiers are eventual in the real parameter $s$.

## Real-axis hypotheses

* `Spatial` concerns the amplitude $a_s(x)=-i\sum_j x_j f_{j,s}(x)$.
  It assumes integrability and, outside a fixed cube, the uniform estimate
  $|a_s(x)|\le C\|x\|_\infty e^{-D\|x\|_\infty}$.
* `Rates` gives the real-axis exponential upper bound with rate
  $\sqrt{m^2+q^2/4}$ on each compact real interval and the lower bound at zero
  with rate $b$. Both permit arbitrary positive errors in the rates.
* `Modes.Lines` is the scalar spectral representation of a Fourier integral
  in the first coordinate at fixed transverse position $u$. The same coefficients
  must work for every real momentum. They are bounded complex-linear functionals
  $L_{s,u}$ on triples of continuous functions on a common compact space $K$.
  They must be Bochner integrable in $u$ on $[-s^2,s^2]^2$ with norm bounded
  there by $B(s^n+1+\|u\|_\infty)$ for some fixed $B,n$.

More precisely, let $\omega,p$ be continuous real functions on $K$ with
$D|p|\le1$. For real $q$ set $w=e^{-iq\omega}$ and $z=1+iqp$.
The real-axis input requires, for almost every transverse position in the square,
$$
\int_{\mathbb R} a_s(t,u)e^{-iqt}\,dt =
L_{s,u}\left(w,\ w\int_0^\infty e^{-tz}\,dt,\
w\int_0^\infty t e^{-tz}\,dt\right).
$$
The integrals inside the triple are pointwise functions of the mode. This
identity, the coefficient bounds and the QFT inputs above remain hypotheses.

## Construction verified by Lean

* `moment_zero` and `moment_one` evaluate the two complex integrals at
  $\operatorname{Re}z=1$ as $1/z$ and $1/z^2$ by explicit primitives.
  `no_pole` uses the signed support condition to exclude zeros on the slit plane.
  `Modes.diff` differentiates the triple $(w,w/z,w/z^2)$ in the Banach algebra
  of continuous functions using the exponential and inversion on the unit group.
* `Modes.J` applies the integrated functional to this triple.
  `Modes.hol` proves holomorphy on the slit plane. `Modes.match_cut`
  proves equality with the transverse truncation for real $q$ using Fubini
  and evaluation of the Bochner integral. `Modes.growth` bounds the result
  on each compact subset by $C_K s^{4+\max(n,2)}$, using square area $4s^4$.
* `spatial_bound` proves the uniform real-axis cutoff error
  $B'\exp(-Ds^2/2)$. On the omitted set $r=\|x\|_\infty\ge s^2$.
  For sufficiently large $r$ the factor $r e^{-Dr}$ is bounded by
  $e^{-Dr/2}(1+r)^{-N}$ with $N=\dim(\mathbb R^3)+1$.
  The latter polynomial weight has finite integral.
  `truncation` gives eventual error at most $e^{-Ls}$ for any fixed $L$.
* `build_approximation` supplies all five fields of the previous
  `Approximation` interface, so the analytic comparison applies.

## How the input arises in the paper

Take $K=[-1,1]^2$ and scale its coordinates to $\omega\in[-L,L]$ and
$p\in[-1/D,1/D]$, where $L$ is the word-dependent splitting distance in
Sections 5.1 and 7 of [the paper](submission/proof.md). The central slab functional integrates the first component
at $(\omega,p)=(t,0)$ against $a_s(t,u)\,dt$ on $[-L,L]$.

In tail $\sigma=\pm1$ use $x_1=\sigma(L+v)$ with $v\ge0$.
Let $d\nu_{i,s,u,\sigma}(E)$ be the matrix-element measure of the energy
projections between the two vectors in (10). Its total variation is bounded
by the product of their norms by orthogonality and Cauchy–Schwarz. At
$(\omega,p)=(\sigma L,\sigma/E)$ the contribution of this measure to the
functional on a triple $g$ is
$$
-i\int_{[D,\infty)}
\left(\frac{a_i}{E}g_2(\omega,p)
      +\frac{b_i}{E^2}g_3(\omega,p)\right)d\nu_{i,s,u,\sigma}(E)
$$
with $a=(\sigma L,u_1,u_2)$ and $b=(\sigma,0,0)$ here denoting the
coordinate coefficients. This follows by rescaling $t=Ev$ in the time moments.
The support and denominator scaling are checked separately by `normalized_energy`.
The coefficient norm is $O(1+\|u\|_\infty)$ for the tails and polynomial in
$s$ for the central slab. The tail measure varies continuously in total variation
because the translated vector varies in norm. The slab functional is continuous
in operator norm by continuity of the insertion on compact separated configurations.
Consequently the coefficients are Bochner integrable on each finite square.

The passage from Wightman fields to these matrix elements, the spectral theorem
application and the rescaling of the original matrix-element integrals are written
steps. This module begins with the normalized representation. [Operator.lean](Operator.lean) now derives that representation from heat orbits by a separate functional calculus argument, detailed in [OPERATOR.md](OPERATOR.md).
