# From heat orbits to spectral coefficients

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Operator.lean](Operator.lean) proves `SpinGap.Operator.operator_gap` by deriving
the `Modes.Lines` input of [Continuation.lean](Continuation.lean). The older
[scalar spectral argument](SPECTRAL.md) gives a separate way of interpreting
that input. The proof uses Mathlib's continuous functional calculus on the
bounded inverse energy operator and works on a general complex Hilbert space.

## Verified argument

Let $T$ be bounded self-adjoint. In the intended application $T$ is the inverse
of the energy generator restricted to the subspace at energies at least $D$.
For a half-line of orientation $\sigma=\pm1$ and endpoint $\omega$, the
spectral coordinate is $p=\sigma\lambda$ for $\lambda\in\operatorname{spec} T$.
The chart requires $D|p|\le1$. The separate constructor `from_bound` supplies
both charts from $D\|T\|\le1$ for a nontrivial space. It uses $K=[-1,1]^2$,
$\omega=\sigma L$ and the embedding $\lambda\mapsto(\sigma,\sigma D\lambda)$
with real spectral values. This choice keeps $K$ fixed across words.

For real momentum $x$ put $c=i\sigma x$.
`Chart.resolvent` proves that the functional calculus image $R$ of
$(1+c\lambda)^{-1}$ satisfies $R(I+cT)=I$. It commutes with $T$.
For a continuous vector orbit $u$ assume $(Tu)'=-u$ for positive times and
$\|u(t)\|\le C e^{-dt}$ with $d>0$. The rate here need not equal $D$.
`Heat.orbit` proves integrability and vanishing at infinity for $u$ and $tu$.
For $w(t)=e^{-ct}u(t)$ and $S=RT$, the product rule gives
$$
(Sw)'=-R(I+cT)w=-w.
$$
Integrating this derivative and that of $tSw$ gives the vector identities
$$
\int_0^\infty w(t)\,dt=S u(0),\qquad
\int_0^\infty t w(t)\,dt=S^2 u(0).
$$
These are `primitive` and `moments`. Only $Tu$ has to be differentiable.

For a mode triple $g$ write $\Phi(g_j)$ for the operator given by pulling
component $j$ back to the spectrum and applying the functional calculus.
`Chart.coeff` constructs the bounded functional
$$
g\longmapsto\langle A,\Phi(g_2)T u(0)+\Phi(g_3)T^2 v(0)\rangle .
$$
On the analytic kernel it equals the sum of the two vector moments paired
with $A$ and multiplied by $e^{-ix\omega}$ (`Chart.coeff_ray`).
`Branch.local_int` and `Branch.local_bound` prove transverse integrability
and linear growth of these functionals from continuity and bounds on the
initial vectors. `Split.lines` adds the two branches and the central
functional. The subsequent continuation, cutoff and maximum modulus
arguments are described in [SPECTRAL.md](SPECTRAL.md) and [LEAN.md](LEAN.md).

## Remaining assumptions and physical interpretation

The intermediate operator theorem retains `Spatial` and `Rates` for each near-minimizing
word. It replaces `Modes.Lines` with `Split`. In particular, the equality
`Split.split` is an **input**. It decomposes the longitudinal Fourier integral
at fixed transverse position into the following three parts.

* A bounded functional on the pure phase, continuous in transverse position
  with norm polynomial in the word separation.
* Two matrix elements of modulated heat orbits as in the displayed vector
  integrals, one for each orientation. Each branch has its own operator and
  chart. The left vectors are uniformly bounded. The initial vectors for the
  two moments are continuous in the transverse position and their norms grow
  at most linearly there, uniformly in separation.

To obtain this decomposition in the paper, split the line at $\pm L$.
On the middle interval use the functional
$g\mapsto\int_{-L}^L a_s(t,y)g(t/L,0)\,dt$ on the rectangular chart.
In the tails substitute $x_1=\sigma(L+t)$ and group the constant and linear
terms in the insertion coordinate as two heat orbits. The prefactor $-i$
is absorbed in the right vectors. Restrict the Hamiltonian to the spectral
subspace of the insertion and project the left vector onto this subspace.
The spectral theorem gives the inverse bound and exponential decay there.
For $t>0$, differentiating $H^{-1}e^{-tH}$ gives $-e^{-tH}$.
The orbits can be extended constantly to negative times for the Lean
continuity condition.

The [paper](submission/proof.md) obtains the heat representation by spatial reflection. [Diagonal.lean](Diagonal.lean) constructs the clipped evolution from the spectral resolution. [Hamiltonian.lean](Hamiltonian.lean) and [Resolvent.lean](Resolvent.lean) identify the unbounded generator and its spectral edge.

The [Slab module](SLAB.md) derives the split and spatial estimates from pointwise data. [Translations.lean](Translations.lean) and [Rotation.lean](Rotation.lean) supply the estimates on the reflected matrix elements.
