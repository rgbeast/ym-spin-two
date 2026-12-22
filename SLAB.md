# From position-space insertions to the Fourier decomposition

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

The outer theorem in [Slab.lean](Slab.lean) is
`SpinGap.Operator.reflected_gap`. It proves $D/2\le m$ with $D>0$ and
$m\ge0$. The data for each near-minimizing word may depend on the word.
The Hilbert space is a common nontrivial complete complex inner product space.

## Inputs

For each $\delta>0$ assume there are a real $b<m+\delta$, a continuous
spatial amplitude $a_s$ for each $s$, and the following data.

1. The two Fourier estimates `Rates m b` in [SPECTRAL.md](SPECTRAL.md). The [Ward module](WARD.md) supplies these estimates under explicit spectral and smearing hypotheses.
2. A fixed $L>0$ and a polynomial bound on $|a_s|$ on the cube
   $\|x\|_\infty\le L$ for all sufficiently large $s$.
3. A `Face` for each of the six oriented coordinate directions. In each
   orientation use $t\ge0$ for distance past the face, $y$ for the two
   other coordinates, and $x$ for the resulting position. The pointwise
   input `Reflected.insert` is
   $$
   a_s(x)=\langle A_s,U(t)B(y)+t U(t)C(y)\rangle.
   $$
   It is required eventually in $s$, simultaneously for all six directions,
   all $y$ and all $t\ge0$. This hypothesis includes consistency where the
   exterior regions overlap.
4. The operator family satisfies $U(0)=I$, strong continuity, and
   $\|U(t)\|\le e^{-Dt}$ for $t\ge0$. A bounded self-adjoint $T$ satisfies
   $D\|T\|\le1$ and $(TU(t)b)'=-U(t)b$ for positive $t$ and every vector $b$.
   Extend $U$ constantly to negative times if needed. The continuous vectors
   $B(y),C(y)$ satisfy $\|B(y)\|\le F(1+\|y\|)$ and $\|C(y)\|\le F$.
5. The reflection input is a fixed vector $W$ and contractions $V_s$ with
   $\|A_s\|^2\le |\langle W,V_s W\rangle|$ for large $s$. The inequality
   allows the projection of the left vector onto the insertion subspace.

The existence of these data for Wightman fields remains a physical and
mathematical input. In particular, the Lean theorem does not derive reflection
positivity or the rotation of Schwinger functions from the axioms.

## Verified steps

* `reflection_norm` gives $\|A_s\|\le\|W\|$ by Cauchy–Schwarz.
  `face_cover` chooses an oriented coordinate with magnitude
  $r=\|x\|_\infty$. Then $t=r-L$ and $\|y\|\le r$.
  `Face.far` bounds the amplitude by
  $\|W\|e^{DL} F(1/L+2)r e^{-Dr}$. The finite union over directions
  gives a common constant and scale in `Reflected.far`.
* `spatial_integrable` combines compact continuity with an integrable
  majorant on the exterior. `Pointwise.spatial` derives the old `Spatial`
  hypothesis. No assumption of absolute integrability of the line integrals
  is needed. Fubini gives it for almost every transverse position.
* `slabFunctional` integrates $a_s(t,y)g(j(t))$ on $[-L,L]$.
  Here $j(t)=(t/L,0)$ in the rectangular chart. The map from the restricted
  amplitude to the functional is bounded linear. This gives continuity in
  $y$ for the operator norm. `Pointwise.core_bound` uses the near and far
  estimates to control its norm on the growing square by a polynomial of
  degree $\max(n,2)$ when the local input has degree $n$.
* `slab_eval` evaluates this functional on a pure phase. `ray_integral`
  moves the vector integrals through the matrix element and checks the phase
  with the appropriate orientation. `split_three` applies translation and
  reflection invariance of Lebesgue measure, including endpoint conventions.
  Together these give the former `Split.split` equality in `Pointwise.split_eq`.
* `Reflected.pointwise` uses the signed spectral charts from the operator
  norm bound. `Pointwise.toSplit` supplies the full input of
  [Operator.lean](Operator.lean). The result then passes through
  [Continuation.lean](Continuation.lean) and [SpinGap.lean](SpinGap.lean).

## Interpretation for the written argument

In the notation of Section 5.1 of [the paper](submission/proof.md), on a face
normal to coordinate $i$ group the three terms in $-i\sum_j x_j f_{j,s}$
into the value at the face and the term linear in $t$. For the rotated
insertion vectors $B_j(y)$, these groups correspond to
$B(y)=-i\sum_j x_j(0,y)B_j(y)$ and $C(y)=-i\sigma B_i(y)$.
Uniform norm bounds on the translated vectors give the stated growth.
The double reflection argument identifies the squared norm before projection
with the matrix element of the original time contraction. If a common ambient
space is used, the restricted energy generator can be extended by $D I$
on its orthogonal complement. These identifications are written steps.
