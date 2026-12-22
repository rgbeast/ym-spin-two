# Centering at the two insertion gaps

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Vacuum.lean](Vacuum.lean) derives the centered input to
[Intervals.lean](INTERVALS.md) from four uncentered matrix elements and
separate spectral conditions in the two adjacent gaps. Its final theorem
is `SpinGap.Operator.vacuum_gap`.

## The vacuum projection

For a unit vector $\Omega$ let

$$P u=\langle\Omega,u\rangle\Omega,\qquad Q=1-P.$$

Both maps are self-adjoint idempotents. The formalization proves
$Q\Omega=0$, $\langle\Omega,Qu\rangle=0$, and commutation of $Q$ with
any continuous linear operator fixing $\Omega$ and preserving the
inner product against it. This includes vacuum-preserving unitaries.

The left word is represented by the bra vector $u$ and the right word
by $v$. The inner product is conjugate-linear in its first argument.
For a complex-linear insertion $M$, the exact expansion is

$$
\begin{aligned}
\langle Qu,M Qv\rangle
={}&\langle u,Mv\rangle-\langle Pu,Mv\rangle\\
 &-\langle u,M Pv\rangle+\langle Pu,M Pv\rangle .
\end{aligned}
$$

The formal input uses an algebraic linear map at each $(s,x)$. No operator
norm estimate for $M$ is used. A field-theoretic application must justify
the matrix elements on the required vectors.

## Support of the centered distribution

Write $W_{ij}$ for the four tempered distributions. A flag equal to one
inserts $P$ at the corresponding gap. The first flag refers to the left
word, whose gap momentum is the **second** momentum in the right-first
convention of [Reduction.lean](REDUCTION.md).

For each fixed flag at the other gap, `Blocks` assumes two single-gap
spectral statements on compactly supported Schwartz tests.

* $W_{0j}-W_{1j}$ is carried by the set $A$ where $p_L\in\Sigma$ and
  every internal gap is forward.
* $W_{i0}-W_{i1}$ is carried by the set $B$ where $p_R\in\Sigma$ and
  every internal gap is forward.

Here $\Sigma$ is the closed sector of the spectral input. A test vanishing
on a neighborhood of each point of the indicated set must give zero.
The two ways of grouping
$W^c=W_{00}-W_{10}-W_{01}+W_{11}$ give both conditions for $W^c$.

The general lemma `Carriers.inter` proves that $W^c$ is carried by
$A\cap B$ on **all** Schwartz tests. For a compactly supported test $f$
vanishing near $A\cap B$, the compact set $A\cap\operatorname{tsupp} f$
is disjoint from $B$. A smooth cutoff equal to one near this compact set
and supported away from $B$ splits $f$ into two tests, one annihilated by
each condition. For arbitrary $f$, multiply by a smooth cutoff equal to
one outside radius $R$. This tail tends to zero in every Schwartz
seminorm. The extra weight $k+1$ controls the error at weight $k$.
[Residual.lean](Residual.lean) supplies derivative bounds uniform in
the set being cut off. Subtracting the tail preserves local vanishing
and gives compact support.

## Matching to the ordered representation

For $s\ge5$, `uncentered_test` constructs a common continuous test
family on the full forward cone, using the zero-mass cutoff. It includes
zero momentum and therefore also tests the vacuum terms. The four
Laplace identities are assumed there. The theorem `four_terms`
combines their integrals. The same test agrees with the ordered product
near the smaller joint support. The choice-independence result from
[Intervals.lean](Intervals.lean) yields `Input.ordered` for the centered
amplitude. Applying `interval_gap` gives $D/2\le m$.

## Scope

This intermediate result assumes the one-gap support statements and four Laplace identities. [Insertion.lean](Insertion.lean) proves one-gap support from translation matrix elements on dense sets of tests. [Universal.lean](Universal.lean) uses the four scalar readings directly.
The projection algebra alone does not establish the identification
of the zero-momentum spectral projection with the vacuum or derive the
Wightman-to-Schwinger correspondence. The intermediate result also takes a closed sector, an energy floor,
boost property, smearing geometry, a kernel, reflected and Ward data,
near-edge words and positivity of $D$ as inputs.
The Hilbert space used for reflection may differ from the space of
the vacuum matrix elements.

The [vacuum checks](vacuum-check.txt) list the dependencies of the
support lemmas, projector identities, matrix-element expansion and final
gap implication. The [full build log](lake-check.txt) records the project
build with pinned dependencies.
