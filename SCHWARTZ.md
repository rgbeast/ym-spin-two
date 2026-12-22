# Schwartz seminorms and the localized action

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Schwartz.lean](Schwartz.lean) constructs the functional used in
[Support.lean](Support.lean). The entry point is `SpinGap.Operator.schwartz_gap`.

## Continuous distributions

The test space is Mathlib's complex Schwartz space on two real four-momenta
with the product maximum norm. A tempered distribution W is a continuous
complex-linear functional on this space. The theorem `finite_order` applies
`Seminorm.bound_of_continuous` to the pullback of the complex norm.
It obtains K and C such that for any nonnegative B,

$$\left(\forall k,j\le K,\ \forall x,\quad
\|x\|^k\|D^j f(x)\|\le B\right)
\quad\Longrightarrow\quad |W(f)|\le C B.$$

Here derivatives are real Fréchet derivatives in the multilinear operator norm.

## From test derivatives to the action

For each tube width and each finite order, assume a family of test data
as in `Represents`. At every x, each derivative through order K is a finite
sum of the scalar terms of [SUPPORT.md](SUPPORT.md) times fixed multilinear
maps. The sum of the norms of those maps is uniformly bounded by L.
Each contributing point lies within half the tube width of a pair of
future causal momenta. Its mean energy E and longitudinal transfer agree
with the scalar term. The mass and transfer restrictions of `Tube` still apply.

The lemma `InTube.weight` proves $\|x\|\le4(2+E)$ from this geometry.
If the term coordinates satisfy $(2+E_i)^N|v_i|\le B$, where $N\ge K$,
then $2+E_i\ge1$ and all required weighted derivatives are bounded by
$4^K B L$. The resulting action bound is $C4^K L B$.

To construct a linear action on the coordinates, take the subspace of pairs
$(v,f)$ satisfying the derivative identities and project onto v. A linear
right inverse on the range gives a choice of test function. The difference
of any two choices has coordinate bound zero, so W vanishes on that
difference. This proves independence of the choice and recovers the prescribed
pairing for each generator. No prior bound on the averaged Fourier transform
is used.

## Scope

The theorem assumes a single W whose pairing on the indicated tests equals
the momentum average. It also assumes the derivative identities, their
uniform coefficient bound and localization. The [cutoff module](CUTOFF.md) now constructs localized Schwartz tests from smooth profiles with explicit derivative bounds, bypassing the row identities. Section 5.2 of the [paper](submission/proof.md) derives the representation used in [Universal.lean](Universal.lean).
The reflected representation, Ward data and family of words are unchanged.
See [compiler output](schwartz-check.txt) for the axiom lists.
