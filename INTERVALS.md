# Continuous Laplace tests for finite ordered words

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Intervals.lean](Intervals.lean) supplies the continuous residual family
used by [the spectral reduction](REDUCTION.md). The resulting entry point
is `SpinGap.Operator.interval_gap`. The number $n$ of internal time
intervals is any natural number, including zero. It may vary between
components and words.

## The residual exponent

The full momentum variable is $z=(p_R,p_L,p_1,\ldots,p_n)$ with the
maximum norm. Each four-momentum has an energy $E$ and a spatial part
$\mathbf p$. For a compact parameter space $Y$, `Geometry` contains
continuous times, positions and a complex weight $a_y$. The insertion
has time $|t|<1$, offsets $\tau_L,\tau_R>0$ and internal intervals
$\Delta_i>0$. Write $d_L=2+\tau_L+t$, $d_R=2+\tau_R-t$.
At fixed $y$, define the real-linear form with complex values

$$L_y(z)=-d_L E_L-d_R E_R-\sum_i\Delta_i E_i
+i\left(\mathbf p_L\cdot x_L-\mathbf p_R\cdot x_R+
\sum_i\mathbf p_i\cdot u_i\right).$$

Here $u_i$ are the internal spatial differences. The formula for the
adjacent gaps matches the right-first convention in `Adjacent.split`.
Both $d_L$ and $d_R$ exceed one. The compact set obtained by adjoining
one to all the ranges of $\Delta_i$ has a strictly positive minimum
$c$, also when $n=0$. On the support $A$, every energy dominates the
maximum norm of its spatial part. The two adjacent bounds follow from
the sector hypothesis, and the internal bounds are spectral inputs.
Consequently $\operatorname{Re}L_y(z)\le -c\|z\|$ on $A$.

## Schwartz continuity

[Residual.lean](Residual.lean) works on a finite-dimensional real normed
space. A normalized smooth convolution gives a cutoff $\chi_A$ equal to
one on the open $1/8$-neighborhood of $A$ and supported inside the
$1/2$-neighborhood. All derivatives are bounded. If $\|L\|\le B$ and
$\operatorname{Re}L\le-c\|\cdot\|$ on $A$, then on this larger neighborhood

$$\operatorname{Re}L(z)\le B+c-c\|z\|.$$

The exponential therefore absorbs every polynomial weight. To compare
two such forms $L,K$, the proof differentiates $e^{Lz}a$ with a constant
vector $a$. Each derivative replaces the coefficient by the map
$h\mapsto L(h)a$. Induction on derivative order, followed by the cutoff
product estimate, gives for each Schwartz seminorm

$$p_{k,j}\left(\chi_A(e^L-e^K)\right)\le C_{k,j}\|L-K\|.$$

The constants may depend on $A,c,B$. Compactness supplies a bound $B$
for the family $L_y$. The continuous Schwartz family produced by
`Intervals.residual` is $H_y=a_y\chi_A e^{L_y}$.

## From tests to the gap bound

For $s\ge5$, `full_test` multiplies $H_y$ by the lifted two-gap
plane-wave test. The full family agrees near each point of $A$ with
the ordered product at shift $s$ and insertion position $x$.
`choice_independent` uses the support of the centered distribution
to show that any local representative gives the same component value.
`Ordered.of_pointwise` permits representatives chosen separately at
each $y$. Their scalar values coincide with those of the continuous
family. `Ordered.full` then supplies the data for `reduction_gap`.

[Vacuum.lean](VACUUM.md) supplies the centered Laplace identity and
joint support used here from four matrix elements and single-gap
spectral conditions. The construction also requires the
centered tempered distribution with the indicated spectral support,
the sector assumptions, compact ordered smearing geometry, the kernel,
reflection and Ward hypotheses, near-edge words and $D>0$.
The resulting implication $D/2\le m$ does not establish Yang–Mills
existence or threshold positivity.

See the [residual test checks](residual-check.txt) and
[interval checks](intervals-check.txt).
