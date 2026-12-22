# Component distributions and plane-wave tests

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Components.lean](Components.lean) and [Waves.lean](Waves.lean) lead to
`SpinGap.Operator.wave_gap`. The theorem requires $m\ge0$, $D>0$ and,
for every $\delta>0$, a word with $b<m+\delta$ and compatible reflected,
Ward and component data. It concludes $D/2\le m$.

## What the component data specify

Write $z=((E_1,p_1),(E_2,p_2))$, $k=p_1-p_2$, and
$\bar E=(E_1+E_2)/2$. The prescribed local function is

$$P_{s,x}(z)=e^{-(s-4)\bar E}e^{i k\cdot x}.$$

For each word, `Components.Data` supplies the kernel and three fixed
tempered distributions $U_j$ supported on the closed spectral set
`shell m` defined in [Cutoff.lean](Cutoff.lean). For every sufficiently
large $s$ and every $x$, it assumes component values $v_j$ with
$a_s(x)=-i\sum_j x_j v_j$. Each $v_j$ must equal $U_j(g_j)$ for some
Schwartz test agreeing with $P_{s,x}$ in a neighborhood of each point
of the set. The test and neighborhoods may depend on $j,s,x$.
`Waves.represents_iff` shows that for $s\ge5$ this last condition is
equivalent to evaluation on the explicit test below.

## The spatial factors

Shifting $p_1$ by $t e_j$ leaves both energies fixed. The phase gains
$e^{itx_j}$, so its derivative at zero is $i x_j P_{s,x}$. Define

$$W=\sum_j\partial_{p_{1j}} U_j,\qquad
  (\partial_{p_{1j}}U_j)(g)=-U_j(\partial_{p_{1j}}g).$$

A test vanishing near each spectral point has all first derivatives
vanishing there. Thus $W$ retains the support condition. Local equality
of tests also gives local equality of derivatives. By
`Components.combine_action`, every common Schwartz extension $F_{s,x}$
of $P_{s,x}$ satisfies $W(F_{s,x})=-i\sum_j x_j v_j$.

## Building the common family

For $s\ge5$ use the smooth width-one cutoff $\chi_m$ of
[Cutoff.lean](Cutoff.lean) and set

$$f_s(z)=\chi_m(z)e^{-(s-4)\bar E},\qquad
  F_{s,x}(z)=e^{i L_x(z)} f_s(z),\qquad L_x(z)=k\cdot x.$$

The cutoff equals one on the open $1/8$-neighborhood of the spectral
set, independently of $x$. On the $1/2$-neighborhood containing its
support, $\bar E\ge-1$ and $\|z\|\le4(2+\bar E)$. These inequalities
let the heat factor absorb all polynomial weights. The cutoff product
estimate then proves $f_s$ is Schwartz.

For a real linear form $L$, put $M_L f=e^{iL} f$. Write $p_{k,j}$ for
the seminorm with weight $\|z\|^k$ and derivative order $j$. Define

$$C_{k,j}(f)=\sum_{i=0}^{j}\binom ji i!
  \big(p_{k,j-i}(f)+p_{k+1,j-i}(f)\big).$$

The product rule and the unit modulus of the oscillatory factor give

$$p_{k,j}(M_L f)\le C_{k,j}(f)(1+\|L\|^j).$$

For $\|L-K\|\le1$, factor the difference as
$(e^{i(L-K)}-1)M_K f$. The zeroth derivative costs one extra power of
$\|z\|$, while positive derivative orders give powers of $\|L-K\|$.
The result is

$$p_{k,j}(M_L f-M_K f)\le 2\|L-K\| C_{k,j}(M_K f).$$

Since $x\mapsto L_x$ is continuous linear, these estimates prove
continuity into Schwartz space and polynomial growth in $x$ for each
seminorm. The constants may depend on $s$. This proves
`Waves.extensions` for every real $m$. Applying `Components.Data.toPoint`
and [the interchange theorem](EXCHANGE.md) supplies the input to the
earlier Fourier and gap argument.

## Remaining assumptions

The proof constructs the test family and the combined distribution.
[Reduction.lean](REDUCTION.md) derives the three component representations
from a full centered distribution with the indicated Laplace and smearing
data. Section 5.2 of the [paper](submission/proof.md) gives the field-theoretic construction. For the exact formal starting point see [THEOREM.md](THEOREM.md). See the separate
[component check](components-check.txt) and [wave check](waves-check.txt).
