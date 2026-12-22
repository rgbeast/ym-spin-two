# From the full momentum distribution to two adjacent gaps

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Reduction.lean](Reduction.lean) constructs the three tempered distributions
used by [the plane-wave argument](WAVES.md). The entry point is
`SpinGap.Operator.reduction_gap`. It is conditional on a spectral sector,
the full centered Laplace representation described below, and the earlier
reflection, Ward, kernel and near-edge inputs.

## Kinematics

In [Spectrum.lean](Spectrum.lean), `Sector m` requires $E\ge m$ for
each state $(E,p)$ and the existence in the same sector of a state of
energy $(\sqrt{r^2+|u|^2}E-u\cdot p)/r$ for every $r>0$ and spatial
vector $u$. This uses just the energy component of boost covariance.
Here $|p|^2=p\cdot p$ is Euclidean. The Lean product norm on
`Space3` is the maximum of the coordinate norms.

Multiplying by $r$ and taking $r\downarrow m$ gives
$$m^2+u\cdot p\le E\sqrt{m^2+|u|^2}.$$
This also works at $m=0$. Choosing $u=p$ proves the mass inequality.
`in_shell` extracts the bounds used by the cutoff proof. Separately,
taking $u=(p-q)/2$ and $-u$ for the two states yields the full
three-dimensional estimate in `transfer_bound`,
$$E_p+E_q\ge 2\sqrt{m^2+|p-q|^2/4}.$$

## Smearing and support

Let $P$ be the full momentum space and $L:P\to\mathbb R^8$ a continuous
linear projection onto the two adjacent gaps. The proof also works for
general continuous linear maps. Let $W$ be a tempered distribution on
$P$ carried by $A$, meaning that it annihilates tests vanishing on a
neighborhood of every point of $A$. Both four-momenta of $Lz$ must
belong to the sector for $z\in A$.

Let $Y$ be a compact parameter space with a finite Borel measure $\mu$.
Assume $y\mapsto H_y$ is continuous into Schwartz space on $P$.
It contains the internal gap factors, fixed damping, cutoffs and any
complex smearing weights. Define
$$U(f)=\int_Y W\big(H_y\,(f\circ L)\big)\,d\mu(y).$$

The pullback alone can be constant along unbounded fibers.
`pull_bound` controls its derivatives through order $N$ by the maximum
of the unweighted seminorms of $f$ through order $N$, times
$i!\,\|L\|^i$ at order $i$. Compactness bounds every weighted seminorm
of $H_y$ uniformly in $y$. The product rule and continuity of $W$ then
give a constant $B$ and finite $N$ such that
$$|W(H_y\,(f\circ L))|\le B\max_{i\le N}p_{0,i}(f).$$
The scalar integrand is continuous in $y$. Integrating the bound proves
continuity of $U$. If $f$ vanishes near the two-particle spectral set,
the product vanishes near every point of $A$. This proves the support
claim without requiring the image $L(A)$ to be closed.

## Time shift and Fourier sign

For the spatial differences $x_L-x$ and $x-x_R$, the phase contains
$x\cdot(p_R-p_L)$. Accordingly `Adjacent.factor` takes the right
momentum first. The coefficient of each energy at $s=4$ is
$2+\tau_L+t$ or $2+\tau_R-t$, both greater than one when
$\tau_L,\tau_R>0$ and $|t|<1$. The exact identity in `Adjacent.split` is
$$B_{s,x}=B_{4,0}\,e^{-(s-4)(E_L+E_R)/2+i(p_R-p_L)\cdot x}.$$

`Full.of_ordered` uses this identity when the residual test agrees
locally with the internal factors times $B_{4,0}$. `Full.contract`
compares the full Laplace test with the lifted canonical plane-wave test
near $A$ and identifies their scalar integrals. The full momentum and
smearing spaces can vary with the word and component.

## Scope

A field-theoretic application still has to construct the centered
distribution and prove its support, supply the boost property and
ordered Laplace formula, and specify the smearing geometry.
[Intervals.lean](INTERVALS.md) constructs the continuous residual
family $H_y$ for compactly parametrized ordered words with finitely
many internal gaps. The theorem retains
$D>0$, the reflected and Ward data, and the availability of words
arbitrarily close to the edge. See [spectrum check](spectrum-check.txt)
and [reduction check](reduction-check.txt).
