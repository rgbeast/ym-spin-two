# From pointwise tests to spatial smearing

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Exchange.lean](Exchange.lean) proves the interchange needed before
[Fourier inversion](PAIRING.md). Write $G(x)$ for a Schwartz test on the
two four-momenta. Assume $G$ is continuous into Schwartz space and
$x\mapsto p_{k,j}(G(x))$ is integrable for every Schwartz seminorm.
For every tempered distribution $W$, the theorem
`SpinGap.Exchange.interchange` gives

$$
 F(z)=\int G(x)(z)\,dx,\qquad W(F)=\int W(G(x))\,dx.
$$

1. `SummableTests.jets` differentiates the first integral at each order.
   The next derivative is bounded uniformly in momentum by the corresponding
   unweighted seminorm. The weighted estimates then give `SummableTests.test`.
2. Continuity bounds $|W(f)|$ by $C p(f)$ for a finite maximum $p$ of
   seminorms. For this $p$, `approx` constructs simple functions $S_n$ with
   $\int p(G-S_n)\to0$. Replacing a sample by zero whenever its error exceeds
   $p(G(x))$ gives an integrable majorant.
3. `total_map` proves interchange for the finite sums. The weighted derivative
   estimates in `seminorm_error` bound $p(F-\mathrm{total}(S_n))$ by
   $\int p(G-S_n)$. The discrepancy between the two sides of the claimed
   identity is at most twice this integral times $C$.

## Application and scope

`PointSpectrum` includes the kernel data and one supported tempered
distribution $W$. For every sufficiently large $s$ it assumes a continuous
family $A_s(x)$ with each seminorm bounded by $C(1+\|x\|^n)$ and
$W(A_s(x))=a_s(x)$. Near each spectral point, on a neighborhood common
to all $x$, the family must agree with

$$
 e^{-(s-4)\bar E(z)} e^{i k(z)\cdot x}.
$$

The growth constants can depend on $s$ and the seminorm.
`Family.summable` uses the Schwartz weight $h(x/(2\pi))$ to obtain the
integrability assumptions. Applying interchange to this weighted family
proves `PointSpectrum.toWeak`. With the reflected and Ward inputs for words
arbitrarily close to the edge, `SpinGap.Operator.exchange_gap` then yields
$D/2\le m$ via `weak_gap` and the existing analytic argument.

[Waves and components](WAVES.md) now supply the continuous family,
polynomial estimates and spatial factors from supported component
distributions with the stated pointwise representation. The physical
hypotheses remain external. See the [Lean output](exchange-check.txt).
