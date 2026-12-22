# Real-axis estimates for PC-141

> This note describes an intermediate theorem. For the assumptions and
> conclusions of the complete result see [THEOREM.md](THEOREM.md) and the
> [module guide](LEAN.md).

[Ward.lean](Ward.lean) proves `SpinGap.Operator.ward_gap`. It uses the
[reflected representation](SLAB.md) and the same family of words approaching
the gap. The two real-axis estimates in `Rates` follow from the inputs below.

## Zero momentum

`WardData` assumes a finite nonnegative measure supported at nonnegative
energies, positive mass in $(0,b+η)$ for every $η>0$, and the eventual identity

$$G_s(0)=(2i/κ)\int E e^{-sE}\,dμ(E),\qquad κ\ne0.$$

For $s\ge1$ the integrand lies between zero and one almost everywhere.
For $u=b+ε/2$, the localized first moment $c=\int_{(0,u)}E\,dμ$ is finite
and strictly positive. Hence $|G_s(0)|\ge |2i/κ|c e^{-su}$.
Taking $s\ge-2\log(|2i/κ|c)/ε$ gives the lower estimate in `Rates.origin`.
The open interval excludes any vacuum atom. The proof also covers $b=0$
when positive energies accumulate at zero. Only the lower estimate is used.

## Nonzero and zero momentum on compact sets

Write $R(q)=\sqrt{m^2+q^2/4}$. For $e,f\ge0$ with
$e^2\ge m^2+p^2$ and $f^2\ge m^2+r^2$, `pair_energy` proves
$(e+f)/2\ge R(p-r)$ using
$(m^2+p^2)(m^2+r^2)-(m^2-pr)^2=m^2(p+r)^2$.
The lemma `transfer_error` bounds $R(q)-R(p-r)$ by $|q-(p-r)|/2$.

The remaining smearing hypothesis `WindowBound` assumes that for each compact
set and each $η>0$ there are uniform $C\ge0,n\in\mathbb N$ such that eventually
$|G_s(q)|\le C s^n e^{s(η-d)}$ for every lower bound $d$ on the mean energy
of all such pairs with $|q-(p-r)|\le η$. Choosing $η=ε/3$ allows
$d=R(q)-ε/6$. Absorbing the polynomial into $e^{sε/3}$ proves `Rates.axis`.

This last input still contains the analytic difficulty of smearing. In fact
the original compact real-axis estimate implies it by taking the exact pair
$p=q/2,r=-q/2,e=f=R(q)$, so $d\le R(q)$. The [Moment module](MOMENT.md) now proves cancellation and derives this input from two estimates on a fixed average. The [support](SUPPORT.md) and [cutoff](CUTOFF.md) arguments supply the distribution estimate. [Windows.lean](Windows.lean) and [Total.lean](Total.lean) give the open spectral windows and the near-edge selection. The compact Ward input is described in [THEOREM.md](THEOREM.md).

See the [compiler output](ward-check.txt) for the eight axiom checks.
