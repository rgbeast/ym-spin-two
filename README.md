# A sharp mass bound from the spin-two spectrum of the stress tensor

**Grigory I. Rubtsov** · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

[Reader’s guide](guide.pdf) · [Full paper](proof.pdf) · [Paper source](submission/proof.md) · [Formal hypotheses](THEOREM.md) · [Lean verification](LEAN.md)

**Start here.** The [14-page guide](guide.pdf) explains the proof one
step per page. Pages 2–4 show how the Ward identity leads to the sharp
factor $1/2$. Page 11 gives the two-component measurement and a numerical
example. Pages 13–14 locate the result on the roadmap and describe the
remaining work in Lean. The [guide source](submission/guide.md) includes cross-references
to the full proofs.

**Status.** This is a conditional step toward [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/) for $SU(2)$ and
[YM-E11](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E11/) for other compact simple groups. Sections 1.1 and 1.2 of the
paper compare the proofs and locate the remaining physical estimate.
Lean checks the gap implication from explicit spectral, Euclidean and
Ward data. The construction of those inputs from Wightman theory
with the Ward hypothesis is a written argument awaiting formalization
(Section 11).

## The theorem

Consider a four-dimensional Wightman theory of finitely many Hermitian bosonic
tensor fields with a unique translation-invariant vacuum, a conserved symmetric
stress tensor and the compact translation Ward identity in equation (1) of
the paper. If the **timelike spin-two** stress measure has no weight at
masses in $(0,D)$, with $D>0$, then

$$
 \operatorname{spec}(H|_{\Omega^\perp})\subset [D/2,\infty).
$$

In a theory with excitations the exact spin-two mass edge $D_*=\Delta_2$ and the
Hamiltonian edge $m$ satisfy $m\le D_*\le 2m$, even at $m=0$. The free
massive scalar gives $D_*=2m$. There is no scalar-channel gap hypothesis.
Neither edge needs to be an eigenvalue. The full reduced Hamiltonian
spectrum is $[m,\infty)$, and $\|e^{-tH}-P_\Omega\|=e^{-tm}$.

**Theorem 1a** weakens the Ward input. In any open patch of ordered
configurations for each component list, choose countably many normalized
nonnegative tests with arbitrarily small supports near every point.
For each resulting word it suffices that the magnitude of the compact
flux be at least $e^{-\epsilon s}Q_F(s)$ at arbitrarily large times for
every $\epsilon>0$. The times may depend on the word. The Lean statement
`Theory.local_gap` starts from real-time cyclicity and the analytic
boundary data spelled out in the [hypothesis dictionary](THEOREM.md).
`Theory.momentum_gap` constructs the same local family directly from
cyclic momentum distributions supported on a product of forward cones.
It proves the necessary holomorphy and Fourier uniqueness at fixed
positive damping.

For $a>0$ write $\Phi_a=e^{-aH}K_{012}(0)\Omega$, where
$K_{012}=\partial_0T_{12}-\partial_1T_{02}$. Then

$$
 D_*=-\lim_{t\to\infty}t^{-1}\log\langle\Phi_a,e^{-tH}\Phi_a\rangle .
$$

A bound $C e^{-Dt}$ on this single reflected correlator for all sufficiently
large $t$ thus implies a gap of at least $D/2$. The damping shifts the
Euclidean separation by $2a$. The correlator uses the reflected adjoint.

There is also a test with **no derivatives**. The same exponential bound
on a heat-damped $T_{12}$ at one spatial point implies $m\ge D/2$.
For an exact measurement of $D_*$ with $T_{12}$, take the normalized
zero-spatial-momentum limit first and the large-time limit second.
Corollary 7 in Section 9.1 proves this even with scalar weight down to
mass zero. Alternatively, Corollary 8 uses just one signed weight
$2z^2(z^2-x^2)$ on a fixed momentum cube. Its reading is strictly
positive in the nontrivial case. Exchange of two coordinates removes
all scalar and null weight. Corollary 9 gives a sharp resolution scale
$e^{-Dt/8}$ for unweighted cubes when testing the threshold $D$.

**Two components at one point.** An exact test needs just two connected
autocorrelations at zero spatial displacement and the same Euclidean
time separation $u=t+2$. For $t\ge0$ set
$$
 Y(t)=15\,\langle T_{12}(u)T_{12}(0)\rangle_c
           -\langle T_{00}(u)T_{00}(0)\rangle_c.
$$
The scalar channel cancels, including its possible null part.
$Y(t)>0$ in a theory with excitations and $-\log Y(t)/t\to D_*$.
If the absolute error in each input is at most $\epsilon$, a sufficient
test for $m\ge D/2$ is $\widehat Y(t)+16\epsilon\le c e^{-Dt}$
at arbitrarily large common times for fixed $c,D>0$. See Corollary 12,
`Theory.one_point` and `Theory.point_gap`.

The [numerical example](submission/point_example.py) uses scalar mass 1
and spin-two masses 1.6 and 3 in the reweighted shell measures.
Run `python3 submission/point_example.py` with mpmath. It evaluates
both connected components by radial integration and separately computes
the positive integral in the variable $z=(t+2)(E-M)$. At $t=8$ and
step one, the raw effective mass is 1.75703. The upper bound (35)
is 1.61406 for an exact edge of 1.6. At $t=48$ the correction brings
the estimate to 1.60059, but relative input errors can be amplified
by a factor above $10^{10}$ in the subtraction. This illustrates the
accuracy issue for a model spectral measure. It makes no assertion
that the example realizes the field axioms.

**Two fixed positions suffice.** Measure the $T_{12}$ two-point function
at spatial displacements $0$ and $a e_1$ for any $a>0$. Formula (31)
uses three endpoint values and integrals on two short time intervals.
The result is positive and has exact exponential rate $D_*$. Input error
$\epsilon$ on the two paths costs at most $(1+4/a^2)\epsilon$, uniformly
in time. If both the observed reading and the uniform error are bounded
above by $C e^{-Dt}$ on arbitrarily late matched windows, the gap is at
least $D/2$. See Corollary 11 and `Theory.approximate_positions`.
Corollary 10 instead uses one time separation and spatial averages
in a fixed cube.

## How to check the result

1. Read the [statement and proof](submission/proof.md). Sections 2–5 derive the spectral and reflected identities. Sections 6–8 prove the analytic estimate. Sections 9–10 give the measurement and optimality. Section 11 specifies the formalization boundary.
2. Inspect the [Lean statements](Theorem1.lean) and [external examples of use](verification/Contract.lean). The file [THEOREM.md](THEOREM.md) gives the assumptions on the spectral and Euclidean data. The paper constructs these data from the field assumptions using standard Wightman theory.
3. With Lean 4.12.0, Lake, Python 3.11+ and SymPy, run the following from this directory. The pinned dependencies require network access on the first run.

```sh
export TMPDIR="$PWD"
python3 verification/audit.py --cache
```

[LEAN.md](LEAN.md) explains the kernel replay, the distinction between
physical and formal inputs, and how to regenerate the supplied reports.
`python3 checks.py` runs fourteen independent algebraic checks. To rebuild
both the paper and guide PDFs, run `bash submission/build.sh`.

## What this contributes to PC-141

The [paper](proof.pdf) gives an independent proof of the sharp bound in
[Hollenbeck's Conjecture 3](https://github.com/JHollenb/physics-commons-results/blob/1ea97df7f0575841cb8b8a5344927349856627cc/PC-141/continuum-criterion.md) ([#693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693)).
It follows [#2714](https://github.com/OpenRSI-Foundation/physics-commons/issues/2714) on reflection of tensor indices.
[Ragin, #4925](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925) also proposes the coefficient $1/2$
and the compact Ward reduction. His [argument](https://github.com/antonragin-icl/pc141-spin-two/blob/1d1285dbe30526b6bee93f6912ed563a596f30e1/PC141_Spin_Two_v2.tex) uses analytic
discs to constrain the sum of adjacent invariant masses. We use a
transverse cutoff, resolvents and two maximum-modulus comparisons.
We make no priority claim for the coefficient.

[The companion to #5096, Section 10](https://github.com/rgbeast/ym-e10/blob/ec5668bc8151bb25fd819328c6562914b4fa2aa6/phase.pdf) gives a half-edge bound
from a real-time charge and studies $T_{01}$, which can carry scalar
weight. Proposition 1b derives the compact Euclidean identity from that
charge normalization in our setting. The timelike stress decomposition
is standard, see [Karateev, equations (3.49)–(3.51)](https://arxiv.org/pdf/2012.08538#page=21).
Corollary 12 removes the scalar channel with two local measurements.

The [roadmap](https://openrsi.foundation/openrsi-physics/yang-mills/) lists #693 at [YM-E2](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E2/) and discusses it at [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/).
The first concerns a single trace state. Our conclusion is for the full
vacuum complement in one phase. Transfer from a mixed Wilson limit to
this phase is the separate [YM-E10](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E10/) problem studied in [#5096](https://github.com/OpenRSI-Foundation/physics-commons/issues/5096).
For [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/) and [YM-E11](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E11/), one still needs the identified fields in [YM-D15](https://openrsi.foundation/openrsi-physics/yang-mills/YM-D15/)
and a positive spin-two threshold in the same phase. The full
[PC-141 problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141) and its [Clay target](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) remain open.

## Review materials

The [work log](log.md) records how the argument developed. PC-141 uses
expert review and has [no official checking program](check_output.txt).
The [formal statements](Theorem1.lean), [kernel replay](verification/replay.txt)
and [symbolic checks](verification/checks.txt) are available as individual
files. The paper is an AI-assisted manuscript awaiting expert review.

Run `sha256sum -c CONTENTS.sha256` from the unpacked review tree to verify
the supplied files. To build the two downloadable archives locally,
run `python3 verification/package.py` with Python 3.11 or later.
