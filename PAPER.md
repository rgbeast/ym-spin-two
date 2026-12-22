# A sharp mass bound from the spin-two spectrum of the stress tensor

**Grigory I. Rubtsov** · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

[Reader’s guide](guide.pdf) · [Full paper](proof.pdf) · [Guide source](submission/guide.md) · [Paper source](submission/proof.md)

**Reading order.** For a short introduction, read pages 1–4 of the
guide. Use the table on page 1 to find the measurement that fits the
available data. Page 11 explains the single-point test and the finite-time
upper bound. Pages 13 and 14 describe the Yang–Mills application and the
limits of the formal proof. The full mathematical arguments are in the paper.

For the four-dimensional Wightman theories in Section 1, including the
integrated translation Ward identity, a timelike spin-two stress threshold
$D>0$ forces the reduced Hamiltonian spectrum to lie in $[D/2,\infty)$.
A free massive scalar saturates the bound. A single reflected stress-curl
correlator measures the exact edge. Corollary 7 also uses an undifferentiated
spatial shear with a normalized momentum limit. Corollary 8 extracts
the same edge from one signed weight on a fixed cube. Corollary 9
identifies the sharp resolution scale for unweighted cubes.
Corollaries 10 and 11 give position-space tests with error bounds.
In particular two fixed spatial positions, sampled on short time
windows, suffice. Corollary 12 gives a single-point test using the
difference of 15 times the connected shear autocorrelation and
the connected energy-density autocorrelation. Proposition 1b derives the Euclidean flux from
a local charge implementing time translations.
Theorem 1a proves that a countable family of lower flux bounds
at arbitrarily large separations suffices.

**Status.** This is a conditional step toward [YM-E5](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E5/) for $SU(2)$ and
[YM-E11](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E11/) for other compact simple groups. Sections 1.1 and 1.2 of the
paper compare the proofs and locate the remaining physical estimate.
Lean checks the gap implication from explicit spectral, Euclidean and
Ward data. The construction of those inputs from Wightman theory
with the Ward hypothesis is a written argument awaiting formalization
(Section 11).

We address [Conjecture 3 in #693](https://github.com/OpenRSI-Foundation/physics-commons/issues/693) with the
[tensor reflection convention in #2714](https://github.com/OpenRSI-Foundation/physics-commons/issues/2714).
[Ragin, #4925](https://github.com/OpenRSI-Foundation/physics-commons/issues/4925) has also proposed the sharp coefficient.
The proofs use different analyticity arguments. The
[companion to #5096](https://github.com/rgbeast/ym-e10/blob/ec5668bc8151bb25fd819328c6562914b4fa2aa6/phase.pdf) treats a real-time charge and a
$T_{01}$ reading. Here the exact spin-two measurement cancels scalar
weight, using the [standard timelike decomposition](https://arxiv.org/pdf/2012.08538#page=21).
For [PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141) one still needs a physically identified phase
and a positive spin-two threshold in that phase.

This archive contains the paper, its reader’s guide, figures and checks.
The full `PC-141-Lean.zip`
contains the Lean sources, hypothesis dictionary, tests and reports.

## Reproduction

Use Python 3 with SymPy for fourteen algebra checks. To rebuild both English
PDFs, use Pandoc, TeX Live with pdfLaTeX, TikZ and standalone, and Poppler.
Run these commands from this directory.

```sh
export TMPDIR="$PWD"
python3 checks.py
bash submission/build.sh
```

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

The [symbolic checks](checks.py) test the projector, tensor and scalar
identities. The proofs of the analysis and field theory are in the paper.
This AI-assisted manuscript awaits expert review.
