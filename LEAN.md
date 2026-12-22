# Checking the formal theorem

Read [the public statements](Theorem1.lean) and [the hypothesis dictionary](THEOREM.md)
first. The [paper](submission/proof.md) explains how a Wightman theory with the
integrated translation Ward identity provides the input data. Lean verifies the
implication from those data. **Formalization from the Wightman axioms is
incomplete.** In particular the joint translation representation, the
stress disintegration and the identification of the Euclidean readings
in that same theory still need to be supplied in Lean. The Ward identity
is an additional hypothesis. Sections 11.1–11.3 distinguish the checked
constructions from the field-theory arguments in the paper.

## Reproduce the checks

The package pins [Lean 4.12.0](lean-toolchain) and [Mathlib v4.12.0](lakefile.toml).
The [Lake manifest](lake-manifest.json) fixes the eight Git revisions,
including Mathlib `809c3fb3b5c8f5d7dace56e200b426187516535a`.
Use an installation of this toolchain or an Elan setup that can fetch it.
The driver uses Python 3.11 or newer and SymPy. The supplied reports used
SymPy 1.14.0. The first run needs Git and network access for the packages
and the Mathlib cache. Allow several gigabytes of free space.

From the unpacked project root, on a Unix system, run

```sh
export TMPDIR="$PWD"
sha256sum -c verification/sources.sha256
python3 verification/audit.py --cache
```

The first command after the export compares the formal sources, tests,
configuration and driver with the files that generated the supplied reports.
The second fetches only the upstream artifacts needed for the project and
runs all checks. Once the dependencies are present, omit `--cache`.
The default writes new logs under `.verification-build/` and preserves the
supplied reports. Add `--record` to regenerate the reports and source checksums
after a successful run.

The Lean part can also be exercised directly from a prepared Lake environment.

```sh
export TMPDIR="$PWD"
export LEAN_NUM_THREADS=1
lake build
lake env lean verification/Contract.lean
lake env lean --run verification/Replay.lean *.lean
```

The files under `verification/` are consumers of the package. They do not
supply any of its mathematical premises. [Contract.lean](verification/Contract.lean)
imports just `Theorem1` and checks the external applications below. For example, a vector orthogonal
to the vacuum with nonzero norm suffices for the statement comparing the
two actual spectral edges.

## Verification reports

| Check | Result |
|---|---|
| [Toolchain](verification/toolchain.txt) and [Lake log](lake-check.txt) | 76 project modules, 17,556 lines of Lean in the library. All modules are reachable from `Theorem1`. |
| [Source and output audit](verification/audit.py) | All 568 `#print axioms` commands matched their source lines. No project axiom, placeholder or `native_decide`. Each module has a separate excerpt, for example [Theorem1](theorem1-check.txt). |
| [External statements](verification/contract.txt) | 20 successful applications, including a direct spectral statement from the conventional spin-two coefficient and a formula for the measured rate. |
| [Kernel replay](verification/replay.txt) | 4,094 distinct declarations, including 1,278 definitions and 2,516 theorem declarations. The latter count includes generated auxiliary proofs. |
| [Independent algebra](verification/checks.txt) | 14 SymPy checks of tensor signs, projector weights, the flux, free-field kinematics and the comparison argument. |

[Replay.lean](verification/Replay.lean) imports only Lean in the checker.
It reads the compiled declarations, builds a separate starting environment
from the 28 direct external imports, and invokes `Lean.Environment.replay`.
The resulting kernel environment must contain every submitted declaration.
The replay excludes 425 compiler-generated unsafe or partial declarations.
The checker traverses dependencies of **all** replayed declarations and
rejects any reference to an excluded project declaration. Its accepted
axioms are `propext`, `Classical.choice` and `Quot.sound`. This is a
second check by the same Lean kernel, with upstream dependencies trusted.
It supplies no verification of the physical realization of the premises or
of the official Yang–Mills problem.

## Module guide

The rows follow the proof. The files in each row are ordinary root modules
of the Lake package.

| Part | Modules |
|---|---|
| Stress amplitudes, mass measure and polarization | [Helicity](Helicity.lean), [Diagonal](Diagonal.lean), [SpinMeasure](SpinMeasure.lean), [Channels](Channels.lean), [KallenLehmann](KallenLehmann.lean) |
| Reduced spectrum, open projections, energy laws and two-momentum inequality | [Shells](Shells.lean), [Windows](Windows.lean), [Energy](Energy.lean), [Spectrum](Spectrum.lean), [Total](Total.lean) |
| Translation invariance, cyclicity and local samples | [Covariance](Covariance.lean), [TubeTotal](TubeTotal.lean), [LocalCriterion](LocalCriterion.lean) |
| Continuity, complex lines and inversion at fixed damping | [SchwartzIntegral](SchwartzIntegral.lean), [WeakCauchy](WeakCauchy.lean), [DampedHolomorphy](DampedHolomorphy.lean), [OscillatoryTests](OscillatoryTests.lean), [FourierUniqueness](FourierUniqueness.lean) |
| Ordered words from real momentum data | [ConeWords](ConeWords.lean), [MomentumWords](MomentumWords.lean) |
| Two stress components at a point | [AngularIdentity](AngularIdentity.lean), [PointDifference](PointDifference.lean) |
| Passage from the weak charge jump to the compact Ward identity | [RealCharge](RealCharge.lean) |
| Classical stress, integration by parts, compact Ward identity and cutoff limit | [Smooth](Smooth.lean), [Flux](Flux.lean), [WardCutoff](WardCutoff.lean), [Regular](Regular.lean), [LocalWard](LocalWard.lean), [Surface](Surface.lean) |
| Spatial translations, reflection and local growth | [DoubleReflection](DoubleReflection.lean), [Translations](Translations.lean), [Rotation](Rotation.lean), [Local](Local.lean), [Slab](Slab.lean) |
| One-gap support, vacuum subtraction and reduction of ordered words | [Insertion](Insertion.lean), [Vacuum](Vacuum.lean), [Intervals](Intervals.lean), [Residual](Residual.lean), [Reduction](Reduction.lean) |
| Fourier tests and distributional interchange | [Waves](Waves.lean), [Components](Components.lean), [Exchange](Exchange.lean), [Pairing](Pairing.lean) |
| Smooth localization, finite order and real-axis estimates | [Profile](Profile.lean), [Cutoff](Cutoff.lean), [Schwartz](Schwartz.lean), [Support](Support.lean), [Taylor](Taylor.lean), [Moment](Moment.lean), [Ward](Ward.lean) |
| Resolvent continuation, truncation error and two comparisons | [Operator](Operator.lean), [Continuation](Continuation.lean), [SpinGap](SpinGap.lean) |
| Abstract theory, edges and the one-component criterion | [Universal](Universal.lean), [Edge](Edge.lean), [Rate](Rate.lean), [Detector](Detector.lean) |
| Hamiltonian graph, generator and spectral inverse | [Hamiltonian](Hamiltonian.lean), [Resolvent](Resolvent.lean) |
| Bounded transfer spectrum and exact half-line | [HeatEdge](HeatEdge.lean), [BoostSpectrum](BoostSpectrum.lean) |
| Undifferentiated shear and finite resolution | [Shear](Shear.lean), [Packet](Packet.lean), [ShearSupport](ShearSupport.lean), [FixedShear](FixedShear.lean) |
| Shear in a bounded region, signed differences and errors | [Aperture](Aperture.lean), [BoxProbe](BoxProbe.lean), [SpatialProbe](SpatialProbe.lean), [BoxStability](BoxStability.lean) |
| Two fixed spatial positions and short time windows | [PlanarShear](PlanarShear.lean), [TwoPositions](TwoPositions.lean), [PositionError](PositionError.lean), [PositionRate](PositionRate.lean) |
| Optimality and final statements | [ScalarPair](ScalarPair.lean), [Optimal](Optimal.lean), [Theorem1](Theorem1.lean) |

The shorter technical notes discuss intermediate theorems. Their local
hypotheses are discharged by later modules or identified as inputs in
[THEOREM.md](THEOREM.md). For example, [VACUUM.md](VACUUM.md) describes
the earlier `Operator.vacuum_gap` entry point. The public theorem uses
the scalar four-flag readings of `Universal.lean`. The distributional
support proof in [SUPPORT.md](SUPPORT.md) also includes an alternative
indexed construction. The main proof uses the smooth cutoff.

