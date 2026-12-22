# PC-141 work log, 21–22 December 2026 (UTC)

This dated record describes intermediate versions. For the current result see [the paper](proof.pdf), the [formal assumptions](THEOREM.md) and the [reproduction guide](LEAN.md).

## Initial analytic development, 21 December

19:24–19:26. Web fetch failed, then curl -fsSL retrieved join.txt, data/commons_founding.json and data/commons_contributions.json from OpenRSI. Filtered with Python json by no=141 and problem=PC-141. GitHub search API for repo:OpenRSI-Foundation/physics-commons "PC-141" (per_page=100) returned 39 hits including unrelated numbers. Read #2714 review and downloaded pinned #693 continuum criterion and #1760 README via raw GitHub. Checked Clay PDF with pdftotext and Clay status page. Expert assessment only.
Initial idea of tilting planes loses separation. Instead retain the spectral representation along one spatial axis beyond the strip by integrating the transverse coordinates in a Hilbert space pairing. Target #693 Conjecture 3 via the slit plane and sinh map.

19:25–19:27. Read Hollenbeck Lemmas 1–10 and scope, checked issue #693 comments via GitHub API. Web search for “spin-two” Hollenbeck mass gap stress tensor conjecture 3 PC-141 slit yielded no relevant hit. This is not an exhaustive priority search. Direct transverse integration of a uniform resolvent bound diverges. Cut transverse coordinates at s² instead, keeping O(1+s^6) bounds on compacts and superexponential real-axis accuracy. With q=D sinh w, replaced a prospective Poisson integral by an explicit harmonic comparator. The gain is 2(D/2-m)r/(πh). Rechecked that rectangle height is chosen after width, and s tends to infinity before removing the barrier.

19:27–19:28. Corrected the sign of the free-field Ward check (endpoint derivative is minus insertion derivative). Added K012 observable using the rest-frame spin-two projector. Built proof.pdf with the README command, inspected with pdfinfo and pdftotext -layout (4 pages). Ran python3 checks.py successfully for squared comparison, harmonicity, boundary values, circle factor and Laplace moments. These are algebra checks only. Prepared issue.md locally with consent left open. No public posting.

19:33–19:37 UTC. Lean formalization started. No default elan compiler. Used the installed Lean 4.12.0 binary, copied the matching Mathlib cache into the project and retrieved 212 missing cache files for Complex.AbsMax and Trigonometric.Deriv. Stopped a duplicate probe under memory pressure. Tested declarations incrementally. Replaced the circle limit with a second weighted maximum modulus estimate on a square. The alternative barrier (w-ih)sinh w controls the vertical edges by retaining their cosine factor.

19:38–19:41 UTC. Verified rectangle geometry, bounds on the two weights, finite-scale improvement, slit-plane substitution and exponential error transfer. Corrected local-definition simplification and complex extensionality syntax. Ran lean -o .tools/SpinGap.olean SpinGap.lean in a fresh process. All three printed theorems use propext, Classical.choice and Quot.sound only. See lean-check.txt. The Wightman and resolvent inputs remain assumptions.

19:43 UTC. Lake built the identical SpinGap.lean successfully using a local path manifest for the installed Mathlib and dependencies. The optional ProofWidgets cloud fetch was unavailable for this path dependency and the source build succeeded. See lake-check.txt. The distributable lakefile specifies the Git tag v4.12.0. A fresh network installation was not tested.

19:55–20:03 UTC. Added the contributor line supplied by the user. Added Continuation.lean. Retrieved cached dependencies for continuous maps, Banach algebra exponentials and improper integrals. Used signed inverse energy to compactify the spectral parameter. Proved the two rescaled complex Laplace moments by primitives and the cutoff bound by integrable polynomial majorization in the product sup norm. Fixed typeclass inference for volume by specifying product Lebesgue measure. Switched from an assumed bound on the integrated functional to a local bound on each transverse slice. Proved Fubini matching, local holomorphy and compact growth with exponent 4+max(n,2).

20:09–20:10 UTC. Copied exact sources to the local path-manifest build. Ran LEAN_NUM_THREADS=2 lake build and lake env lean Continuation.lean. Both passed. The optional ProofWidgets release warning reflects local path resolution. See lake-check.txt and continuation-check.txt. SPECTRAL.md gives the real-axis spectral input and the written bridge to section 1. No publication or authorship consent inferred.

20:11–20:18 UTC. The local Mathlib Spectrum module provides finite-dimensional diagonalization. Used continuous functional calculus on bounded self-adjoint inverse energy instead. Fetched cache for CStarAlgebra/ContinuousFunctionalCalculus/Instances and InnerProductSpace/Adjoint. Derived both vector moments by differentiating the bounded inverse applied to the heat orbit. First obtained the formulas assuming integrability and limits, then proved them from exponential decay. Proved the coefficient bounds, continuity, assembly of Modes.Lines, the resulting operator_gap and a chart constructor from the norm bound. Lake built Operator.lean in the local dependency project. OPERATOR.md documents the decomposition that remains an assumption.

20:19 UTC. Independent lake env lean Operator.lean passed with five standard axiom lists. Verified source identity against the local build and checked archive integrity.

20:35–20:42 UTC. Slab.lean constructs a bounded functional on the central interval using a continuous bilinear map. A direct multiplication instance failed, so the map was built using LinearMap.mk₂ and mkContinuous₂. Proved the signed translation, ray integral and Fubini identities. Derived spatial integrability and the split. Used a reflected norm inequality to allow spectral projection. Combined six directions to get uniform decay. Lake built all four modules with the local dependency manifest. Separate lake env lean Slab.lean checked eight axiom lists. The rotated insertion and reflection inequality are still hypotheses. See SLAB.md.

20:48 UTC. Ward.lean derives the origin lower bound by localizing the first moment to positive energies. Proved the pair-energy inequality and controlled momentum uncertainty. The uniform window assumption retains the strength of the compact axis bound. See WARD.md. All five modules built with the cached dependencies. Separate Lean check verified eight axiom lists.

20:53 UTC. Moment.lean proves dyadic polynomial cancellation and derives the compact axis rate from a Taylor remainder bound and a distribution estimate for one normalized smoothing kernel. The new entry point is SpinGap.Operator.smearing_gap. Six modules built with cached dependencies. Separate Lean check verified eight axiom lists.

21:16 UTC. Taylor.lean proves the uniform Taylor remainder estimate for every real momentum and positive radius from local growth and exponential decay. Operator.average_gap now assumes only the distribution bound in the smoothing step, alongside the kernel conditions. Seven modules built using cached dependencies. Separate Lean run checked nine axiom lists.

21:20 UTC. Support.lean derives the spectral average estimate from a localized finite-order representation. Fixed tube widths allow losses in energy and transfer to be tracked separately. The representation itself remains an input. Eight modules built with cached dependencies. Separate Lean check verified nine axiom lists.

21:27 UTC. Schwartz.lean obtains finite order from Mathlib's Schwartz topology. Constructed the localized functional by projecting the graph of the derivative identities and proving independence of the lift. Derived the momentum weight from proximity to the future cones. Lake refreshed local dependencies during cache retrieval and fetched an incompatible ProofWidgets binary. Restored the Lean 4.12.0 cache and linked the local package directory in the test project. All nine modules built. Separate Lean check verified seven axiom lists.

22:30 UTC. Cutoff.lean constructs a normalized convolution cutoff, bounds all derivatives, proves local equality, and builds a Schwartz test from the uncut profile estimates. The new direct proof uses finite_order and heat_weight. It still assumes profile estimates and the distribution pairing. Ten modules built using cached dependencies. Separate Lean check verified twelve axiom lists.

22:43 UTC. Profile.lean constructs the heat factor and scaled kernel, proves derivative bounds and transfers the width-one pairing to all required widths using spectral support. The support and Fourier pairing are assumptions. Eleven modules built with cached dependencies. Separate Lean run checked twelve axiom lists.

22:52 UTC. Pairing.lean proves the Fourier averaging identity from a weak spatial representation. Checked both phases, Haar scaling and Schwartz inversion. Deriving the weak representation of the combined amplitude from the component fields is still open. Twelve modules built with cached dependencies. Separate Lean run checked ten axiom lists.

## Further reductions, 22 December

2026-12-22 04:56 UTC. Exchange.lean proves interchange of a tempered distribution and spatial integration under integrable Schwartz seminorms and derives the weak representation from pointwise tests. The component fields and the construction of the test family remain open. Thirteen modules built with cached dependencies. Separate Lean run checked nine axiom lists.

2026-12-22 06:06 UTC. Components.lean derives the spatial factors by distributional differentiation. Waves.lean constructs the damped plane-wave tests, proves Schwartz continuity and polynomial growth, and supplies the extensions to component_gap. The physical component representations, reflection, Ward and near-edge hypotheses remain inputs. Fifteen modules built using cached dependencies. Separate checks verified 22 axiom lists.

2026-12-22 07:22 UTC. Spectrum.lean proves the mass and transfer bounds from boost covariance and an energy floor. Reduction.lean proves the ordered phase identity and the contraction of a full centered momentum distribution to two adjacent gaps. The ordered Laplace representation, spectral data, continuous residual family, reflection, Ward and near-edge inputs remain external. Seventeen modules built with cached dependencies. Separate checks verified 19 axiom lists.

2026-12-22 07:54 UTC. Residual.lean proves weighted difference estimates for damped exponentials and continuity into Schwartz space. Intervals.lean constructs the residual and full tests for finitely many internal gaps and connects the ordered Laplace input to reduction_gap. The physical identity and spectral, reflection, Ward and near-edge inputs remain external. Nineteen modules built with cached dependencies. Separate checks verified 22 axiom lists.

2026-12-22 09:54 UTC. Vacuum.lean proves the two-projection expansion, the intersection of supports from compact tests and the passage from four Laplace matrix elements to the centered representation. Single-gap spectral support, the four Laplace identities and the other physical hypotheses remain inputs. Twenty modules built with cached dependencies. The check files for Residual, Intervals and Vacuum are extracts of the Lake build log.

## Independent theorem, 22 December

12:31–13:01. Reorganized the problem around the sharp coefficient question in #693. Compared the assumptions in the companion to #5096 with the Euclidean flux identity. Derived the compact antisymmetric superpotential and checked its tensor algebra before sending any boundary to infinity.

13:01–13:51. Developed a joint spectral representation, the selection of a word in a positive-energy window, spatial reflections and spacetime cutoff limits, null-cone cancellation, the finite stress mass measure and its true edge. Added one-component tests, the sharp analytic example and the free two-particle computation. Tests used a local cache during development.

13:51–14:14. Replaced intermediate support assumptions with translation matrix elements on dense sets of product tests. Passed from classical local stress data and one separator to the weak Ward identities. Constructed the Hamiltonian by its graph and checked its domain, adjoint, derivative and reduced spectral inverse. Added external use tests and a replay of local proof terms on a new Lean environment.

14:14–14:28. Prepared the standalone manuscript, including the assumptions, tensor and shell decomposition, field-theoretic input, proof of the free Ward sign and the diagram of the two rectangles. Resolved Mathlib v4.12.0 by its Git revision and fetched artifacts for the exact imported modules using the upstream cache. A partial build stopped after 43 modules and was resumed. Earlier checks used path dependencies.

14:28–14:37. Added the diagonal Källén–Lehmann law, computed the exact four-momentum weight of the 012 detector and proved equivalence of null sets for the conventional coefficient and the finite mass representative. Checked the projector contraction independently with SymPy. The initial replay list included a module still in development. Rebuilt with the complete target list and ran `python3 verification/audit.py --cache --record` successfully on the pinned project. All 48 modules, 355 axiom reports, five external uses, kernel replay of 2,904 declarations and seven symbolic checks passed.

14:37–14:43. Wrote the formal data dictionary, distinguished intermediate results from final inputs, and produced the five-page Russian account alongside the English proof. Inspected the diagrams, formula layout and extracted text of the PDFs. The issue remains a local draft. No external submission, credit consent or private session export is included.

14:44–14:48. Built preliminary archives. A test of the small archive succeeded. A clean Lean build was interrupted during the library build. While checking other recent submissions I located Ragin's #4925 and its cited manuscript. Both proofs use the compact identity. The proof developed here on 21 December already used transverse truncation and two complex comparisons. Added the overlapping result and the difference of methods to the manuscript and the local draft. No priority claim is made.

14:48–15:21. Checked the shear weights, absence of a vacuum term and continuity at zero spatial momentum with possible massless scalar weight. Proved the signed fixed-cube test, the resolution criterion for shrinking windows and the lower estimate in the presence of scalar weight. Replayed the resulting 52-module library.

15:21–15:41. Passed to the bounded transfer operator and proved the spectral half-line including its bottom by boosting arbitrarily narrow energy windows. Added the analytic continuation argument for totality on the ordered section and the countable local sampling theorem.

15:42–16:00. Replaced exact responses in the general theorem by lower bounds at arbitrarily late times, separately for each word. Identified the zero-energy projection from invariant vectors and gave the boost test in terms of vector measures. Proved the double reflection formula using scalar kernels and commuting reflections. Combined these data in `LocalCriterion.lean`.

15:54–16:05. Compared the local commutator in the November data with the Euclidean flux and established the forward implication in Proposition 1b. Formalized the horizontal and vertical estimates and the passage from the weak jump. Replayed 3,537 declarations for 59 modules, with 473 axiom reports, 12 external statements and 10 symbolic checks.

16:03–16:24. Replaced the momentum window by signed differences and interval averages of data restricted to a spatial cube. The proof includes an explicit fourth moment estimate and a time-independent uniform error bound. Fixed the external test binder and checked 63 modules, 3,678 declarations, 506 axiom reports, 14 applications and 12 symbolic checks.

16:20–16:34. Using rotations of the pair of shear components in the Euclidean 01-plane, reduced the measurement to two fixed spatial positions. Derived the radial differential identity and removed the derivatives by taking a second finite difference of a primitive. Checked the intermediate-time formula, uniform stability and the direct sparse spectral cut in Lean. The 67-module build, 528 axiom reports, 17 external statements, kernel replay of 3,791 declarations and 13 symbolic checks passed. Added Sections 9.4 and 9.5, expanded the Russian account and started a fresh build from the extracted archive with only the pinned upstream dependencies prebuilt.

16:34–16:57. A fresh build of the unpacked 67-module archive completed with the pinned upstream packages. The independent build gave identical source checksums, external statements and kernel replay output. Rebuilding the paper archive reproduced both PDFs.

16:39–17:22. Generalized the distributional integration lemma. Constructed ordered vectors and proved local totality from momentum distributions by holomorphy on two complex lines and Fourier inversion at fixed damping. Added the single-point subtraction in Corollary 12. The proof uses six orthogonal coordinate changes and applies to both scalar mass shells and a possible null atom. Rebuilt all changed Lean modules on the pinned project.

17:21–17:23. Derived the finite-time correction in (35) by radial integration and log-convexity. Added an independent numerical example evaluating the two connected components and the scaled spin-only integral separately. The example tests the measurement and the associated loss of precision under subtraction. The corrected effective mass decreases to the chosen spin threshold.

17:23–17:25. The pinned Lean 4.12.0 and Mathlib v4.12.0 run passed with 76 modules and 17,556 Lean source lines. The source audit matched all 568 axiom reports. All 20 external applications and 14 independent algebra checks passed. The kernel replay checked 4,094 declarations and the presence of 31 public statements. Its dependency closure contained only propext, Classical.choice and Quot.sound as axioms. The exclusions for generated unsafe and partial declarations have no entries in that closure. Inspected the paper and Russian account, including the scope of (35).

## Manuscript and submission revision, 22 December 2026 UTC

19:38–19:53. Checked the filing instructions, solution form and roadmap dated 19 December. Compared #693, #2714, #4925 and #5096, including the pinned manuscripts and the role of the compact Ward identity. Traced the timelike spectral projectors to Karateev, equations (3.49)–(3.51). Expanded Sections 1.1, 1.2, 10 and 11 of the paper, Sections 12–14 of the Russian account and the draft submission. Identified the conditional application to YM-E5 and YM-E11 and distinguished the trace question YM-E2 and phase transfer YM-E10. Documented the outstanding formalization from Wightman fields with a separate Ward hypothesis.

In a separate extracted project I compiled Theorem1 again with the 75 unchanged pinned prerequisites and ran `verification/audit.py`. The module binary and all three reports matched the pinned build. Both revised PDFs built successfully. The two PDFs and the issue draft share 27 distinct external links, including the contributor identifier. No submission or consent was sent.

19:53–19:56. Rebuilt the intermediate archives and reproduced their PDFs and checksums from extracted copies. Compared the nonzero three-dimensional spectral weight in Yu's Theorem 4 (#4794) and the fixed-spacing Wilson estimate in Chen's #1760 with the four-dimensional continuum threshold needed here. The paper and draft now share 29 external links. Set the paper language to English in the PDF metadata and checked both figure labels. The two review archives now contain only English materials. The separate local translation and its build files are excluded. Earlier log entries about a second PDF refer to development copies.

## English reader’s guide, 22 December 2026 UTC

19:58–20:07. Adapted the local explanatory account into an English reader’s guide for both archives. Preserved its 14 sections, two diagrams and all 42 displayed formulas. Added a measurement index, a short argument relating a Laplace decay rate to a spectral edge, an explicit display of the local error bound and a worked example from `submission/point_example.py`. The paper, guide and submission draft use the same 29 external URLs. Checked the page destinations, fonts, formulas, references and English metadata. The full paper is byte-identical to the earlier English release. The formal sources and proof reports are unchanged.

## Review files, 22 December 2026 UTC

20:11–20:13. Checked the current solution form against the earlier submission format. Separated the issue draft and its four unmarked checkboxes from the review files so that the Materials field can refer to a specific commit. The full archive now unpacks directly into the repository layout. The official review method for PC-141 is expert review. The file check_output.txt makes that distinction explicit.
