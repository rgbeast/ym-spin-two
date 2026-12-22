import SpinMeasure
import KallenLehmann
import Shear
import Packet
import ShearSupport
import FixedShear
import BoxStability
import PositionRate
import ScalarPair
import Optimal
import Detector
import Resolvent
import BoostSpectrum
import LocalCriterion
import RealCharge
import MomentumWords
import PointDifference

/-! Universal spin-two criterion. The hypotheses in Theory and the
spectral realization are independent of the proposed mass threshold.
The probe covariance is used only in the one-correlator corollary. -/
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace
namespace SpinGap
open Diagonal Polarization
noncomputable section

/-- Closed support on the mass axis, including zero as a possible limit
of positive masses. This definition does not require a density. -/
def massSupport (ν : Measure ℝ) :=
  {q : ℝ | ∀ r : ℝ, 0 < r → ν (Ioo (q-r) (q+r)) ≠ 0}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E] {A : Resolution E} {D : ℝ}

namespace Theory
variable (T : Theory A)

omit [CompleteSpace E] [Nontrivial E] in
/-- A physical excitation exists exactly when the closed joint spectrum
on the vacuum complement is nonempty. -/
theorem excited_iff :
    A.states.Nonempty ↔ ∃ u : E, ⟪T.vacuum.Ω,u⟫_ℂ = 0 ∧ u ≠ 0 := by
  constructor
  · rintro ⟨p,hp⟩
    by_contra! h
    have ha : A.Absent univ := by
      intro u
      have hpu : u = T.vacuum.P u := sub_eq_zero.mp (h _ (T.vacuum.orthogonal u))
      filter_upwards [T.unique u] with x hx he _
      rw [← hpu,if_neg he.ne'] at hx
      exact hx
    exact A.outside isOpen_univ ha hp (mem_univ _)
  · rintro ⟨u,hu,hn⟩
    exact Resolution.excited T.unique hu hn

/-- Theorem 1 in the paper. The four conclusions give the lower bound
on the infimum when it exists, the open energy cut, the joint mass shell
bound and the endpoint heat estimate on all vectors orthogonal to Ω. -/
theorem mass_gap (hD : 0 < D) (hσ : A.σ₂ (Ioo 0 D) = 0) :
    (A.states.Nonempty → D / 2 ≤ A.gap) ∧
    A.projections.cut (D / 2) = 0 ∧
    (∀ p ∈ A.states, (D/2)^2 + Spectrum.sq p.2 ≤ p.1^2) ∧
    (∀ u : E, ⟪T.vacuum.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖A.U 0 t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) := by
  have hs := (A.spin_threshold hD.le).mp hσ
  refine ⟨T.gap hD hs,T.no_low_energy hD hs,?_,fun _ hu _ ht => T.decay hD hs hu ht⟩
  let S : Spectrum.Sector (D/2) := ⟨A.states,T.joint_gap hD hs,T.boost⟩
  exact fun _ hp => Spectrum.mass S (half_pos hD).le hp

/-- The same bound on the spectrum of the self-adjoint, possibly
unbounded Hamiltonian. The graph is exactly the domain of the right
generator of the heat semigroup. The inverse norm is a quantitative
statement for the open half-plane to the left of D/2. -/
theorem operator_gap (hD : 0 < D) (hσ : A.σ₂ (Ioo 0 D) = 0) :
    IsSelfAdjoint A.H ∧ A.H.IsClosed ∧ Dense (A.H.domain : Set E) ∧
    (∀ u v : E, (u,v) ∈ A.H.graph ↔
      HasDerivWithinAt (fun t => A.U 0 t u) (-v) (Ici 0) 0) ∧
    (∀ u : E, (u,(0:E)) ∈ A.H.graph ↔ T.vacuum.P u = u) ∧
    (∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ z : ℂ, z.re < D/2 → ∃ R : Operator.Op E,
       ReducedInverse A.H T.vacuum z R ∧ ‖R‖ ≤ (D/2-z.re)⁻¹) := by
  have hg := T.joint_gap hD ((A.spin_threshold hD.le).mp hσ)
  exact ⟨A.selfadjoint_H,A.closed_H,A.dense_H,A.generator_iff,
    fun _ => Resolution.vacuum_H T.unique,fun _ => Resolution.real_spectrum T.unique hg,
    fun z hz => Resolution.inverse_of_separated T.unique hg (sub_pos.mpr hz)
      (Resolution.sep_left _ z)⟩

/-- A direct spin-threshold test using Mathlib's ordinary complex spectrum.
This version includes theories with no non-vacuum states. -/
theorem transfer_gap (hD : 0 < D) (hσ : A.σ₂ (Ioo 0 D) = 0) {t : ℝ} (ht : 0 < t) :
    ‖A.U 0 t - T.vacuum.P‖ ≤ Real.exp (-(D/2*t)) ∧
    (1 : ℂ) ∈ spectrum ℂ (A.U 0 t) ∧
    (∀ z ∈ spectrum ℂ (A.U 0 t), z = 1 ∨
      (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(D/2*t)))) ∧
    ∀ z ∈ spectrum ℂ (A.U 0 t - T.vacuum.P),
      z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(D/2*t)) := by
  have hg := T.joint_gap hD ((A.spin_threshold hD.le).mp hσ)
  have he := Resolution.centered_norm_le T.unique hg ht.le
  refine ⟨he,Resolution.vacuum_mem T.unique _,fun _ => Resolution.heat_spectrum_le T.unique ht.le hg,
    fun _ hz => ?_⟩
  obtain ⟨ha,hb,hc⟩ := Resolution.centered_positive T.unique ht.le hz
  exact ⟨ha,hb,hc.trans he⟩

variable {ρ σ : Measure Profile.Four}

/-- The same theorem with the usual Källén–Lehmann coefficient in
four-momentum instead of the heat-weighted representative on masses.
No boost hypothesis about the spin submeasure is required here. -/
theorem kl_gap (L : KL.Law A ρ σ) (hD : 0 < D)
    (hs : σ {q | 0 < mass2 (KL.lower q) ∧ mass2 (KL.lower q) < D^2} = 0) :
    IsSelfAdjoint A.H ∧ A.projections.cut (D/2) = 0 ∧
    (∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪T.vacuum.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖A.U 0 t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) := by
  have hσ := (L.condition hD).mpr hs
  obtain ⟨_,hp,_,hu⟩ := T.mass_gap hD hσ
  obtain ⟨ha,_,_,_,_,hz,_⟩ := T.operator_gap hD hσ
  exact ⟨ha,hp,hz,hu⟩

/-- Local version with the conventional timelike spin-two measure.
The family can use a countable collection of normalized nonnegative
smearings on each open patch. A lower bound on the compact Ward flux
along word-dependent sequences is sufficient. -/
theorem local_gap (C : LocalData A) (L : KL.Law A ρ σ) (hD : 0 < D)
    (hs : σ {q | 0 < mass2 (KL.lower q) ∧ mass2 (KL.lower q) < D^2} = 0) :
    IsSelfAdjoint A.H ∧ A.projections.cut (D/2) = 0 ∧
    (∀ z ∈ reducedSpectrum A.H C.vacuum, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ t : ℝ, 0 < t → ‖A.U 0 t - C.vacuum.P‖ ≤ Real.exp (-(D/2*t)) ∧
      ∀ z ∈ spectrum ℂ (A.U 0 t), z = 1 ∨
        (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(D/2*t)))) := by
  obtain ⟨ha,hp,hz,_⟩ := C.theory.kl_gap L hD hs
  refine ⟨ha,hp,hz,fun t ht => ?_⟩
  have hu := C.theory.transfer_gap hD ((L.condition hD).mpr hs) ht
  exact ⟨hu.1,hu.2.2.1⟩

/-- A version of the local theorem with real-time inputs given by
momentum distributions. Cone support replaces all analytic hypotheses
used to construct the total family. The stress readings remain inputs. -/
theorem momentum_gap (C : MomentumData A) (L : KL.Law A ρ σ) (hD : 0 < D)
    (hs : σ {q | 0 < mass2 (KL.lower q) ∧ mass2 (KL.lower q) < D^2} = 0) :
    IsSelfAdjoint A.H ∧ A.projections.cut (D/2) = 0 ∧
    (∀ z ∈ reducedSpectrum A.H C.vacuum, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪C.vacuum.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖A.U 0 t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  C.theory.kl_gap L hD hs

/-- Real-time weak charge jump with separated-point conservation.
The jump fixes the Euclidean normalization κ = -1. -/
theorem charge_gap (C : Charge.Data A) (L : KL.Law A ρ σ) (hD : 0 < D)
    (hs : σ {q | 0 < mass2 (KL.lower q) ∧ mass2 (KL.lower q) < D^2} = 0) :
    IsSelfAdjoint A.H ∧ A.projections.cut (D/2) = 0 ∧
    (∀ z ∈ reducedSpectrum A.H C.vacuum, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪C.vacuum.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖A.U 0 t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) :=
  C.localData.theory.kl_gap L hD hs

/-- A reading of one single component is enough given the diagonal
Källén–Lehmann law. Even invariance of its coefficient is optional
for the direct lower bound. -/
theorem kl_direct (L : KL.Law A ρ σ) {a : ℝ} {v : E} (P : KL.Damped A a v)
    (hD : 0 < D) (h : Exponential (A.correlator v) D) :
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re := by
  have hg := T.curl_gap hD (L.curl_floor P hD h)
  exact fun _ => Resolution.real_spectrum T.unique
    (fun p hp => (hg ⟨p,hp⟩).trans (A.gap_le hp))

/-- Undifferentiated T₁₂ at one spatial point gives a sufficient test,
even if a scalar contribution affects its observed rate. -/
theorem shear_point (L : KL.Law A ρ σ) {a : ℝ} {v : E} (V : KL.ShearPoint A a v)
    (hD : 0 < D) (h : Exponential (A.correlator v) D) :
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re := by
  have hg := T.curl_gap hD (L.shear_floor V hD h)
  exact fun _ => Resolution.real_spectrum T.unique
    (fun p hp => (hg ⟨p,hp⟩).trans (A.gap_le hp))

section positions

variable {a b : ℝ} {W : Planar.Matrix} {v : E}

/-- Two fixed spatial positions of the T₁₂ two-point function and a
sparse upper bound. No shell description of the shear is used. -/
theorem positions_gap (P : Probe A b v) (L : W.Law) (ha : 0 < a) (hb : a < 2*b)
    (hw : ∀ t : ℝ, 0 ≤ t → W.reflected (t+2*b) = A.correlator v t)
    (hD : 0 < D) (h : Planar.Sparse ((Planar.paths a W.shear).signal a (2*b)) D) :
    A.projections.cut (D/2) = 0 ∧
    (∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re) ∧
    (∀ u : E, ⟪T.vacuum.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖A.U 0 t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖) := by
  have hh := (Planar.window L ha hb hw).cut (ha.trans hb) h
  have he := (Resolution.exponential_high (A.momentum_meas 0) v D).mpr hh
  obtain ⟨hg,hp,hu⟩ := T.direct_probe hD he P
  exact ⟨hp,fun _ => Resolution.real_spectrum T.unique
    (fun p hp => (hg ⟨p,hp⟩).trans (A.gap_le hp)),hu⟩

/-- The approximate data need only be accurate on the sampled windows.
The error multiplier 1+4/a² is uniform in time. -/
theorem approximate_positions (P : Probe A b v) (L : W.Law) (ha : 0 < a) (hb : a < 2*b)
    (hw : ∀ t : ℝ, 0 ≤ t → W.reflected (t+2*b) = A.correlator v t)
    (hD : 0 < D) {Q : ℝ → Planar.Paths}
    (h : Planar.Observation a (2*b) D Q (Planar.paths a W.shear)) :
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re :=
  (T.positions_gap P L ha hb hw hD (h.sparse L ha hb)).2.1

end positions


variable (hne : A.states.Nonempty)
include T hne

omit [Nontrivial E] in
/-- The edge used in the proof is the exact lower end of the
reduced operator spectrum, even when it is not an eigenvalue. -/
theorem hamiltonian_bottom :
    (A.gap : ℂ) ∈ reducedSpectrum A.H T.vacuum ∧
    IsLeast (Complex.re '' reducedSpectrum A.H T.vacuum) A.gap :=
  ⟨Resolution.bottom_mem T.unique hne, Resolution.spectrum_bottom T.unique hne⟩

theorem mass_cut (hD : 0 ≤ D) : A.σ₂ (Ioo 0 D) = 0 ↔ D ≤ A.spinEdge := by
  rw [A.spin_threshold hD]
  constructor
  · exact fun h => (T.attained hne).2 ⟨hD,h⟩
  · intro h
    filter_upwards [(T.attained hne).1.2] with x hx hs
    exact (pow_le_pow_left hD h 2).trans (hx hs)

/-- The decay exponent of the two-position reading is the exact spin edge. -/
theorem two_positions {W : Planar.Matrix} {v : E} {a b : ℝ}
    (P : Probe A b v) (H : A.SpinBoosts) (L : W.Law) (ha : 0 < a) (hb : a < 2*b)
    (hw : ∀ t : ℝ, 0 ≤ t → W.reflected (t+2*b) = A.correlator v t) (hD : 0 ≤ D) :
    let J := (Planar.paths a W.shear).signal a (2*b)
    (∀ t : ℝ, 0 ≤ t → 0 < J t) ∧
    (Exponential J D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    (Planar.Sparse J D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    Tendsto (fun t => -Real.log (J t) / t) atTop (𝓝 A.spinEdge) := by
  have he := (Planar.window L ha hb hw).sharp (ha.trans hb)
    (T.attained hne).1.1 (T.sharp_probe hne H P)
  exact ⟨fun _ ht => he.pos ht,he.best.trans (T.mass_cut hne hD).symm,
    he.sparse.trans (T.mass_cut hne hD).symm,he.limit⟩


/-- The optimal admissible threshold is the actual bottom of the closed
mass support. The measure need not charge that single point. -/
theorem support_edge : IsLeast (massSupport A.σ₂) A.spinEdge := by
  have he := (T.attained hne).1
  have hl : ∀ᵐ x ∂A.μ, SpinTwo (A.p x) (A.t x) → A.spinEdge ≤ A.mass x := by
    filter_upwards [he.2] with x hx hs
    exact Real.le_sqrt_of_sq_le (hx hs)
  constructor
  · intro r hr hz
    have hb : A.spinEdge < A.spinEdge+r := by linarith
    apply not_le.mpr hb
    apply (T.mass_cut hne (he.1.trans hb.le)).mp
    apply (A.spin_null measurableSet_Ioo).mpr
    filter_upwards [hl,(A.spin_null measurableSet_Ioo).mp hz] with x hx hn hs hm
    exact hn hs ⟨by linarith [hx hs],hm.2⟩
  · intro q hq
    by_contra! h
    apply hq (A.spinEdge-q) (by linarith)
    apply (A.spin_null measurableSet_Ioo).mpr
    filter_upwards [hl] with x hx hs hm
    have hu : A.mass x < q+(A.spinEdge-q) := hm.2
    linarith [hx hs]

theorem spin_nonzero : A.σ₂ ≠ 0 := by
  intro hz
  apply (T.support_edge hne).1 1 zero_lt_one
  rw [hz]
  rfl

theorem two_sided :
    A.σ₂ ≠ 0 ∧ IsLeast (massSupport A.σ₂) A.spinEdge ∧
    A.gap ≤ A.spinEdge ∧ A.spinEdge ≤ 2 * A.gap ∧ (0 < A.gap ↔ 0 < A.spinEdge) :=
  ⟨T.spin_nonzero hne,T.support_edge hne,(T.edges hne).1,(T.edges hne).2,T.gap_iff hne⟩

/-- Both energy spectra and the exact exponential norm. Lorentz boosts
fill the whole energy half-line, including when the mass law is discrete. -/
theorem full_spectra {t : ℝ} (ht : 0 < t) :
    reducedSpectrum A.H T.vacuum = {z : ℂ | z.im = 0 ∧ A.gap ≤ z.re} ∧
    ‖A.U 0 t - T.vacuum.P‖ = Real.exp (-(A.gap*t)) ∧
    spectrum ℂ (A.U 0 t - T.vacuum.P) =
      {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(A.gap*t))} ∧
    spectrum ℂ (A.U 0 t) =
      insert 1 {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(A.gap*t))} :=
  ⟨Resolution.reduced_ray T.unique T.boost hne,Resolution.centered_norm T.unique hne ht.le,
    Resolution.centered_interval T.unique T.boost hne ht,
    Resolution.heat_interval_full T.unique T.boost hne ht⟩

/-- A spectral gap of the stress measure is equivalent to a strict
operator-norm contraction at a single positive time. -/
theorem contraction_iff {t : ℝ} (ht : 0 < t) :
    ‖A.U 0 t - T.vacuum.P‖ < 1 ↔ 0 < A.spinEdge := by
  rw [(T.full_spectra hne ht).2.1,Real.exp_lt_one_iff,neg_lt_zero,
      mul_pos_iff_of_pos_right ht,T.gap_iff hne]

/-- Theorem 1 with one heat-damped 012 probe as the only measured input.
The constant in the initial estimate can depend on the probe. -/
theorem one_component (hc : A.SpinBoosts) {a : ℝ} {v : E} (P : Probe A a v)
    (hD : 0 < D) :
    (Exponential (A.correlator v) D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    (A.law v (Iio D) = 0 ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    (Exponential (A.correlator v) D → D / 2 ≤ A.gap) ∧
    Tendsto (fun t => -Real.log ‖⟪v,A.U 0 t v⟫_ℂ‖ / t) atTop (𝓝 A.spinEdge) := by
  rw [A.spin_threshold hD.le,Resolution.law_zero (A.momentum_meas 0) v D]
  exact ⟨T.probe_iff hne hc P hD.le,P.iff_high (A.momentum_meas 0) hc hD.le,
    T.probe_gap hne hc P,T.probe_limit hne hc P⟩

/-- For the exact rate a boost-invariant spin coefficient suffices.
No vector for a rotated measurement occurs in the statement. -/
theorem kl_exact (L : KL.Law A ρ σ) (hc : KL.Covariant σ) {a : ℝ} {v : E}
    (P : KL.Damped A a v) (hD : 0 ≤ D) :
    (Exponential (A.correlator v) D ↔ σ (KL.mass ⁻¹' Ioo 0 D) = 0) ∧
    (A.law v (Iio D) = 0 ↔ σ (KL.mass ⁻¹' Ioo 0 D) = 0) ∧
    Tendsto (fun t => -Real.log ‖⟪v,A.U 0 t v⟫_ℂ‖ / t) atTop (𝓝 A.spinEdge) := by
  rw [← L.mass_zero measurableSet_Ioo,A.spin_threshold hD,
    Resolution.exponential_high (A.momentum_meas 0), Resolution.law_zero (A.momentum_meas 0)]
  exact ⟨L.threshold hc P hD,L.threshold hc P hD,(L.sharp hc T hne P).limit⟩

/-- For the normalized zero-spatial-momentum T₁₂ density the exact
spin-two rate is recovered even in the presence of a scalar channel.
The momentum limit is always taken first, for each fixed time. -/
theorem shear_rest (L : KL.Law A ρ σ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (S : Shear.ShellLaw σ ν) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (ω : Measure Space3) [IsProbabilityMeasure ω] (hD : 0 ≤ D) :
    (∀ t : ℝ, 0 ≤ t → Tendsto (Shear.average τ ν ω t) (𝓝[>] 0) (𝓝 (Shear.rest ν t))) ∧
    (Exponential (Shear.rest ν) D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    (Exponential (Shear.rest ν) D → D/2 ≤ A.gap) ∧
    Tendsto (fun t => -Real.log (Shear.rest ν t) / t) atTop (𝓝 A.spinEdge) := by
  have h := S.sharp L T hne
  refine ⟨fun _ ht => Shear.average_tendsto τ ω S.positive ht,?_,?_,h.limit⟩
  · rw [h.best,T.mass_cut hne hD]
  · intro hd
    linarith [h.best.mp hd,(T.edges hne).2]

/-- A measured limiting correlator with an exponential bound. There is
no a priori rate or support assumption on either shell measure. -/
theorem shear_gap (L : KL.Law A ρ σ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (S : Shear.ShellLaw σ ν) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (ω : Measure Space3) [IsProbabilityMeasure ω] {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → Tendsto (Shear.average τ ν ω t) (𝓝[>] 0) (𝓝 (g t)))
    (hD : 0 < D) (h : Exponential g D) :
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re := by
  obtain ⟨hl,he,_,_⟩ := T.shear_rest hne L S τ ω hD.le
  have hs : Exponential (Shear.rest ν) D := by
    obtain ⟨c,hc,hc'⟩ := h
    refine ⟨c,hc,?_⟩
    filter_upwards [hc',eventually_ge_atTop (0:ℝ)] with t ht ht'
    rw [tendsto_nhds_unique (hl t ht') (hg t ht')]
    exact ht
  exact (T.operator_gap hD (he.mp hs)).2.2.2.2.2.1

open Shear
section packetMeasurements

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {ω : Measure Space3} [IsProbabilityMeasure ω]

omit [IsFiniteMeasure ν] in
lemma shell_edge (L : KL.Law A ρ σ) (S : ShellLaw σ ν) :
    ν (Ioo 0 A.spinEdge) = 0 ∧ ∀ b : ℝ, A.spinEdge < b → ν (Ioo 0 b) ≠ 0 := by
  have h (d : ℝ) (hd : 0 ≤ d) : ν (Ioo 0 d) = 0 ↔ d ≤ A.spinEdge := by
    rw [← S.mass_zero measurableSet_Ioo,← L.mass_zero measurableSet_Ioo,T.mass_cut hne hd]
  have hp := (T.attained hne).1.1
  exact ⟨(h _ hp).mpr le_rfl,fun b hb hz => (not_le.mpr hb) ((h b (hp.trans hb.le)).mp hz)⟩

omit hne in
/-- The measured upper bound at any shrinking spatial resolution already
forces the half-gap. The size of the packet can decrease arbitrarily slowly. -/
theorem packet_gap (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω)
    {r : ℝ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : Exponential (measured τ ν ω r) D) :
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re := by
  have hg : ∀ p ∈ A.states, D/2 ≤ p.1 := by
    intro p hp
    have he := T.shell_edge ⟨p,hp⟩ L S
    have he' := packet_necessary hw S.positive he.2 hr h
    have hi := (T.edges ⟨p,hp⟩).2
    linarith [A.gap_le hp]
  exact fun _ => Resolution.real_spectrum T.unique hg

/-- Exact test at a target rate, and a universal width independent
of any prior knowledge of the edge. -/
theorem packet_exact (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω) (hD : 0 < D) :
    (Exponential (measured τ ν ω (tuned D)) D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    Tendsto (fun t => -Real.log (measured τ ν ω fast t) / t) atTop (𝓝 A.spinEdge) := by
  have he := T.shell_edge hne L S
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,packet_limit τ hw S.positive he.1 he.2 fast_zero
    (fast_cube _)⟩
  · exact (T.mass_cut hne hD.le).mpr (packet_necessary hw S.positive he.2 (tuned_zero hD) h)
  · have hz := (S.mass_zero measurableSet_Ioo).mp ((L.mass_zero measurableSet_Ioo).mp h)
    exact rate_bound τ hw S.positive hz (tuned_cube _)

end packetMeasurements

variable {τ ν : Measure ℝ} {ω : Measure Space3} [IsProbabilityMeasure ω] {β : ℝ}

/-- With a nonzero mixed moment the two inequalities are necessary
and sufficient at every positive resolution exponent β. -/
theorem window_criterion (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) (hw : InCube ω) (hm : 0 < ∫ k, mixed k ∂ω)
    (hD : 0 < D) (hβ : 0 < β) :
    Exponential (measured τ ν ω (resolution β)) D ↔
    A.σ₂ (Ioo 0 D) = 0 ∧ ∀ᵐ M ∂τ, D ≤ M + 4*β := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  have hf (h : A.σ₂ (Ioo 0 D) = 0) : ∀ᵐ M ∂τ, D/2 ≤ M :=
    R.lower T.boost (half_pos hD).le (T.joint_gap hD ((A.spin_threshold hD.le).mp h))
  constructor
  · intro h
    have hz := (T.mass_cut hne hD.le).mpr
      (packet_necessary hw S.positive (T.shell_edge hne L S).2 (resolution_zero hβ) h)
    exact ⟨hz,shifted_floor hw hm hβ h ((hf hz).mono fun _ hM => (half_pos hD).trans_le hM)⟩
  · rintro ⟨h,hc⟩
    have hz := (S.mass_zero measurableSet_Ioo).mp ((L.mass_zero measurableSet_Ioo).mp h)
    exact rate_physical hw S.positive hz hD (hf h) hc

/-- The uniform resolution exponent D/8. No assumption on scalar support,
the mixed moment or finiteness of the two reweighted measures is needed.
The scalar floor is deduced from the spin threshold by the main theorem. -/
theorem sharp_window (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) (hw : InCube ω) (hD : 0 < D) (hβ : D/8 ≤ β) :
    (Exponential (measured τ ν ω (resolution β)) D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    (Exponential (measured τ ν ω (resolution β)) D → D/2 ≤ A.gap) := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  have hcut (h : Exponential (measured τ ν ω (resolution β)) D) : A.σ₂ (Ioo 0 D) = 0 :=
    (T.mass_cut hne hD.le).mpr (packet_necessary hw S.positive (T.shell_edge hne L S).2
      (resolution_zero (by linarith : 0 < β)) h)
  refine ⟨⟨hcut,fun h => ?_⟩,fun h => (T.mass_gap hD (hcut h)).1 hne⟩
  have hf := R.lower T.boost (half_pos hD).le (T.joint_gap hD ((A.spin_threshold hD.le).mp h))
  have hz := (S.mass_zero measurableSet_Ioo).mp ((L.mass_zero measurableSet_Ioo).mp h)
  apply rate_physical hw S.positive hz hD hf
  filter_upwards [hf] with M hM
  linarith

/-- The contrast is one signed spatial weight on a fixed cube. It is
strictly positive at every nonnegative time even in gapless models.
Its endpoint exponential rate agrees with the invariant spin edge. -/
theorem fixed_shear (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) (hD : 0 ≤ D) :
    (∀ t : ℝ, 0 ≤ t → 0 < Shear.weighted τ ν t) ∧
    (Exponential (Shear.weighted τ ν) D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    (Exponential (Shear.weighted τ ν) D → D/2 ≤ A.gap) ∧
    Tendsto (fun t => -Real.log (Shear.weighted τ ν t) / t) atTop (𝓝 A.spinEdge) := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  have he := T.shell_edge hne L S
  have hf := weighted_sharp τ S.positive he.1 he.2
  refine ⟨fun _ ht => hf.pos ht,?_,fun h => ?_,hf.limit⟩
  · rw [hf.best,T.mass_cut hne hD]
  · linarith [hf.best.mp h,(T.edges hne).2]

/-- Connected energy and shear autocorrelations at zero spatial
displacement and the same time separation. No derivatives or averages. -/
theorem one_point (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) {B C : ℝ → ℝ} (P : Point.Readings τ ν B C)
    (hD : 0 ≤ D) :
    (∀ t : ℝ, 0 ≤ t → 0 < 15 * B t - C t) ∧
    (Exponential (Point.signal B C) D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ᶠ t in atTop,
      15 * B t - C t ≤ c * Real.exp (-(t*D))) ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    Tendsto (fun t => -Real.log (15 * B t - C t) / t) atTop (𝓝 A.spinEdge) := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  have he := T.shell_edge hne L S
  have hf := P.rate S.positive he.1 he.2
  exact ⟨fun _ ht => hf.pos ht,hf.best.trans (T.mass_cut hne hD).symm,
    hf.sparse.trans (T.mass_cut hne hD).symm,hf.limit⟩

omit hne in
/-- A one-sided error certificate for both observed inputs at common
arbitrarily large times. The spectral statement includes the vacuum-only case. -/
theorem point_gap (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) {B C B' C' ε : ℝ → ℝ} (P : Point.Readings τ ν B C)
    (hD : 0 < D) (h : Point.Observed B C B' C' ε D) :
    A.projections.cut (D/2) = 0 ∧
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  have hg : ∀ p ∈ A.states, D/2 ≤ p.1 := by
    intro p hmem
    have he := T.shell_edge ⟨p,hmem⟩ L S
    have hd := h.threshold (P.rate S.positive he.1 he.2)
    have hm := (T.mass_cut ⟨p,hmem⟩ hD.le).mpr hd
    linarith [(T.mass_gap hD hm).1 ⟨p,hmem⟩,A.gap_le hmem]
  refine ⟨(A.projections.zero_iff _).mpr ?_,fun _ => Resolution.real_spectrum T.unique hg⟩
  intro u
  filter_upwards [A.supported u] with x hx hp he
  by_contra hn
  exact (not_lt_of_ge (hg _ (hx hp hn))) he

/-- The exact stress threshold from the T₁₂ correlator restricted to
any fixed spatial cube of radius 4a. -/
theorem compact_shear (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) {a : ℝ} (ha : 0 < a)
    {G : ℝ → Space3 → ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → ∀ x : Space3, ‖x‖ ≤ 4*a → G t x = Box.spatial τ ν t x)
    (hD : 0 ≤ D) :
    (∀ t : ℝ, 0 ≤ t → 0 < Box.localSignal a G t) ∧
    (Exponential (Box.localSignal a G) D ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ᶠ t in atTop,
      Box.localSignal a G t ≤ c * Real.exp (-(t*D))) ↔ A.σ₂ (Ioo 0 D) = 0) ∧
    Tendsto (fun t => -Real.log (Box.localSignal a G t) / t) atTop (𝓝 A.spinEdge) := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  have he := T.shell_edge hne L S
  have hf := Box.measured_sharp τ ha h S.positive he.1 he.2
  exact ⟨fun _ ht => hf.pos ht,hf.best.trans (T.mass_cut hne hD).symm,
    hf.sparse.trans (T.mass_cut hne hD).symm,hf.limit⟩

/-- A certified uniform error on the cube at the tested times is
enough. Both the error and the reading have an upper bound at rate D. -/
theorem approximate_shear (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) {a : ℝ} (ha : 0 < a)
    {G : ℝ → Space3 → ℂ} (hD : 0 < D)
    (h : Box.Observation a D G (Box.spatial τ ν)) :
    A.σ₂ (Ioo 0 D) = 0 ∧ D/2 ≤ A.gap ∧
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  have he := T.shell_edge hne L S
  have hf := Box.spatial_sharp τ ha S.positive he.1 he.2
  have hl := h.threshold ha (fun _ => Box.spatial_cont τ ν) hf
  have hm := (T.mass_cut hne hD.le).mpr hl
  exact ⟨hm,(T.mass_gap hD hm).1 hne,(T.operator_gap hD hm).2.2.2.2.2.1⟩

/-- When the scalar measure charges D/2 the scale for the unweighted
cube is exact. This applies to a linear scalar improvement in the free
example. No scalar atom is used in the half-gap theorem itself. -/
theorem uniform_scale_iff (L : KL.Law A ρ σ) (S : ShellLaw σ ν)
    (R : Realization A τ ν) (hD : 0 < D) (hβ : 0 < β)
    (hσ : A.σ₂ (Ioo 0 D) = 0) (ha : τ {D/2} ≠ 0) :
    Exponential (measured τ ν uniform (resolution β)) D ↔ D/8 ≤ β := by
  refine ⟨fun he => ?_,fun hb =>
    (T.sharp_window hne L S R uniform_inside hD hb).1.mpr hσ⟩
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  by_contra! h
  exact atom_obstruction ν uniform_inside uniform_mixed hβ (half_pos hD) ha
    (by linarith : D/2 + 4*β < D) he

end Theory
end
end SpinGap

#print axioms SpinGap.Theory.excited_iff
#print axioms SpinGap.Theory.mass_gap
#print axioms SpinGap.Theory.operator_gap
#print axioms SpinGap.Theory.transfer_gap
#print axioms SpinGap.Theory.full_spectra
#print axioms SpinGap.Theory.contraction_iff
#print axioms SpinGap.Theory.hamiltonian_bottom
#print axioms SpinGap.Theory.mass_cut
#print axioms SpinGap.Theory.support_edge
#print axioms SpinGap.Theory.two_sided
#print axioms SpinGap.Theory.one_component
#print axioms SpinGap.Theory.kl_gap
#print axioms SpinGap.Theory.local_gap
#print axioms SpinGap.Theory.charge_gap
#print axioms SpinGap.Theory.kl_direct
#print axioms SpinGap.Theory.kl_exact
#print axioms SpinGap.Theory.shear_point
#print axioms SpinGap.Theory.shear_rest
#print axioms SpinGap.Theory.shear_gap
#print axioms SpinGap.Theory.shell_edge
#print axioms SpinGap.Theory.packet_gap
#print axioms SpinGap.Theory.packet_exact
#print axioms SpinGap.Theory.window_criterion
#print axioms SpinGap.Theory.sharp_window
#print axioms SpinGap.Theory.fixed_shear
#print axioms SpinGap.Theory.compact_shear
#print axioms SpinGap.Theory.approximate_shear
#print axioms SpinGap.Theory.uniform_scale_iff
#print axioms SpinGap.Theory.positions_gap
#print axioms SpinGap.Theory.approximate_positions
#print axioms SpinGap.Theory.two_positions
#print axioms SpinGap.Theory.one_point
#print axioms SpinGap.Theory.point_gap
#print axioms SpinGap.Theory.momentum_gap
