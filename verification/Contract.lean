import Theorem1

/-! An external use of the public API. Only Theorem1 is imported.
These statements also check the quantifiers at the spectral endpoints. -/
open MeasureTheory Set Filter Topology SpinGap SpinGap.Diagonal
open scoped InnerProductSpace

namespace SpinGapCheck
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] {A : Resolution E} (T : Theory A) {D : ℝ}

/-- No assumption that the excitation space is nonzero or that the lower
edge is an eigenvalue. The open cut leaves the endpoint free. -/
theorem spectrum_from_stress (hD : 0 < D) (hσ : A.σ₂ (Ioo 0 D) = 0) :
    IsSelfAdjoint A.H ∧ A.projections.cut (D/2) = 0 ∧
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} ∧
    (∀ u : E, ⟪T.vacuum.Ω,u⟫_ℂ = 0 → ∀ s : ℝ, 0 ≤ s →
      ‖A.U 0 s u‖ ≤ Real.exp (-(D/2*s)) * ‖u‖) := by
  obtain ⟨_,hp,_,hu⟩ := T.mass_gap hD hσ
  obtain ⟨hs,_,_,_,_,hz,_⟩ := T.operator_gap hD hσ
  exact ⟨hs,hp,fun _ h => hz _ h,hu⟩

/-- The two numbers compared are the bottoms of actual spectra.
A nonzero vector orthogonal to the vacuum is enough for this statement. -/
theorem actual_edges {u : E} (hu : ⟪T.vacuum.Ω,u⟫_ℂ = 0) (hne : u ≠ 0) :
    ∃ m d : ℝ,
      IsLeast (Complex.re '' reducedSpectrum A.H T.vacuum) m ∧
      IsLeast (massSupport A.σ₂) d ∧ m ≤ d ∧ d ≤ 2*m := by
  have hs := T.excited_iff.mpr ⟨u,hu,hne⟩
  obtain ⟨_,hd,hl,hr,_⟩ := T.two_sided hs
  exact ⟨_,_,(T.hamiltonian_bottom hs).2,hd,hl,hr⟩

/-- One large-time estimate, with the prefactor and the start time free.
No separate boost hypothesis on the spin support is used. -/
theorem spectrum_from_measurement {a : ℝ} {v : E} (p : Probe A a v)
    (hD : 0 < D) {C t₀ : ℝ} (hC : 0 < C)
    (h : ∀ t ≥ t₀, ‖⟪v,A.U 0 t v⟫_ℂ‖ ≤ C * Real.exp (-(t*D))) :
    ∀ z ∈ reducedSpectrum A.H T.vacuum, z.im = 0 ∧ D/2 ≤ z.re := by
  have he : Exponential (A.correlator v) D :=
    ⟨C,hC,eventually_atTop.mpr ⟨t₀,h⟩⟩
  obtain ⟨hg,_,_⟩ := T.direct_probe hD he p
  exact fun _ => Resolution.real_spectrum T.unique
    (fun q hq => (hg ⟨q,hq⟩).trans (A.gap_le hq))

variable {ρ σ : Measure Profile.Four}

/-- Absence of timelike spin-two weight below D in four-momentum space. -/
theorem spectrum_from_kl (L : KL.Law A ρ σ) (hD : 0 < D)
    (hs : σ {q | 0 < Polarization.mass2 (KL.lower q) ∧
      Polarization.mass2 (KL.lower q) < D^2} = 0) :
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} :=
  fun _ => (T.kl_gap L hD hs).2.2.1 _

/-- No input on the decay rate or on spectral thresholds.
The measured exponent lies between the Hamiltonian edge and twice it. -/
theorem edge_from_one_reading (L : KL.Law A ρ σ) (hc : KL.Covariant σ)
    {a : ℝ} {v : E} (P : KL.Damped A a v)
    {u : E} (hu : ⟪T.vacuum.Ω,u⟫_ℂ = 0) (hne : u ≠ 0) :
    ∃ m d : ℝ, IsLeast (Complex.re '' reducedSpectrum A.H T.vacuum) m ∧
      m ≤ d ∧ d ≤ 2*m ∧
      Tendsto (fun t => -Real.log ‖⟪v,A.U 0 t v⟫_ℂ‖ / t) atTop (𝓝 d) := by
  have he := T.excited_iff.mpr ⟨u,hu,hne⟩
  have hb := T.edges he
  exact ⟨_,_,(T.hamiltonian_bottom he).2,hb.1,hb.2,
    (T.kl_exact he L hc P (le_refl 0)).2.2⟩


/-- The point test allows arbitrary scalar contributions to the same component. -/
theorem spectrum_from_shear (L : KL.Law A ρ σ)
    {a : ℝ} {v : E} (V : KL.ShearPoint A a v)
    (hD : 0 < D) (h : Exponential (A.correlator v) D) :
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} :=
  fun _ => T.shear_point L V hD h _

variable {τ ν : Measure ℝ}

/-- An explicit signed weight on a time-independent cube. -/
theorem edge_from_fixed_cube (L : KL.Law A ρ σ) (S : Shear.ShellLaw σ ν)
    (R : Shear.Realization A τ ν) {u : E} (hu : ⟪T.vacuum.Ω,u⟫_ℂ = 0) (hne : u ≠ 0) :
    let B := fun t => 2 * ∫ k : Space3,
      (k.2.2^2-k.1^2)*k.2.2^2*Shear.density τ ν t k ∂Shear.uniform
    (∀ t : ℝ, 0 ≤ t → 0 < B t) ∧
    Tendsto (fun t => -Real.log (B t) / t) atTop (𝓝 A.spinEdge) := by
  have hs := T.excited_iff.mpr ⟨u,hu,hne⟩
  have hb := T.fixed_shear hs L S R (le_refl 0)
  exact ⟨hb.1,hb.2.2.2⟩

/-- No scalar floor is postulated. The measurement uses the boundary value D/8. -/
theorem spectrum_from_shrinking_cube (L : KL.Law A ρ σ) (S : Shear.ShellLaw σ ν)
    (R : Shear.Realization A τ ν) (hD : 0 < D)
    (he : Exponential (fun t => ∫ k : Space3,
      Shear.density τ ν t (Real.exp (-(t*(D/8))) • k) ∂Shear.uniform) D) :
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} := by
  obtain ⟨hs,hp⟩ := R.finite
  letI := hs
  letI := hp
  exact fun _ => T.packet_gap L S τ Shear.uniform_inside
    (Shear.resolution_zero (by positivity : 0 < D/8)) he _

/-- With a scalar atom at D/2, the required resolution is optimal. -/
theorem resolution_at_saturation (L : KL.Law A ρ σ) (S : Shear.ShellLaw σ ν)
    (R : Shear.Realization A τ ν) {u : E} (hu : ⟪T.vacuum.Ω,u⟫_ℂ = 0) (hne : u ≠ 0)
    (hD : 0 < D) {β : ℝ} (hβ : 0 < β) (hσ : σ (KL.mass ⁻¹' Ioo 0 D) = 0)
    (ha : τ {D/2} ≠ 0) :
    Exponential (Shear.measured τ ν Shear.uniform (Shear.resolution β)) D ↔ D/8 ≤ β :=
  T.uniform_scale_iff (T.excited_iff.mpr ⟨u,hu,hne⟩) L S R hD hβ
    ((L.mass_zero measurableSet_Ioo).mpr hσ) ha

/-- Test the actual spectrum of the bounded transfer operator.
The centered contraction is strict exactly for a positive spin edge. -/
theorem heat_spectrum (hne : A.states.Nonempty) {t : ℝ} (ht : 0 < t) :
    spectrum ℂ (A.U 0 t) =
      insert 1 {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(A.gap*t))} ∧
    (‖A.U 0 t - T.vacuum.P‖ < 1 ↔ 0 < A.spinEdge) :=
  ⟨(T.full_spectra hne ht).2.2.2,T.contraction_iff hne ht⟩

/-- Only local data and the Källén–Lehmann law are provided. -/
theorem spectrum_from_local_samples (C : LocalData A) (L : KL.Law A ρ σ)
    (hD : 0 < D) (hs : σ {q | 0 < Polarization.mass2 (KL.lower q) ∧
      Polarization.mass2 (KL.lower q) < D^2} = 0) :
    reducedSpectrum A.H C.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} ∧
    (∀ t : ℝ, 0 < t → ‖A.U 0 t - C.vacuum.P‖ ≤ Real.exp (-(D/2*t))) := by
  obtain ⟨_,_,hz,ht⟩ := Theory.local_gap C L hD hs
  exact ⟨fun _ hu => hz _ hu,fun t h => (ht t h).1⟩
/-- Use the real-time jump directly, with no Euclidean flux identity. -/
theorem spectrum_from_charge (C : Charge.Data A) (L : KL.Law A ρ σ)
    (hD : 0 < D) (hs : σ {q | 0 < Polarization.mass2 (KL.lower q) ∧
      Polarization.mass2 (KL.lower q) < D^2} = 0) :
    reducedSpectrum A.H C.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} :=
  fun _ hz => (Theory.charge_gap C L hD hs).2.2.1 _ hz

include T in
/-- A spatially local measurement. The spatial arguments outside
the fixed cube are unrestricted. -/
theorem edge_from_local_shear (L : KL.Law A ρ σ) (S : Shear.ShellLaw σ ν)
    (R : Shear.Realization A τ ν) (hne : A.states.Nonempty)
    {a : ℝ} (ha : 0 < a) (G : ℝ → Space3 → ℂ)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ x : Space3, ‖x‖ ≤ 4*a → G t x = Shear.Box.spatial τ ν t x) :
    Tendsto (fun t => -Real.log (Shear.Box.localSignal a G t) / t) atTop (𝓝 A.spinEdge) :=
  (T.compact_shear hne L S R ha h (le_refl 0)).2.2.2

theorem spectrum_with_spatial_error (L : KL.Law A ρ σ) (S : Shear.ShellLaw σ ν)
    (R : Shear.Realization A τ ν) (hne : A.states.Nonempty)
    {a : ℝ} (ha : 0 < a) (G : ℝ → Space3 → ℂ) (hD : 0 < D)
    (h : Shear.Box.Observation a D G (Shear.Box.spatial τ ν)) :
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} :=
  fun _ hz => (T.approximate_shear hne L S R ha hD h).2.2 _ hz

section positions
variable {W : Planar.Matrix} {v : E} {a b : ℝ} (P : Probe A b v) (L : W.Law)
  (ha : 0 < a) (hb : a < 2*b)
  (hw : ∀ t : ℝ, 0 ≤ t → W.reflected (t+2*b) = A.correlator v t)
include T P L ha hb hw

theorem spectrum_from_positions (hD : 0 < D)
    (hu : Planar.Sparse ((Planar.paths a W.shear).signal a (2*b)) D) :
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} :=
  fun _ hz => (T.positions_gap P L ha hb hw hD hu).2.1 _ hz

theorem spectrum_from_two_samples (hD : 0 < D) {Q : ℝ → Planar.Paths}
    (hu : Planar.Observation a (2*b) D Q (Planar.paths a W.shear)) :
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} :=
  fun _ hz => T.approximate_positions P L ha hb hw hD hu _ hz

theorem edge_from_positions (hne : A.states.Nonempty) (h : A.SpinBoosts) :
    Tendsto (fun t => -Real.log ((Planar.paths a W.shear).signal a (2*b) t) / t)
      atTop (𝓝 A.spinEdge) :=
  (T.two_positions hne P h L ha hb hw (le_refl 0)).2.2.2

end positions


/-- The same two centered autocorrelations, without any spatial integral
in the measurement or an input on the scalar mass edge. -/
theorem edge_from_one_point (L : KL.Law A ρ σ) (S : Shear.ShellLaw σ ν)
    (R : Shear.Realization A τ ν) {B C : ℝ → ℝ} (P : Shear.Point.Readings τ ν B C)
    {u : E} (hu : ⟪T.vacuum.Ω,u⟫_ℂ = 0) (hne : u ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → C t < 15 * B t) ∧
    Tendsto (fun t => -Real.log (15 * B t - C t) / t) atTop (𝓝 A.spinEdge) := by
  have he := T.excited_iff.mpr ⟨u,hu,hne⟩
  have h := T.one_point he L S R P (le_refl 0)
  exact ⟨fun t ht => sub_pos.mp (h.1 t ht),h.2.2.2⟩

theorem spectrum_from_one_point (L : KL.Law A ρ σ) (S : Shear.ShellLaw σ ν)
    (R : Shear.Realization A τ ν) {B C B' C' ε : ℝ → ℝ} (P : Shear.Point.Readings τ ν B C)
    (hd : 0 < D) (h : Shear.Point.Observed B C B' C' ε D) :
    reducedSpectrum A.H T.vacuum ⊆ {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} :=
  fun _ => (T.point_gap L S R P hd h).2 _

/-- The only input on totality concerns real momentum distributions. -/
theorem spectrum_from_momenta (C : MomentumData A) (L : KL.Law A ρ σ)
    (hD : 0 < D)
    (hs : σ {q | 0 < Polarization.mass2 (KL.lower q) ∧ Polarization.mass2 (KL.lower q) < D^2} = 0) :
    IsSelfAdjoint A.H ∧ reducedSpectrum A.H C.vacuum ⊆
      {z : ℂ | z.im = 0 ∧ D/2 ≤ z.re} := by
  have h := Theory.momentum_gap C L hD hs
  exact ⟨h.1,fun _ => h.2.2.1 _⟩

end
end SpinGapCheck

#print axioms SpinGapCheck.spectrum_from_stress
#print axioms SpinGapCheck.actual_edges
#print axioms SpinGapCheck.spectrum_from_measurement

#print axioms SpinGapCheck.spectrum_from_kl
#print axioms SpinGapCheck.edge_from_one_reading
#print axioms SpinGapCheck.spectrum_from_shear
#print axioms SpinGapCheck.edge_from_fixed_cube
#print axioms SpinGapCheck.spectrum_from_shrinking_cube
#print axioms SpinGapCheck.resolution_at_saturation
#print axioms SpinGapCheck.heat_spectrum
#print axioms SpinGapCheck.spectrum_from_local_samples
#print axioms SpinGapCheck.spectrum_from_charge
#print axioms SpinGapCheck.edge_from_local_shear
#print axioms SpinGapCheck.spectrum_with_spatial_error
#print axioms SpinGapCheck.spectrum_from_positions
#print axioms SpinGapCheck.spectrum_from_two_samples
#print axioms SpinGapCheck.edge_from_positions
#print axioms SpinGapCheck.edge_from_one_point
#print axioms SpinGapCheck.spectrum_from_one_point
#print axioms SpinGapCheck.spectrum_from_momenta
