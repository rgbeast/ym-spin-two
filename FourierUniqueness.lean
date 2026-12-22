import OscillatoryTests
import Vacuum

/-! Uniqueness on one damped real slice, without a limiting value at
the boundary. First invert on compact tests, then let their supports
increase. The norm on momentum space need not be Euclidean. -/
open MeasureTheory Set Filter Topology
open scoped FourierTransform RealInnerProductSpace
namespace SpinGap.Residual
open SchwartzIntegral Carriers
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  {A : Set P} {L : Form P} {W : SchwartzMap P ℂ →L[ℂ] ℂ}

section Coordinates
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] (e : P ≃L[ℝ] H)

def planeWave (v : H) : Form P :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ((2 * Real.pi * ⟪v, e p⟫ : ℝ) : ℂ) * Complex.I
    map_add' := by
      intro x y
      simp [inner_add_right,mul_add,add_mul]
    map_smul' := by
      intro r x
      simp [real_inner_smul_right,Complex.real_smul]
      ring }

def waves : H →L[ℝ] Form P :=
  LinearMap.toContinuousLinearMap {
    toFun := planeWave e
    map_add' := by
      intro x y
      ext1 p
      change ((2 * Real.pi * ⟪x+y, e p⟫ : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * ⟪x, e p⟫ : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * ⟪y, e p⟫ : ℝ) : ℂ) * Complex.I
      simp [inner_add_left,mul_add,add_mul]
    map_smul' := by
      intro r x
      ext1 p
      change ((2 * Real.pi * ⟪r • x, e p⟫ : ℝ) : ℂ) * Complex.I =
        r • (((2 * Real.pi * ⟪x, e p⟫ : ℝ) : ℂ) * Complex.I)
      simp [real_inner_smul_left,Complex.real_smul]
      ring }

omit [MeasurableSpace P] [BorelSpace P] in
lemma waves_apply (v : H) (p : P) :
    waves e v p = ((2 * Real.pi * ⟪v,e p⟫ : ℝ) : ℂ) * Complex.I := rfl

omit [MeasurableSpace P] [BorelSpace P] in
lemma waves_re (v : H) (p : P) : (waves e v p).re = 0 := by
  simp [waves_apply]

/-- Removing the fixed damping costs nothing on a compact test. -/
def undamp (L : Form P) (f : SchwartzMap P ℂ) (hf : HasCompactSupport ⇑f) :
    SchwartzMap H ℂ where
  toFun v := f (e.symm v) * Complex.exp (-L (e.symm v))
  smooth' := (f.smooth'.comp e.symm.contDiff).mul (L.contDiff.comp e.symm.contDiff).neg.cexp
  decay' := by
    intro k j
    let g := fun v => f (e.symm v) * Complex.exp (-L (e.symm v))
    have hg : ContDiff ℝ ⊤ g :=
      (f.smooth'.comp e.symm.contDiff).mul (L.contDiff.comp e.symm.contDiff).neg.cexp
    have hs : HasCompactSupport g :=
      (hf.comp_homeomorph e.symm.toHomeomorph).mul_right
        (f' := fun v => Complex.exp (-L (e.symm v)))
    have hi : HasCompactSupport (iteratedFDeriv ℝ j g) := hs.iteratedFDeriv j
    have hc : Continuous (fun v => ‖v‖^k * ‖iteratedFDeriv ℝ j g v‖) :=
      (continuous_norm.pow _).mul (hg.continuous_iteratedFDeriv le_top).norm
    obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B 0,fun v => ?_⟩
    change ‖v‖^k * ‖iteratedFDeriv ℝ j g v‖ ≤ _
    by_cases h : iteratedFDeriv ℝ j g v = 0
    · simp [h]
    exact (le_abs_self _).trans ((hB v (subset_closure h)).trans (le_max_left _ _))

variable [MeasurableSpace H] [BorelSpace H]

set_option maxHeartbeats 1100000 in
theorem reconstruct (hl : L ∈ interior A) (f : SchwartzMap P ℂ)
    (hf : HasCompactSupport ⇑f) :
    (translated_tests hl (waves_re e) (SchwartzMap.fourierTransformCLE ℂ
      (undamp e L f hf)) volume).test = Carriers.cut A zero_lt_one f := by
  let F := undamp e L f hf
  let φ := SchwartzMap.fourierTransformCLE ℂ F
  apply SchwartzMap.ext
  intro p
  have hinv : (∫ v, Complex.exp (waves e v p) • φ v) = F (e p) := by
    have ht : (SchwartzMap.fourierTransformCLE ℂ).symm φ = F :=
      ContinuousLinearEquiv.symm_apply_apply _ _
    have hp := congrArg (fun g : SchwartzMap H ℂ => g (e p)) ht
    change (SchwartzMap.fourierTransformCLE ℂ).symm φ (e p) = F (e p) at hp
    rw [SchwartzMap.fourierTransformCLE_symm_apply,Real.fourierIntegralInv_eq'] at hp
    exact hp
  change (∫ v, φ v • packet A (L + waves e v) p) = cutoff A zero_lt_one p • f p
  calc
    _ = cutoff A zero_lt_one p • (Complex.exp (L p) *
          (∫ v, Complex.exp (waves e v p) • φ v)) := by
      rw [← integral_mul_left,← integral_smul]
      apply integral_congr_ae
      filter_upwards with v
      rw [packet_apply (translate_mem hl (waves_re e) v),ContinuousLinearMap.add_apply,
        Complex.exp_add]
      simp only [Complex.real_smul,smul_eq_mul]
      ring
    _ = _ := by
      rw [hinv]
      change cutoff A zero_lt_one p • (Complex.exp (L p) *
        (f (e.symm (e p)) * Complex.exp (-L (e.symm (e p))))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply,mul_left_comm,
        ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

set_option maxHeartbeats 850000 in
include e in
theorem compact_zero (hs : OnCompact A W) (hl : L ∈ interior A)
    (hz : ∀ M : Form P, (∀ p, (M p).re = (L p).re) → W (packet A M) = 0)
    (f : SchwartzMap P ℂ) (hf : HasCompactSupport ⇑f) : W f = 0 := by
  have hcut : HasCompactSupport ⇑(Carriers.cut A zero_lt_one f) :=
    hf.smul_left (f := cutoff A zero_lt_one)
  have hdiff : HasCompactSupport (⇑f - ⇑(Carriers.cut A zero_lt_one f)) := by
    rw [sub_eq_add_neg]
    exact hf.add hcut.neg'
  have he : W (f - Carriers.cut A zero_lt_one f) = 0 := by
    refine hs _ hdiff ?_
    intro p hp
    filter_upwards [near zero_lt_one f hp] with x hx
    exact sub_eq_zero.mpr hx.symm
  rw [map_sub,sub_eq_zero] at he
  rw [he,← reconstruct e hl f hf,interchange]
  have hh (v : H) : W (packet A (L + waves e v)) = 0 :=
    hz _ (fun p => by rw [ContinuousLinearMap.add_apply,Complex.add_re,waves_re,add_zero])
  simp only [_root_.map_smul,hh,smul_zero,integral_zero]

end Coordinates

theorem slice_unique (hs : OnCompact A W) (hl : L ∈ interior A)
    (hz : ∀ M : Form P, (∀ p, (M p).re = (L p).re) → W (packet A M) = 0) :
    W = 0 := by
  let H := EuclideanSpace ℝ (Fin (FiniteDimensional.finrank ℝ P))
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show FiniteDimensional.finrank ℝ P = FiniteDimensional.finrank ℝ H by simp [H])
  ext f
  have he (r : ℝ) : W (tail f r) = W f := by
    have hx := compact_zero e hs hl hz _ (compact f r)
    rw [map_sub,sub_eq_zero] at hx
    exact hx.symm
  have ht := (W.continuous.tendsto 0).comp (tail_small f)
  rw [map_zero] at ht
  exact tendsto_nhds_unique (show Tendsto (W ∘ tail f) atTop (𝓝 (W f)) by
    simpa only [Function.comp_def,he] using
      (tendsto_const_nhds (x := W f) (f := (atTop : Filter ℝ)))) ht

end
end SpinGap.Residual
#print axioms SpinGap.Residual.reconstruct
#print axioms SpinGap.Residual.compact_zero
#print axioms SpinGap.Residual.slice_unique
