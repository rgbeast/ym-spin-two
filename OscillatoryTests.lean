import DampedHolomorphy
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Uniform polynomial control of imaginary translates of a strictly
damped exponential. The real part is fixed on the entire ambient space,
including the collar where the smooth cutoff varies. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Residual
open SchwartzIntegral
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F]
  {A : Set P} {L : Form P}

set_option maxHeartbeats 900000 in
lemma jet_size (L : Form P) (a : F) (p : P) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (signal L a) p‖ ≤ ‖Complex.exp (L p)‖ * ‖L‖^j * ‖a‖ := by
  induction j generalizing F with
  | zero => rw [norm_iteratedFDeriv_zero,signal,norm_smul,pow_zero,mul_one]
  | succ j ih =>
    have he : fderiv ℝ (signal L a) = signal L (L.smulRight a) :=
      funext fun y => (jet_step L a y).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he,pow_succ,← mul_assoc, mul_assoc _ ‖L‖]
    exact (ih (L.smulRight a)).trans (mul_le_mul_of_nonneg_left (coeff L a) (by positivity))

lemma exp_jet (L : Form P) (p : P) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => Complex.exp (L y)) p‖ ≤ ‖Complex.exp (L p)‖ * ‖L‖^j := by
  have he : signal L (1:ℂ) = fun y => Complex.exp (L y) := by funext y; simp [signal]
  simpa only [he,norm_one,mul_one] using jet_size L (1 : ℂ) p j

lemma translate_power (L : Form P) (K : H →L[ℝ] Form P) (v : H) (i j : ℕ) (hij : i ≤ j) :
    ‖L + K v‖^i ≤ (1 + ‖L‖ + ‖K‖)^j * (1 + ‖v‖^j) := by
  let R := max 1 ‖v‖
  have hr : 1 ≤ R := le_max_left _ _
  have hv : ‖v‖ ≤ R := le_max_right _ _
  have hb : ‖L + K v‖ ≤ (1 + ‖L‖ + ‖K‖) * R := by
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (K.le_opNorm v) _).trans
    nlinarith [norm_nonneg L,norm_nonneg K]
  have hR : R^j ≤ 1 + ‖v‖^j := by
    rcases le_total ‖v‖ 1 with h|h
    · simp [R,max_eq_left h,show 0 ≤ ‖v‖^j by positivity]
    · simp [R,max_eq_right h]
  apply (pow_le_pow_left (norm_nonneg _) hb i).trans
  apply (pow_le_pow_right (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ 1 + ‖L‖ + ‖K‖ by linarith [norm_nonneg L,norm_nonneg K]) hr) hij).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hR (by positivity)

variable {K : H →L[ℝ] Form P}

lemma translate_mem (hl : L ∈ interior A) (hi : ∀ v p, (K v p).re = 0) (v : H) :
    L + K v ∈ interior A := by
  obtain ⟨c,hc,h⟩ := hl
  refine ⟨c,hc,fun p hp => ?_⟩
  simpa only [ContinuousLinearMap.add_apply,Complex.add_re,hi,add_zero] using h p hp

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

set_option maxHeartbeats 900000 in
theorem translate_bound (hl : L ∈ interior A) (hi : ∀ v p, (K v p).re = 0)
    (k j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : H, sn k j (packet A (L + K v)) ≤ B * (1 + ‖v‖^j) := by
  have hm := translate_mem hl hi
  obtain ⟨c,hc,h⟩ := hl
  obtain ⟨M,hM,hb⟩ := weight (A := A) hc (norm_nonneg L) k
  obtain ⟨C,hC,hcut⟩ := cutoff_product (P := P) zero_lt_one j
  refine ⟨C*(M*(1 + ‖L‖ + ‖K‖)^j),by positivity,fun v => ?_⟩
  rw [mul_assoc C,mul_assoc M]
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
  intro p
  rw [show ⇑(packet A (L + K v)) = _ from funext (packet_apply (hm v))]
  apply hcut A _ (L + K v).contDiff.cexp k _ (by positivity) _ p
  intro i hij x hx
  apply (mul_le_mul_of_nonneg_left (exp_jet _ _ _) (by positivity)).trans
  rw [← mul_assoc]
  have he : ‖Complex.exp ((L + K v) x)‖ = ‖Complex.exp (L x)‖ := by
    change Complex.abs _ = Complex.abs _
    rw [Complex.abs_exp,Complex.abs_exp,ContinuousLinearMap.add_apply,
      Complex.add_re,hi,add_zero]
  rw [he]
  exact mul_le_mul (hb L le_rfl h x hx) (translate_power L K v i j hij) (by positivity) hM

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem translated_tests (hl : L ∈ interior A) (hi : ∀ v p, (K v p).re = 0)
    (φ : SchwartzMap H ℂ) (μ : Measure H) [μ.IsAddHaarMeasure] :
    SummableTests μ (fun v => φ v • packet A (L + K v)) := by
  have hc : Continuous (fun v => packet A (L + K v)) :=
    continuous_iff_continuousAt.mpr fun v =>
      (packet_cont (translate_mem hl hi v)).comp (f := fun w => L + K w)
        (continuous_const.add K.continuous).continuousAt
  have hF := φ.continuous.smul hc
  refine ⟨hF,fun k j => ?_⟩
  obtain ⟨B,_,hb⟩ := translate_bound hl hi k j
  have h₁ := (φ.integrable (μ := μ)).norm
  have h₂ := SchwartzMap.integrable_pow_mul μ φ j
  apply ((h₁.add h₂).const_mul B).mono' ((sn_cont k j).comp hF).aestronglyMeasurable
  filter_upwards with v
  rw [Function.comp_apply,Real.norm_of_nonneg (apply_nonneg _ _),map_smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _)).trans
  simp only [Pi.add_apply]
  exact le_of_eq (by ring)

end
end SpinGap.Residual
#print axioms SpinGap.Residual.jet_size
#print axioms SpinGap.Residual.translate_bound
#print axioms SpinGap.Residual.translated_tests
