import Diagonal
import Ward
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The energy law is the pushforward of a vector's squared spectral amplitude.
The Ward charge uses a derivative, not an assumed formula for its spectral integral. -/
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace SpinGap.Diagonal.Resolution
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Resolution E)

def energy (x : A.X) : ℝ := A.p x 0

def density (u : E) (x : A.X) := ENNReal.ofReal (‖A.ψ u x‖ ^ 2)
def weighted (u : E) : Measure A.X := A.μ.withDensity (A.density u)
def law (u : E) : Measure ℝ := (A.weighted u).map A.energy

variable {A}
lemma law_set (h : Measurable A.energy) (u : E) {s : Set ℝ} (hs : MeasurableSet s) :
    A.law u s = ENNReal.ofReal (∫ x in A.energy ⁻¹' s, ‖A.ψ u x‖^2 ∂A.μ) := by
  rw [law, Measure.map_apply h hs, weighted, withDensity_apply _ (h hs)]
  exact (ofReal_integral_eq_lintegral_ofReal (A.square u).integrableOn
    (ae_of_all _ fun x => sq_nonneg _)).symm

lemma law_finite (h : Measurable A.energy) (u : E) : IsFiniteMeasure (A.law u) := by
  constructor
  rw [law_set h u MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

lemma law_positive (h : Measurable A.energy) (u : E) :
    ∀ᵐ e ∂A.law u, 0 ≤ e := by
  apply (ae_map_iff h.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
  apply (withDensity_absolutelyContinuous A.μ (A.density u)).ae_le
  filter_upwards [A.physical] with x hx
  exact hx.future

open scoped Classical
lemma law_window (h : Measurable A.energy) (u v : E) (s : Set ℝ) (hs : MeasurableSet s)
    (hv : ∀ᵐ x ∂A.μ, A.ψ v x = if A.energy x ∈ s then A.ψ u x else 0) :
    (A.law u s).toReal = ‖v‖^2 := by
  rw [law_set h u hs, ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ← integral_indicator (h hs),← A.norm]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  simp only [hx,indicator_apply,mem_preimage]
  split_ifs <;> simp

lemma laplace (h : Measurable A.energy) (u : E) {s : ℝ} (hs : 0 ≤ s) :
    ⟪u,A.U 0 s u⟫_ℂ = ↑(∫ e, Real.exp (-(s*e)) ∂A.law u) := by
  have hm : Continuous (fun e : ℝ => Real.exp (-(s*e))) := by fun_prop
  rw [A.pair, law, integral_map h.aemeasurable hm.aestronglyMeasurable]
  have hg := integral_withDensity_eq_integral_smul₀ (A.square u).aemeasurable.real_toNNReal
    (fun x => Real.exp (-(s * A.energy x)))
  have he : (∫ x, Real.exp (-(s * A.energy x)) ∂A.weighted u) =
      ∫ x, ‖A.ψ u x‖ ^ 2 * Real.exp (-(s * A.energy x)) ∂A.μ := by
    apply hg.trans
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  rw [he]
  have ho : (∫ x, (↑(‖A.ψ u x‖ ^ 2 * Real.exp (-(s * A.energy x))) : ℂ) ∂A.μ) =
      ↑(∫ x, ‖A.ψ u x‖ ^ 2 * Real.exp (-(s * A.energy x)) ∂A.μ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun x => ‖A.ψ u x‖ ^ 2 * Real.exp (-(s * A.energy x)))
  rw [← ho]
  apply integral_congr_ae
  filter_upwards [A.eval _ (heat_ok le_rfl s) u,A.physical] with x hx hp
  rw [U,hx, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    heat, max_eq_left hs,max_eq_right hp.future,energy]
  push_cast
  ring!

lemma derivative_law {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ e ∂μ, 0 ≤ e)
    {s : ℝ} (hs : 2 ≤ s) :
    HasDerivAt (fun r => ∫ e, Real.exp (-(r*e)) ∂μ) (-(∫ e, kernelE s e ∂μ)) s := by
  let F := fun r e : ℝ => Real.exp (-(r*e))
  have hm (r : ℝ) : Continuous (F r) := by dsimp only [F]; fun_prop
  have hi : Integrable (F s) μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' (hm s).aestronglyMeasurable
    filter_upwards [h] with e he
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by linarith) he))
  have hb : ∀ᵐ e ∂μ, ∀ r ∈ Metric.ball s 1, ‖-kernelE r e‖ ≤ (1:ℝ) := by
    filter_upwards [h] with e he r hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    rw [norm_neg,kernelE,Real.norm_of_nonneg (by positivity), Real.exp_neg,
      ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (r*e)]
  have hd : ∀ᵐ e ∂μ, ∀ r ∈ Metric.ball s 1, HasDerivAt (fun x => F x e) (-kernelE r e) r := by
    filter_upwards with e r _
    convert (((hasDerivAt_id' r).mul_const e).neg.exp) using 1
    unfold kernelE
    ring
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun r e => -kernelE r e) zero_lt_one
    (Eventually.of_forall fun r => (hm r).aestronglyMeasurable) hi
    (kernelE_int h (by linarith : 1 ≤ s)).neg.aestronglyMeasurable hb
    (integrable_const _) hd
  simpa only [integral_neg] using ht.2

theorem time_derivative (h : Measurable A.energy) (u : E) {s : ℝ} (hs : 2 ≤ s) :
    HasDerivAt (fun r => ⟪u,A.U 0 r u⟫_ℂ) (-(↑(∫ e, kernelE s e ∂A.law u) : ℂ)) s := by
  letI := law_finite h u
  have hd := (derivative_law (law_positive h u) hs).ofReal_comp
  rw [Complex.ofReal_neg] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with r hr
  exact laplace h u (le_of_lt hr)

end
end SpinGap.Diagonal.Resolution
#print axioms SpinGap.Diagonal.Resolution.law_window
#print axioms SpinGap.Diagonal.Resolution.laplace
#print axioms SpinGap.Diagonal.Resolution.time_derivative
