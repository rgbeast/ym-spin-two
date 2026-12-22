import Slab

open Set Filter Topology MeasureTheory
namespace SpinGap
noncomputable section

/-- The energy factor removes any atom at zero. -/
def kernelE (s x : ℝ) := x * Real.exp (-(s*x))

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s b : ℝ}

lemma kernelE_int (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hs : 1 ≤ s) :
    Integrable (kernelE s) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    (show Continuous (kernelE s) by unfold kernelE; fun_prop).aestronglyMeasurable
  filter_upwards [hμ] with x hx
  unfold kernelE
  rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (s*x)]

/-- Localize below u before comparing exponentials. -/
lemma energy_lower (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {u : ℝ} (hu : 0 < μ (Ioo 0 u)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 1 ≤ s →
      Real.exp (-(s*u)) * c ≤ ∫ x, kernelE s x ∂μ := by
  let f := (Ioo 0 u).indicator (fun x : ℝ => x)
  have hi : Integrable f μ := by
    apply (integrable_const (μ := μ) |u|).mono'
      (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ Ioo 0 u
    · simp only [f, indicator_of_mem hx, id_eq, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2.le.trans (le_abs_self _)
    · simp [f, hx]
  have hn : 0 ≤ᶠ[ae μ] f := by
    filter_upwards with x
    exact indicator_nonneg (fun _ hy => hy.1.le) _
  refine ⟨∫ x, f x ∂μ, (integral_pos_iff_support_of_nonneg_ae hn hi).2 ?_, ?_⟩
  · apply hu.trans_le (measure_mono ?_)
    intro x hx
    change f x ≠ 0
    simpa only [f, indicator_of_mem hx] using hx.1.ne'
  intro s hs
  have he := integral_smul (μ := μ) (Real.exp (-(s*u))) f
  simp only [smul_eq_mul] at he
  rw [← he]
  apply integral_mono_ae (hi.const_mul _) (kernelE_int hμ hs)
  filter_upwards [hμ] with x hx
  by_cases h : x ∈ Ioo 0 u
  · simp only [f, indicator_of_mem h, kernelE]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [h.2])) hx
  · simp only [f, indicator_of_not_mem h, mul_zero, kernelE]
    positivity

/-- No positive lower bound on b is needed. -/
theorem ward_origin {g : ℝ → ℂ} {k : ℂ} (hk : k ≠ 0)
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hb : ∀ η : ℝ, 0 < η → 0 < μ (Ioo 0 (b+η)))
    (hw : ∀ᶠ s in atTop, g s = k * (↑(∫ x, kernelE s x ∂μ) : ℂ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, Real.exp (s*(-b-ε)) ≤ ‖g s‖ := by
  intro ε hε
  obtain ⟨c,hc,h⟩ := energy_lower hμ (hb _ (half_pos hε))
  have hp : 0 < ‖k‖*c := mul_pos (norm_pos_iff.mpr hk) hc
  filter_upwards [hw, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (-Real.log (‖k‖*c)/(ε/2))] with s he hs hl
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ Real.exp (Real.log (‖k‖*c) + -(s*(b+ε/2))) :=
      Real.exp_le_exp.2 (by linarith [(div_le_iff₀ (half_pos hε)).mp hl])
    _ = ‖k‖ * (Real.exp (-(s*(b+ε/2))) * c) := by
      rw [Real.exp_add, Real.exp_log hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((h s hs).trans (le_abs_self _)) (norm_nonneg _)

/-- A centered spectral measure and a lower bound on the Ward response. -/
structure WardData (b : ℝ) (g : ℝ → ℂ) where
  energy : Measure ℝ
  finite : IsFiniteMeasure energy
  nonneg : ∀ᵐ x ∂energy, 0 ≤ x
  edge : ∀ η : ℝ, 0 < η → 0 < energy (Ioo 0 (b+η))
  κ : ℂ
  nonzero : κ ≠ 0
  response : ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, Real.exp (-(s*ε)) *
    ‖(2 * Complex.I / κ) * (↑(∫ x, kernelE s x ∂energy) : ℂ)‖ ≤ ‖g s‖

lemma WardData.origin {g : ℝ → ℂ} (w : WardData b g) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, Real.exp (s*(-b-ε)) ≤ ‖g s‖ := by
  letI := w.finite
  intro ε hε
  have hk := div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) w.nonzero
  have ho := ward_origin
    (g := fun s => (2 * Complex.I / w.κ) * (↑(∫ x, kernelE s x ∂w.energy) : ℂ))
    hk w.nonneg w.edge (Filter.Eventually.of_forall fun _ => rfl) _ (half_pos hε)
  refine ((w.response _ (half_pos hε)).and_eventually ho).mono ?_
  rintro s ⟨hr,hl⟩
  apply le_trans _ hr
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (Real.exp_pos (-(s*(ε/2)))).le)
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

/-- Only the longitudinal momentum components are needed. -/
lemma pair_energy {m p r e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f)
    (hp : m^2+p^2 ≤ e^2) (hr : m^2+r^2 ≤ f^2) :
    Real.sqrt (m^2+(p-r)^2/4) ≤ (e+f)/2 := by
  have h : m^2-p*r ≤ e*f := by
    have hsq := mul_le_mul hp hr (by positivity) (sq_nonneg e)
    by_contra! hn
    nlinarith [sq_nonneg (m*(p+r)), mul_self_lt_mul_self (mul_nonneg he hf) hn]
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · nlinarith

lemma transfer_error (m q t : ℝ) :
    Real.sqrt (m^2+q^2/4) ≤ Real.sqrt (m^2+t^2/4) + |q-t|/2 := by
  have ht : |t|/2 ≤ Real.sqrt (m^2+t^2/4) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    nlinarith [sq_abs t]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h := mul_le_mul_of_nonneg_right ht (abs_nonneg (q-t))
  have h' := le_abs_self (t*(q-t))
  rw [abs_mul] at h'
  nlinarith [Real.sq_sqrt (show 0 ≤ m^2+t^2/4 by positivity), sq_abs (q-t)]

/-- Uniform smearing estimate with momentum resolution η. Any lower bound
on the mean intermediate energy in this window can be used. -/
def WindowBound (m : ℝ) (a : ℝ → Space3 → ℂ) : Prop :=
  ∀ S : Set ℝ, IsCompact S → ∀ η : ℝ, 0 < η →
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ q ∈ S, ∀ d : ℝ,
      (∀ p r e f : ℝ, 0 ≤ e → 0 ≤ f → m^2+p^2 ≤ e^2 → m^2+r^2 ≤ f^2 →
        |q-(p-r)| ≤ η → d ≤ (e+f)/2) →
      ‖full a s q‖ ≤ C*s^n * Real.exp (s*(η-d))

theorem rates_of_ward {m : ℝ} {a : ℝ → Space3 → ℂ}
    (w : WardData b (fun s => full a s 0)) (h : WindowBound m a) :
    Rates m b a := by
  refine ⟨?_, w.origin⟩
  intro S hS ε hε
  have hη : 0 < ε/3 := by positivity
  obtain ⟨C,n,_,hb⟩ := h S hS _ hη
  filter_upwards [hb, polynomial C n hη, eventually_ge_atTop (0 : ℝ)] with s hs hp hs0
  intro q hq
  let d := Real.sqrt (m^2+q^2/4) - ε/6
  have hd : ∀ p r e f : ℝ, 0 ≤ e → 0 ≤ f → m^2+p^2 ≤ e^2 → m^2+r^2 ≤ f^2 →
      |q-(p-r)| ≤ ε/3 → d ≤ (e+f)/2 := by
    intro p r e f he hf ha hr ht
    dsimp only [d]
    linarith [transfer_error m q (p-r), pair_energy he hf ha hr]
  apply (hs q hq d hd).trans
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  dsimp only [d]
  nlinarith

namespace Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem ward_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      WindowBound m (fun t => ⇑(a t))) :
    D/2 ≤ m := by
  apply reflected_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,⟨w⟩,hw⟩ := words δ hδ
  exact ⟨b,a,hb,hr,rates_of_ward w hw⟩

end Operator
#print axioms kernelE_int
#print axioms energy_lower
#print axioms ward_origin
#print axioms WardData.origin
#print axioms pair_energy
#print axioms transfer_error
#print axioms rates_of_ward
#print axioms Operator.ward_gap
end
end SpinGap
