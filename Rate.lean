import Energy

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace SpinGap
noncomputable section

/-- A bound with a time-independent prefactor, required only at large
positive times. The Hamiltonian convention here includes no factor of two. -/
def Exponential (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in atTop, f s ≤ c * Real.exp (-(s*d))

/-- The upper bound holds at the edge, while a positive lower bound is
available with each strictly larger exponent. -/
structure Sharp (f : ℝ → ℝ) (d : ℝ) : Prop where
  upper : Exponential f d
  lower : ∀ b : ℝ, d < b → ∃ c : ℝ, 0 < c ∧
    ∀ t : ℝ, 0 ≤ t → c * Real.exp (-(t*b)) ≤ f t

variable {f : ℝ → ℝ} {d : ℝ}

lemma Sharp.pos (h : Sharp f d) {s : ℝ} (hs : 0 ≤ s) : 0 < f s := by
  obtain ⟨c,hc,hl⟩ := h.lower (d+1) (by linarith)
  exact lt_of_lt_of_le (by positivity) (hl s hs)

lemma Exponential.floor (h : Exponential f d) (hp : ∀ t, 0 ≤ t → 0 < f t)
    {b : ℝ} (hb : b < d) : ∀ᶠ s in atTop, b < -Real.log (f s) / s := by
  obtain ⟨c,hc,hu⟩ := h
  filter_upwards [hu,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (Real.log c / (d - b))] with s hs hs' hl
  have he := Real.log_le_log (hp s hs'.le) hs
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  rw [lt_div_iff hs']
  linarith [(div_lt_iff (sub_pos.mpr hb)).mp hl]

theorem Sharp.limit (h : Sharp f d) :
    Tendsto (fun t => -Real.log (f t) / t) atTop (𝓝 d) := by
  refine tendsto_order.mpr ⟨fun _ hb => h.upper.floor (fun _ => h.pos) hb,?_⟩
  intro b hb
  obtain ⟨r,hdr,hrb⟩ := exists_between hb
  obtain ⟨c,hc,hl⟩ := h.lower r hdr
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (-Real.log c / (b-r))] with s hs he
  have h₁ := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hl s hs.le)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at h₁
  rw [div_lt_iff hs]
  linarith [(div_lt_iff (sub_pos.mpr hrb)).mp he]

theorem Sharp.best (h : Sharp f d) {b : ℝ} : Exponential f b ↔ b ≤ d := by
  constructor
  · intro hu
    by_contra! hd
    obtain ⟨r,hdr,hrb⟩ := exists_between hd
    obtain ⟨t,h₁,h₂⟩ := ((hu.floor (fun _ => h.pos) hrb).and
      ((tendsto_order.mp h.limit).2 r hdr)).exists
    exact (not_lt.mpr h₁.le) h₂
  · intro hb
    obtain ⟨c,hc,hu⟩ := h.upper
    refine ⟨c,hc,?_⟩
    filter_upwards [hu,eventually_ge_atTop (0:ℝ)] with s hs he
    exact hs.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hb he))) hc.le)

namespace Diagonal.Resolution
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Resolution E}

/-- Equivalence between vanishing low-energy amplitudes and zero spectral weight. -/
lemma law_zero (h : Measurable A.energy) (u : E) (b : ℝ) :
    A.law u (Iio b) = 0 ↔ A.High b u := by
  have hi : IntegrableOn (fun x => ‖A.ψ u x‖^2) (A.energy ⁻¹' Iio b) A.μ :=
    (A.square u).integrableOn
  have hn : 0 ≤ᶠ[ae (A.μ.restrict (A.energy ⁻¹' Iio b))] (fun x => ‖A.ψ u x‖^2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have iff_zero {x : ℝ} (hx : 0 ≤ x) : x ≤ 0 ↔ x = 0 :=
    ⟨fun h₁ => le_antisymm h₁ hx,fun h₁ => h₁.le⟩
  rw [law_set h u measurableSet_Iio,ENNReal.ofReal_eq_zero,
    iff_zero (integral_nonneg_of_ae hn),integral_eq_zero_iff_of_nonneg_ae hn hi]
  simp only [EventuallyEq,Pi.zero_apply, sq_eq_zero_iff,norm_eq_zero]
  exact ae_restrict_iff' (h measurableSet_Iio)

def correlator (A : Resolution E) (v : E) (t : ℝ) : ℝ := ‖⟪v,A.U 0 t v⟫_ℂ‖

lemma corr_int (h : Measurable A.energy) (u : E) {s : ℝ} (hs : 0 ≤ s) :
    A.correlator u s = ∫ e, Real.exp (-(s*e)) ∂A.law u := by
  rw [correlator,laplace h u hs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]

lemma corr_integrable (h : Measurable A.energy) (u : E) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun e => Real.exp (-(s*e))) (A.law u) := by
  letI := law_finite h u
  apply (integrable_const (μ := A.law u) (1:ℝ)).mono'
    (show Continuous (fun e : ℝ => Real.exp (-(s*e))) by fun_prop).aestronglyMeasurable
  filter_upwards [law_positive h u] with e he
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs he)

lemma corr_upper (h : Measurable A.energy) {u : E} (hsup : A.High d u)
    {s : ℝ} (hs : 0 ≤ s) :
    A.correlator u s ≤ ‖u‖^2 * Real.exp (-(s*d)) := by
  letI := law_finite h u
  have hv : ∀ᵐ e ∂A.law u, d ≤ e := by
    rw [ae_iff]
    simpa only [not_le, Iio] using (law_zero h u d).mpr hsup
  have ht := law_window h u u univ MeasurableSet.univ (by simp)
  rw [corr_int h u hs, ← ht, ← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (corr_integrable h _ hs) (integrable_const _)
  filter_upwards [hv] with e he
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left he hs))

lemma corr_lower (h : Measurable A.energy) (u : E) (b : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (A.law u (Iio b)).toReal * Real.exp (-(s*b)) ≤ A.correlator u s := by
  letI := law_finite h u
  have hi := corr_integrable h u hs
  rw [corr_int h u hs,← smul_eq_mul,← setIntegral_const]
  refine le_trans ?_ (setIntegral_le_integral (s := Iio b) hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le))
  apply integral_mono_ae (integrable_const _) hi.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Iio] with e he
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt he) hs))

/-- The large-time estimate detects the whole open interval. There
is no restriction on point masses at the endpoint. -/
theorem exponential_high (h : Measurable A.energy) (u : E) (d : ℝ) :
    Exponential (A.correlator u) d ↔ A.High d u := by
  constructor
  · rintro ⟨c,hc,he⟩
    have hcut (b : ℝ) (hb : b < d) : A.High b u := by
      apply (law_zero h u b).mp
      by_contra hn
      letI := law_finite h u
      let z := (A.law u (Iio b)).toReal
      have hz : 0 < z := ENNReal.toReal_pos hn (measure_ne_top _ _)
      obtain ⟨s,hs,hs₀,hlarge⟩ := (he.and ((eventually_ge_atTop (0:ℝ)).and
        (eventually_gt_atTop ((Real.log c - Real.log z) / (d-b))))).exists
      have hi : z * Real.exp (-(s*b)) ≤ c * Real.exp (-(s*d)) :=
        (corr_lower h u b hs₀).trans hs
      have he' := Real.log_le_log (mul_pos hz (Real.exp_pos _)) hi
      rw [Real.log_mul hz.ne' (Real.exp_pos _).ne',Real.log_exp,
        Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at he'
      linarith [(div_lt_iff (sub_pos.mpr hb)).mp hlarge]
    have hn : ∀ᵐ x ∂A.μ, ∀ n : ℕ, A.p x 0 < d - 1/(n+1:ℝ) → A.ψ u x = 0 :=
      ae_all_iff.mpr fun n => hcut (d - 1/(n+1:ℝ)) (sub_lt_self _ (by positivity))
    filter_upwards [hn] with x hx hl
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hl)
    exact hx n (by linarith)
  · intro hu
    refine ⟨‖u‖^2 + 1,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact (corr_upper h hu hs).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.exp_pos _).le)

theorem sharp (h : Measurable A.energy) {u : E} (hu : A.High d u)
    (hl : ∀ b : ℝ, d < b → ¬ A.High b u) : Sharp (A.correlator u) d := by
  constructor
  · exact (exponential_high h u d).mpr hu
  · intro b hb
    letI := law_finite h u
    have hn : A.law u (Iio b) ≠ 0 := mt (law_zero h u b).mp (hl b hb)
    exact ⟨_,ENNReal.toReal_pos hn (measure_ne_top _ _),fun _ => corr_lower h u b⟩

end Diagonal.Resolution
end
end SpinGap

#print axioms SpinGap.Sharp.limit
#print axioms SpinGap.Sharp.best
#print axioms SpinGap.Diagonal.Resolution.law_zero
#print axioms SpinGap.Diagonal.Resolution.corr_upper
#print axioms SpinGap.Diagonal.Resolution.corr_lower
#print axioms SpinGap.Diagonal.Resolution.exponential_high
#print axioms SpinGap.Diagonal.Resolution.sharp
