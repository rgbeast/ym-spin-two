import LocalCriterion
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-! A compact real-time charge commutator implies the Euclidean flux.
Only a weak jump is assumed. Local conservation moves the horizontal
derivative to separated points on the spatial rim, where it is continuous.
The proof never restricts an equal-time distribution to a point. -/
open Set Filter Topology MeasureTheory Metric
open scoped InnerProductSpace
namespace SpinGap.Charge
noncomputable section

def jump (g : ℂ → ℂ) (t x : ℝ) :=
  g (↑x + ↑(-t)*Complex.I) - g (↑x + ↑t*Complex.I)

/-- The two half-strips are independent up to their weak boundary jump.
`d` is the holomorphic derivative away from the real line. Its value
at zero is supplied by the separated lateral flux. `J` is the compact
Euclidean flux with the normalization κ = -1. -/
structure Slice (Q J : ℂ) where
  R : ℝ
  pos : 0 < R
  g : ℂ → ℂ
  d : ℂ → ℂ
  hol : ∀ z : ℂ, z.im ≠ 0 → |z.im| ≤ R → HasDerivAt g (d z) z
  lateral : ContinuousAt d 0
  weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo (-R) R → (∫ x, φ x) = 1 →
    Tendsto (fun t => ∫ x, φ x • jump g t x) (𝓝[>] 0) (𝓝 Q)
  χ : ℝ → ℝ
  smooth : Differentiable ℝ χ
  one : χ =ᶠ[𝓝 0] fun _ => 1
  left : χ (-R) = 0
  right : χ R = 0
  flux : ℝ → ℂ
  continuous : Continuous flux
  sides : ∀ t : ℝ, t ≠ 0 → |t| ≤ R → flux t =
    ↑(deriv χ t) * g (↑t * Complex.I) + ↑(χ t) * (d (↑t * Complex.I) * Complex.I)
  integral : (∫ t in (-R)..R, flux t) = J

namespace Slice
variable {Q J : ℂ} (W : Slice Q J)

def vertical (t : ℝ) : ℂ := ↑(W.χ t) * W.g (↑t * Complex.I)
def horizontal (t x : ℝ) : ℂ := W.g (↑x + ↑t * Complex.I)

lemma vertical_deriv {t : ℝ} (ht : t ≠ 0) (hr : |t| ≤ W.R) :
    HasDerivAt W.vertical (W.flux t) t := by
  have hg := W.hol (↑t * Complex.I) (by simpa using ht) (by simpa using hr)
  have hc : HasDerivAt (fun y : ℂ => W.g (y * Complex.I))
      (W.d (↑t * Complex.I) * Complex.I) (↑t : ℂ) := by
    simpa [Function.comp_def] using hg.comp (↑t : ℂ) ((hasDerivAt_id' (↑t:ℂ)).mul_const Complex.I)
  rw [W.sides t ht hr]
  exact ((W.smooth t).hasDerivAt.ofReal_comp).mul hc.comp_ofReal

lemma horizontal_deriv {t : ℝ} (ht : t ≠ 0) (hr : |t| ≤ W.R) (x : ℝ) :
    HasDerivAt (W.horizontal t) (W.d (↑x + ↑t * Complex.I)) x := by
  have hg := W.hol (↑x + ↑t * Complex.I) (by simpa using ht) (by simpa using hr)
  have hc : HasDerivAt (fun y : ℂ => W.g (y + ↑t * Complex.I))
      (W.d (↑x + ↑t * Complex.I)) (↑x : ℂ) := by
    simpa [Function.comp_def] using hg.comp (↑x : ℂ)
      ((hasDerivAt_id' (↑x:ℂ)).add_const (↑t * Complex.I))
  exact hc.comp_ofReal

lemma jump_cont {t : ℝ} (ht : 0 < t) (hr : t ≤ W.R) : Continuous (jump W.g t) := by
  apply Continuous.sub
  · exact continuous_iff_continuousAt.mpr fun x =>
      (W.horizontal_deriv (neg_ne_zero.mpr ht.ne')
        (by rwa [abs_neg,abs_of_pos ht]) x).continuousAt
  · exact continuous_iff_continuousAt.mpr fun x =>
      (W.horizontal_deriv ht.ne' (by rwa [abs_of_pos ht]) x).continuousAt

/-- Integrate on both sides of the omitted middle interval. -/
lemma split {t : ℝ} (ht : 0 < t) (hr : t ≤ W.R) (hl : W.χ (-t) = 1) (hu : W.χ t = 1) :
    (∫ y in (-W.R)..(-t), W.flux y) + (∫ y in t..W.R, W.flux y) = jump W.g t 0 := by
  have ha : (∫ y in (-W.R)..(-t), W.flux y) = W.vertical (-t) - W.vertical (-W.R) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (W.continuous.intervalIntegrable _ _)
    rw [uIcc_of_le (neg_le_neg hr)]
    intro y hy
    have hy' : y < 0 := hy.2.trans_lt (neg_lt_zero.mpr ht)
    exact W.vertical_deriv hy'.ne (by rw [abs_of_neg hy']; linarith [hy.1])
  have hb : (∫ y in t..W.R, W.flux y) = W.vertical W.R - W.vertical t := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (W.continuous.intervalIntegrable _ _)
    rw [uIcc_of_le hr]
    intro y hy
    have hy' := ht.trans_le hy.1
    exact W.vertical_deriv hy'.ne' (by rw [abs_of_pos hy']; exact hy.2)
  rw [ha,hb]
  simp [vertical,W.left,W.right,hu,hl,jump,sub_eq_add_neg]

theorem axial_limit : Tendsto (fun t => jump W.g t 0) (𝓝[>] 0) (𝓝 J) := by
  have h₁ := (intervalIntegral.integral_hasDerivAt_right
    (W.continuous.intervalIntegrable (-W.R) 0)
    W.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    W.continuous.continuousAt).continuousAt
  have h₂ := (intervalIntegral.integral_hasDerivAt_left
    (W.continuous.intervalIntegrable 0 W.R)
    W.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    W.continuous.continuousAt).continuousAt
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have h := (h₁.tendsto.comp hn).add (h₂.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_add_adjacent_intervals (W.continuous.intervalIntegrable _ _)
    (W.continuous.intervalIntegrable _ _),W.integral] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds W.pos).filter_mono nhdsWithin_le_nhds,
    hn.eventually W.one, W.one.filter_mono nhdsWithin_le_nhds] with t ht hr hl hu
  exact W.split ht hr.le hl hu

/-- The lateral derivative controls both horizontal extrapolations
uniformly down to the omitted interval. -/
theorem horizontal_bound : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ W.R ∧
    ∀ t : ℝ, 0 < t → t ≤ δ → ∀ x : ℝ, |x| ≤ δ →
      ‖jump W.g t x - jump W.g t 0‖ ≤ C * |x| := by
  obtain ⟨r,hr,hb⟩ := Metric.continuousAt_iff.mp W.lateral 1 one_pos
  let δ := min W.R (r/3)
  let B := ‖W.d 0‖ + 1
  have hδ : 0 < δ := lt_min W.pos (by positivity)
  have hR : δ ≤ W.R := min_le_left _ _
  have hd : δ ≤ r/3 := min_le_right _ _
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B+B,δ,add_pos hB hB,hδ,hR,?_⟩
  intro t ht hδt x hx
  have he (s : ℝ) (hs : |s| = t) :
      ‖W.horizontal s x - W.horizontal s 0‖ ≤ B * |x| := by
    have hp : s ≠ 0 := abs_pos.mp (hs.symm ▸ ht)
    have hu : |s| ≤ W.R := hs.le.trans (hδt.trans hR)
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := W.horizontal s)
      (C := B) (fun y _ => (W.horizontal_deriv hp hu y).differentiableAt) ?_
      (convex_Icc (-δ) δ) (show (0 : ℝ) ∈ Icc (-δ) δ by constructor <;> linarith)
      (abs_le.mp hx)
    · simpa [Real.norm_eq_abs] using hh
    intro y hy
    rw [(W.horizontal_deriv hp hu y).deriv]
    have ha : dist (↑y + ↑s * Complex.I) 0 < r := by
      rw [dist_zero_right]
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,hs]
      linarith [abs_le.mpr hy]
    have hn := hb ha
    rw [dist_eq_norm] at hn
    dsimp only [B]
    have hv := norm_add_le (W.d (↑y + ↑s * Complex.I) - W.d 0) (W.d 0)
    rw [sub_add_cancel] at hv
    linarith
  change ‖(W.horizontal (-t) x - W.horizontal t x) -
    (W.horizontal (-t) 0 - W.horizontal t 0)‖ ≤ _
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (he _ (by simp [abs_of_pos ht]))
    (he _ (abs_of_pos ht)))


include W in
/-- Convert the weak jump tested only by smooth unit-mass functions
to the integrated Euclidean flux at real offset zero. -/
theorem identity : J = Q := by
  obtain ⟨C,δ,hC,hδ,hR,hb⟩ := W.horizontal_bound
  by_contra hn
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  let r := min (δ/2) (‖Q-J‖ / (2*C))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hd' : C*r < ‖Q-J‖ := by
    have he := (le_div_iff₀ (show 0 < 2*C by positivity)).mp
      (show r ≤ ‖Q-J‖ / (2*C) from min_le_right _ _)
    linarith
  let p : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ := p.normed volume
  have hs : tsupport φ ⊆ Ioo (-W.R) W.R := by
    intro x hx
    rw [show φ = p.normed volume from rfl,p.tsupport_normed_eq,mem_closedBall,
      dist_zero_right,Real.norm_eq_abs] at hx
    exact abs_lt.mp ((show |x| ≤ r from hx).trans_lt (hrδ.trans_le hR))
  have ht := W.weak φ p.contDiff_normed p.hasCompactSupport_normed hs p.integral_normed
  apply (not_le.mpr hd')
  apply le_of_tendsto (ht.sub W.axial_limit).norm
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with t ht0 htδ
  have hp : 0 < t := ht0
  have hc : ContDiff ℝ ⊤ φ := p.contDiff_normed
  have hi : Integrable φ := hc.continuous.integrable_of_hasCompactSupport
    p.hasCompactSupport_normed
  have hj : Integrable (fun x => φ x • jump W.g t x) :=
    (hc.continuous.smul (W.jump_cont hp (htδ.le.trans hR))).integrable_of_hasCompactSupport
      ((show HasCompactSupport φ from p.hasCompactSupport_normed).smul_right (f' := jump W.g t))
  have hm : (∫ x, φ x • jump W.g t 0) = jump W.g t 0 := by
    rw [integral_smul_const,show (∫ x, φ x) = 1 from p.integral_normed,one_smul]
  have hm' : (∫ x, φ x * (C*r)) = C*r := by
    rw [integral_mul_right,show (∫ x, φ x) = 1 from p.integral_normed,one_mul]
  change ‖(∫ x, φ x • jump W.g t x) - jump W.g t 0‖ ≤ C*r
  conv_lhs => arg 1; rhs; rw [← hm]
  rw [← integral_sub hj (hi.smul_const _),← hm']
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards with x
  by_cases hx : φ x = 0
  · simp [hx]
  have hx' := subset_tsupport φ hx
  rw [show φ = p.normed volume from rfl,p.tsupport_normed_eq,mem_closedBall,
    dist_zero_right,Real.norm_eq_abs] at hx'
  have hu : |x| ≤ r := hx'
  have hf : 0 ≤ φ x := p.nonneg_normed x
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hf]
  exact mul_le_mul_of_nonneg_left ((hb t hp htδ.le x (hu.trans hrδ.le)).trans
    (mul_le_mul_of_nonneg_left hu hC.le)) hf

end Slice
end
end SpinGap.Charge

namespace SpinGap
open Diagonal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Resolution E} {o : Vacuum.State E} {u : E}

/-- Alternative to supplying a Euclidean Ward identity. The local
commutator fixes the weak jump in the real-time boundary values. -/
def SampledWord.of_charge (v : Fin 3 → ℝ → Space3 → ℂ) (spatial : Reflection.Data A v)
    (fourier : ∀ j, Vacuum.FourierData A o (v j))
    (charge : ∀ᶠ s in atTop, ∃ Q J : ℂ, HasDerivAt (fun t => ⟪u,A.U 0 t u⟫_ℂ) (-Q) s ∧
      Nonempty (Charge.Slice Q J) ∧ Nonempty (Flux.ClassicalWard A (fun j => v j s) (-1) J)) :
    SampledWord A o (-1) u := by
  apply SampledWord.of_exact v spatial fourier
  filter_upwards [charge] with s h
  obtain ⟨Q,J,hd,⟨W⟩,hJ⟩ := h
  exact ⟨Q,hd,W.identity ▸ hJ⟩
end
end SpinGap
#print axioms SpinGap.Charge.Slice.vertical_deriv
#print axioms SpinGap.Charge.Slice.horizontal_deriv
#print axioms SpinGap.Charge.Slice.split
#print axioms SpinGap.Charge.Slice.axial_limit
#print axioms SpinGap.Charge.Slice.horizontal_bound
#print axioms SpinGap.Charge.Slice.identity
#print axioms SpinGap.SampledWord.of_charge

namespace SpinGap.Charge
open Diagonal Flux
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E}

/-- An actual local stress reading and one separator. The normalized
flux is a number computed from these data. -/
structure StressReading (A : Resolution E) (v : Fin 3 → Space3 → ℂ) where
  S : Region
  stress : ClassicalStress S.F
  cut : WardCut S.F
  read : ∀ j x, v j x = ∫ t, ↑(Window.η t) * stress.curl j.succ 0 0 (t,x)
  exterior : ∀ a c, Exterior A S.L (stress.curl a 0 c)

variable {v : Fin 3 → Space3 → ℂ}
def StressReading.value (R : StressReading A v) : ℂ :=
  -∑ c, eval (R.cut.grad c) (R.stress.T 0 c)

def StressReading.compact (R : StressReading A v) :
    ClassicalWard A v (-1) R.value where
  S := R.S
  stress := R.stress
  one := ⟨R.cut,by simp [value]⟩
  read := R.read
  exterior := R.exterior

variable [CompleteSpace E] {o : Vacuum.State E} {u : E}

/-- A word with a weak jump at large separations, before the Euclidean
Ward relation has been proved. -/
structure Reading (A : Resolution E) (o : Vacuum.State E) (u : E) where
  a : Fin 3 → ℝ → Space3 → ℂ
  spatial : Reflection.Data A a
  fourier : ∀ j, Vacuum.FourierData A o (a j)
  realTime : ∀ᶠ s in atTop, ∃ (Q : ℂ) (R : StressReading A (fun j => a j s)),
    HasDerivAt (fun t => ⟪u,A.U 0 t u⟫_ℂ) (-Q) s ∧ Nonempty (Slice Q R.value)

def Reading.sampled (W : Reading A o u) : SampledWord A o (-1) u := by
  apply SampledWord.of_charge W.a W.spatial W.fourier
  filter_upwards [W.realTime] with s h
  obtain ⟨Q,R,hq,hw⟩ := h
  exact ⟨Q,R.value,hq,hw,⟨R.compact⟩⟩

/-- The real-time alternative to the local criterion. No equality of
a compact Euclidean stress flux to a derivative is among the fields. -/
structure Data (A : Resolution E) where
  vacuum : Vacuum.State E
  simple : A.SimpleVacuum vacuum
  covariance : A.LawCovariance
  family : Tube.Family E
  analytic : ∀ i, (family.fields i).SectionAnalytic
  patch : ∀ i, Tube.Patch (family.length i)
  samples : ∀ i, Tube.Samples (patch i)
  words : ∀ i k, Nonempty (Reading A vacuum
    ((family.fields i).smeared ((samples i).test k)))

def Data.localData (C : Data A) : LocalData A where
  vacuum := C.vacuum
  simple := C.simple
  covariance := C.covariance
  κ := -1
  nonzero := neg_ne_zero.mpr one_ne_zero
  family := C.family
  analytic := C.analytic
  patch := C.patch
  samples := C.samples
  words := fun i k => (C.words i k).map Reading.sampled

end
end SpinGap.Charge

#print axioms SpinGap.Charge.StressReading.compact
#print axioms SpinGap.Charge.Reading.sampled
#print axioms SpinGap.Charge.Data.localData
