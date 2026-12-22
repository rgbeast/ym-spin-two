import AngularIdentity
import BoxStability

/-! Two autocorrelations at one point and one separation isolate the
spin-two edge. The subtraction is performed on connected functions. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Shear.Point
open FreeScalar Polarization
noncomputable section

lemma projectors00 {M : ℝ} (hM : 0 < M) (k : Space3) :
    Spectrum.sq k ^ 2 = M^4 * (KL.proj (KL.lower (embed (M,k))) (KL.unit 0) (KL.unit 0))^2 ∧
    (2/3) * Spectrum.sq k ^ 2 = M^4 *
      KL.coefficient (KL.lower (embed (M,k))) (KL.unit 0) (KL.unit 0) := by
  have hu : mass2 (KL.lower (embed (M,k))) = M^2 := by
    simp [mass2_eq,KL.lower,embed,energy_sq,Spectrum.sq,Pairing.dot]
    ring
  have he : KL.proj (KL.lower (embed (M,k))) (KL.unit 0) (KL.unit 0) =
      Spectrum.sq k / M^2 := by
    rw [KL.proj,hu]
    simp [KL.pairing,KL.mink,KL.unit,Fin.sum_univ_four,KL.lower,embed,sign,
      ← pow_two,energy_sq]
    field_simp
  rw [KL.coefficient,he]
  constructor <;> field_simp <;> ring

def energyDensity (τ ν : Measure ℝ) (t : ℝ) (k : Space3) :=
  energyPart τ t k + (2/3) * energyPart ν t k

def shear (τ ν : Measure ℝ) (t : ℝ) := ∫ k, density τ ν t k ∂dx
def temporal (τ ν : Measure ℝ) (t : ℝ) := ∫ k, energyDensity τ ν t k ∂dx

/-- The physical separation is t+2. Both inputs are centered. -/
def signal (B C : ℝ → ℝ) (t : ℝ) := 15 * B t - C t

def pure (t : ℝ) (k : Space3) (M : ℝ) :=
  15 * (kernel true t k M - (2/3) * kernel false t k M)
def slice (ν : Measure ℝ) (t : ℝ) (k : Space3) := ∫ M, pure t k M ∂ν
def value (ν : Measure ℝ) (t : ℝ) := ∫ k, slice ν t k ∂dx

variable {ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ] {t D b b' : ℝ}

lemma pure_eq (t : ℝ) (k : Space3) (M : ℝ) :
    pure t k M = 15 * Real.exp (M - (t+2)*energy M k) *
      ((M^4 + M^2*(k.1^2+k.2.1^2))/(4*energy M k)) := by
  simp [pure,kernel,numerator]
  ring

lemma pure_nonneg (t : ℝ) (k : Space3) (M : ℝ) : 0 ≤ pure t k M := by
  rw [pure_eq]
  have he : 0 ≤ energy M k := Real.sqrt_nonneg _
  positivity

lemma pure_pos (t : ℝ) (k : Space3) {M : ℝ} (h : 0 < M) : 0 < pure t k M := by
  rw [pure_eq]
  have he := h.trans_le (energy_floor M k)
  positivity

lemma pure_time (t : ℝ) (k : Space3) (M : ℝ) :
    pure t k M = pure 0 k M * Real.exp (-(t*energy M k)) := by
  rw [pure_eq,pure_eq,mul_right_comm (15 * Real.exp _) _ (Real.exp _),
    mul_assoc 15 _ (Real.exp _),← Real.exp_add]
  congr 3
  ring

lemma pure_int (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (k : Space3) :
    Integrable (pure t k) ν :=
  ((kernel_int true ν ht k).sub ((kernel_int false ν ht k).const_mul _)).const_mul _

lemma slice_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (k : Space3) :
    slice ν t k = 15 * (part true ν t k - (2/3) * part false ν t k) := by
  unfold slice pure
  rw [integral_mul_left,integral_sub (kernel_int true ν ht k)
    ((kernel_int false ν ht k).const_mul _),integral_mul_left]
  rfl

lemma slice_int (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    Integrable (slice ν t) dx := by
  rw [show slice ν t = _ from funext (slice_eq ν ht)]
  exact ((Box.part_int true ν ht).sub ((Box.part_int false ν ht).const_mul _)).const_mul _

lemma slice_nonneg (ν : Measure ℝ) (t : ℝ) (k : Space3) : 0 ≤ slice ν t k :=
  integral_nonneg (pure_nonneg _ _)

/-- Exact scalar cancellation after spatial integration, with no
support restriction on the scalar measure. -/
theorem signal_eq (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    signal (shear τ ν) (temporal τ ν) t = value ν t := by
  obtain ⟨hτ,eτ⟩ := energy_integral τ ht
  obtain ⟨hν,eν⟩ := energy_integral ν ht
  unfold signal shear temporal density energyDensity value
  rw [integral_add (Box.part_int false τ ht) (Box.part_int true ν ht),
    integral_add hτ (hν.const_mul _),integral_mul_left,eτ,eν]
  simp_rw [slice_eq ν ht]
  rw [integral_mul_left,integral_sub (Box.part_int true ν ht)
    ((Box.part_int false ν ht).const_mul _),integral_mul_left]
  ring

lemma upper (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0) :
    Exponential (value ν) D := by
  have ha : ∀ᵐ M ∂ν, M ∉ Ioo 0 D := by simpa [ae_iff] using hz
  have hs : 0 ≤ value ν 0 := integral_nonneg (slice_nonneg ν 0)
  refine ⟨value ν 0 + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  unfold value
  rw [← integral_mul_right]
  apply integral_mono (slice_int _ ht) ((slice_int _ le_rfl).mul_const _)
  intro k
  change slice ν t k ≤ slice ν 0 k * Real.exp (-(t*D))
  unfold slice
  rw [← integral_mul_right]
  refine integral_mono_ae (pure_int ν ht k) ((pure_int ν le_rfl k).mul_const _) ?_
  filter_upwards [hp,ha] with M hm h
  rw [pure_time]
  have hl : D ≤ M := le_of_not_gt fun hg => h ⟨hm,hg⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (hl.trans (energy_floor _ _)) ht))) (pure_nonneg _ _ _)

lemma slice_pos (hl : ν (Ioo 0 b) ≠ 0) (k : Space3) :
    0 < slice (ν.restrict (Ioo 0 b)) 0 k := by
  apply (integral_pos_iff_support_of_nonneg (pure_nonneg 0 k) (pure_int _ le_rfl k)).mpr
  apply lt_of_lt_of_le _ (measure_mono (show Ioo 0 b ⊆ Function.support (pure 0 k) from
    fun M hM => (pure_pos 0 k hM.1).ne'))
  rwa [Measure.restrict_apply_self,pos_iff_ne_zero]

theorem lower (hl : ν (Ioo 0 b') ≠ 0) (hb : b' < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * Real.exp (-(t*b)) ≤ value ν t := by
  let U := active ((b-b')/2)
  let μ := ν.restrict (Ioo 0 b')
  have hu : MeasurableSet U := (active_open _).measurableSet
  have hm : 0 < dx U := by
    apply (active_open _).measure_pos dx
    obtain ⟨a,ha,ha'⟩ := exists_between (show 0 < (b-b')/2 by linarith)
    refine ⟨(0,0,a),?_,?_⟩
    · simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos ha,ha.le] using ha'
    · simp [delta,ha.ne']
  have hpos : 0 < ∫ k in U, slice μ 0 k ∂dx := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (slice_nonneg μ 0))
      (slice_int μ le_rfl).integrableOn).mpr
    apply lt_of_lt_of_le hm
    exact measure_mono (fun k hk => ⟨(slice_pos hl k).ne',hk⟩)
  refine ⟨_,hpos,fun t ht => ?_⟩
  rw [← integral_mul_right]
  apply le_trans _ (setIntegral_le_integral (s := U)
    (slice_int ν ht) (ae_of_all _ (slice_nonneg ν t)))
  refine integral_mono_ae ((slice_int μ le_rfl).integrableOn.mul_const _)
    (slice_int ν ht).integrableOn ?_
  filter_upwards [ae_restrict_mem hu] with k hk
  unfold slice
  rw [← integral_mul_right]
  apply le_trans _ (setIntegral_le_integral (s := Ioo 0 b') (pure_int ν ht k)
    (ae_of_all _ (pure_nonneg t k)))
  apply integral_mono_ae ((pure_int μ le_rfl k).mul_const _) (pure_int μ ht k)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with M hM
  rw [pure_time t]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (active_energy hk hM hb) ht))) (pure_nonneg _ _ _)

theorem sharp (τ : Measure ℝ) [IsFiniteMeasure τ] (hp : ∀ᵐ M ∂ν, 0 < M)
    (hz : ν (Ioo 0 D) = 0) (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) :
    Sharp (signal (shear τ ν) (temporal τ ν)) D := by
  refine ⟨?_,?_⟩
  · obtain ⟨c,hc',hu⟩ := upper hp hz
    refine ⟨c,hc',?_⟩
    filter_upwards [hu,eventually_ge_atTop (0:ℝ)] with t h ht
    rwa [signal_eq τ ν ht]
  · intro b hb
    obtain ⟨b',h₁,h₂⟩ := exists_between hb
    obtain ⟨c,hc',hl⟩ := lower (hc b' h₁) h₂
    refine ⟨c,hc',fun t ht => ?_⟩
    rw [signal_eq τ ν ht]
    exact hl t ht

lemma error {B C B' C' : ℝ → ℝ} {ε : ℝ} (hb : |B t - B' t| ≤ ε)
    (hc : |C t - C' t| ≤ ε) :
    |signal B C t - signal B' C' t| ≤ 16*ε := by
  rw [abs_le] at hb hc ⊢
  unfold signal
  constructor <;> linarith

end
end SpinGap.Shear.Point
#print axioms SpinGap.Shear.Point.projectors00
#print axioms SpinGap.Shear.Point.pure_eq
#print axioms SpinGap.Shear.Point.signal_eq
#print axioms SpinGap.Shear.Point.sharp
#print axioms SpinGap.Shear.Point.error

namespace SpinGap.Shear.Point
noncomputable section

/-- Compatibility with the two connected shell laws at time t+2.
No weighted combination or decay bound occurs in the hypothesis. -/
structure Readings (τ ν : Measure ℝ) (B C : ℝ → ℝ) : Prop where
  shear_eq : ∀ t : ℝ, 0 ≤ t → B t = shear τ ν t
  temporal_eq : ∀ t : ℝ, 0 ≤ t → C t = temporal τ ν t

variable {τ ν : Measure ℝ} {B C : ℝ → ℝ} {t D : ℝ}

lemma Readings.pure_value [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (R : Readings τ ν B C) (ht : 0 ≤ t) :
    signal B C t = value ν t := by
  rw [← signal_eq τ ν ht]
  simp only [signal,R.shear_eq t ht,R.temporal_eq t ht]

lemma Readings.rate [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (R : Readings τ ν B C) (hp : ∀ᵐ M ∂ν, 0 < M)
    (hz : ν (Ioo 0 D) = 0) (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) :
    Sharp (signal B C) D := by
  have hf := sharp τ hp hz hc
  constructor
  · obtain ⟨c,hc',hu⟩ := hf.upper
    refine ⟨c,hc',?_⟩
    filter_upwards [hu,eventually_ge_atTop (0:ℝ)] with t h ht
    rwa [R.pure_value ht,← signal_eq τ ν ht]
  · intro b hb
    obtain ⟨c,hc',hl⟩ := hf.lower b hb
    refine ⟨c,hc',fun t ht => ?_⟩
    rw [R.pure_value ht,← signal_eq τ ν ht]
    exact hl t ht

/-- Only one-sided error control is necessary. B' bounds the shear
from above and C' bounds the energy from below, up to the given error. -/
def Observed (B C B' C' ε : ℝ → ℝ) (D : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ t in atTop, 0 ≤ ε t ∧ B t ≤ B' t + ε t ∧ C' t - ε t ≤ C t ∧
    15*B' t - C' t + 16*ε t ≤ c * Real.exp (-(t*D))

theorem Observed.threshold {d : ℝ} {B' C' ε : ℝ → ℝ}
    (h : Observed B C B' C' ε D) (hf : Sharp (signal B C) d) :
    D ≤ d := by
  obtain ⟨c,hc,ht⟩ := h
  apply hf.sparse.mp
  refine ⟨c,hc,ht.mono ?_⟩
  rintro t ⟨_,hb,he,hε⟩
  unfold signal
  linarith

end
end SpinGap.Shear.Point
#print axioms SpinGap.Shear.Point.Readings.pure_value
#print axioms SpinGap.Shear.Point.Readings.rate
#print axioms SpinGap.Shear.Point.Observed.threshold
