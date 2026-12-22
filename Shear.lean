import KallenLehmann
import ScalarPair

/-! An undifferentiated spatial shear measurement. The point measurement
suffices for a gap. Normalized spatial momentum averaging selects the
spin-two mass law exactly in the limit of zero width. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace SpinGap
open Polarization Diagonal FreeScalar
open Profile (Four)
noncomputable section

namespace KL

lemma shear_coeff (p : Momentum) :
    coefficient p (unit 1) (unit 2) =
      1/2 + ((p 1)^2 + (p 2)^2) / (2 * mass2 p) +
        2 * ((p 1)^2 * (p 2)^2) / (3 * mass2 p ^ 2) := by
  simp [coefficient,proj,pairing,mink,unit,Fin.sum_univ_four,sign]
  ring

lemma shear_pos {p : Momentum} (hp : 0 < mass2 p) :
    0 < coefficient p (unit 1) (unit 2) := by
  rw [shear_coeff]
  positivity

lemma read_shear (t : Tensor) : read t (unit 1) (unit 2) = t 1 2 := by
  have cast (h : Prop) [Decidable h] (x : ℝ) :
      (↑(if h then x else 0 : ℝ) : ℂ) = if h then ↑x else 0 := by split <;> simp
  simp [read,unit,cast,mul_ite,ite_mul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Resolution E} {ρ σ : Measure Four} {B : Set Four}

lemma Law.shear_zero (L : Law A ρ σ) (hB : MeasurableSet B)
    (h : ∀ᵐ x ∂A.μ, A.momentum x ∈ B → A.t x 1 2 = 0) : σ B = 0 := by
  have hz := (strength_zero (A := A) hB (read_meas (a := fun _ => unit 1)
    continuous_const (unit 2))).mpr (h.mono fun x hx hb _ => (read_shear _).trans (hx hb))
  rw [L.diagonal _ continuous_const _ _ hB,add_eq_zero] at hz
  have hm : Measurable (fun q =>
      ENNReal.ofReal (coefficient (lower q) (unit 1) (unit 2))) := by
    have hl (i) := (continuous_apply i |>.comp lower_continuous).measurable
    have hu := invariant_continuous.measurable
    simp_rw [shear_coeff]
    exact ((measurable_const.add ((((hl 1).pow_const 2).add
      ((hl 2).pow_const 2)).div (measurable_const.mul hu))).add
      ((measurable_const.mul (((hl 1).pow_const 2).mul ((hl 2).pow_const 2))).div
        (measurable_const.mul (hu.pow_const 2)))).ennreal_ofReal
  have he := (setLIntegral_eq_zero_iff hB hm).mp hz.2
  have hn : ∀ᵐ q ∂σ, q ∉ B := by
    filter_upwards [L.timelike,he] with q hq he hb
    exact (ENNReal.ofReal_pos.mpr (shear_pos hq)).ne' (he hb)
  simpa [ae_iff] using hn

/-- The measured field is T₁₂ itself. Contributions from scalars are allowed. -/
structure ShearPoint (A : Resolution E) (a : ℝ) (v : E) : Prop where
  time : 0 < a
  amplitude : ∀ᵐ x ∂A.μ, A.ψ v x = Real.exp (-(a*A.energy x)) • A.t x 1 2

lemma Law.shear_floor (L : Law A ρ σ) {a d : ℝ} {v : E} (P : ShearPoint A a v)
    (hd : 0 < d) (h : Exponential (A.correlator v) d) : A.CurlFloor d := by
  have hv := (Resolution.exponential_high (A.momentum_meas 0) v d).mp h
  have hb : MeasurableSet {q : Four | q.1 < d} :=
    (isOpen_lt continuous_fst continuous_const).measurableSet
  have hz : σ {q | q.1 < d} = 0 := by
    apply L.shear_zero hb
    filter_upwards [P.amplitude,hv] with x hp hx he
    have hz := hx he
    rw [hp] at hz
    exact (smul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
  filter_upwards [L.absent hb hz,A.physical] with x hx hp he
  exact hp.edge hd (fun hs => (hx hs he).elim) he

end KL

namespace Shear

/-- Numerators with the common M⁴ denominator absorbed in the measures.
The false branch also describes a possible massless scalar atom. -/
def numerator (spin : Bool) (M : ℝ) (k : Space3) : ℝ :=
  if spin then M^4/2 + M^2 * (k.1^2 + k.2.1^2)/2 + 2*(k.1^2*k.2.1^2)/3
  else k.1^2*k.2.1^2

def kernel (spin : Bool) (t : ℝ) (k : Space3) (M : ℝ) :=
  Real.exp (M - (t+2)*energy M k) * (numerator spin M k / (2*energy M k))

lemma numerator_pos (spin : Bool) (M : ℝ) (k : Space3) : 0 ≤ numerator spin M k := by
  unfold numerator
  split <;> positivity

lemma numerator_bound (spin : Bool) (M : ℝ) (k : Space3) :
    numerator spin M k ≤ 2*(energy M k)^4 := by
  rw [show energy M k ^ 4 = ((energy M k)^2)^2 by ring,energy_sq]
  unfold numerator Spectrum.sq Pairing.dot
  split <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

lemma cubic (e : ℝ) (h : 0 ≤ e) : Real.exp (-e) * e^3 ≤ 27 := by
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have he : Real.exp e = Real.exp (e/3)^3 := by
    rw [pow_succ,pow_two,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]
  have ha : e ≤ 3 * Real.exp (e/3) := by linarith [Real.add_one_le_exp (e/3)]
  have hb := pow_le_pow_left h ha 3
  rw [mul_pow] at hb
  linarith

lemma kernel_pos (spin : Bool) (t : ℝ) (k : Space3) (M : ℝ) :
    0 ≤ kernel spin t k M := by
  have hp := numerator_pos spin M k
  have he : 0 ≤ energy M k := Real.sqrt_nonneg _
  unfold kernel
  positivity

lemma kernel_small (spin : Bool) {t : ℝ} (ht : 0 ≤ t) (k : Space3) (M : ℝ) :
    ‖kernel spin t k M‖ ≤ Real.exp (-(energy M k)) * (energy M k)^3 := by
  have he : 0 ≤ energy M k := Real.sqrt_nonneg _
  have hle : numerator spin M k / (2*energy M k) ≤ energy M k ^ 3 := by
    rcases he.eq_or_lt with hh | hh
    · simp [← hh]
    rw [div_le_iff₀ (by positivity : 0 < 2 * energy M k)]
    exact (numerator_bound spin M k).trans (by ring_nf; exact le_rfl)
  rw [Real.norm_of_nonneg (kernel_pos _ _ _ _),kernel]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [energy_floor M k]))
    hle (div_nonneg (numerator_pos _ _ _) (by positivity)) (Real.exp_pos _).le

lemma kernel_bound (spin : Bool) {t : ℝ} (ht : 0 ≤ t) (k : Space3) (M : ℝ) :
    ‖kernel spin t k M‖ ≤ 27 :=
  (kernel_small spin ht k M).trans (cubic _ (Real.sqrt_nonneg _))

lemma energy_joint : Continuous (fun x : ℝ × Space3 => energy x.1 x.2) := by
  unfold energy Spectrum.sq Pairing.dot
  fun_prop

lemma kernel_meas (spin : Bool) (t : ℝ) (k : Space3) :
    Measurable (kernel spin t k) := by
  have hm : Measurable (fun m => energy m k) :=
    (energy_joint.comp (continuous_id.prod_mk continuous_const)).measurable
  unfold kernel numerator
  split <;> fun_prop

lemma kernel_cont (spin : Bool) {t : ℝ} (ht : 0 ≤ t) (M : ℝ) :
    Continuous (fun k => kernel spin t k M) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  have he := energy_cont M
  have he' : 0 ≤ energy M k := Real.sqrt_nonneg _
  rcases he'.eq_or_lt with hz|hp
  · have hf : kernel spin t k M = 0 := by simp [kernel,← hz]
    rw [ContinuousAt,hf]
    have hg : Continuous (fun v => Real.exp (-(energy M v)) * energy M v ^ 3) :=
      he.neg.rexp.mul (he.pow 3)
    have hl := hg.continuousAt (x := k)
    rw [ContinuousAt,← hz] at hl
    norm_num at hl
    exact squeeze_zero_norm' (Eventually.of_forall fun v => kernel_small spin ht v M) hl
  have hn : Continuous (fun v : Space3 => numerator spin M v) := by
    unfold numerator
    split <;> fun_prop
  exact (continuous_const.sub (continuous_const.mul he)).rexp.continuousAt.mul
    (hn.continuousAt.div (continuous_const.mul he).continuousAt (by positivity : 2 * energy M k ≠ 0))


def part (spin : Bool) (ν : Measure ℝ) (t : ℝ) (k : Space3) :=
  ∫ M, kernel spin t k M ∂ν

def density (τ ν : Measure ℝ) (t : ℝ) (k : Space3) :=
  part false τ t k + part true ν t k

/-- Average the spatial momentum density against the scaled law of k.
For a normalized uniform cube this is the mean over the shrinking cube. -/
def average (τ ν : Measure ℝ) (ω : Measure Space3) (t r : ℝ) :=
  ∫ k, density τ ν t (r • k) ∂ω

def weight (M : ℝ) := Real.exp (-M) * (M^3/4)
def rest (ν : Measure ℝ) (t : ℝ) := ∫ M, weight M * Real.exp (-(t*M)) ∂ν

variable {t : ℝ} {τ ν : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    {ω : Measure Space3} [IsProbabilityMeasure ω]

lemma part_cont (spin : Bool) (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    Continuous (part spin ν t) :=
  continuous_of_dominated (bound := fun _ => 27) (F := kernel spin t)
    (fun k => (kernel_meas spin t k).aestronglyMeasurable)
    (fun k => ae_of_all _ (kernel_bound spin ht k))
    (integrable_const _) (ae_of_all _ (kernel_cont spin ht))

lemma part_bound (spin : Bool) (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (k : Space3) :
    ‖part spin ν t k‖ ≤ 27 * (ν univ).toReal :=
  norm_integral_le_of_norm_le_const (ae_of_all _ (kernel_bound spin ht k))

omit [IsFiniteMeasure τ] [IsFiniteMeasure ν] in
lemma at_rest {M : ℝ} (hM : 0 < M) (t : ℝ) :
    kernel true t 0 M = weight M * Real.exp (-(t*M)) := by
  have he : energy M 0 = M := by
    simp [energy,Spectrum.sq,Pairing.dot,Real.sqrt_sq hM.le]
  rw [kernel,he,weight]
  have h : Real.exp (M-(t+2)*M) = Real.exp (-M)*Real.exp (-(t*M)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  simp [numerator]
  field_simp
  ring

omit [IsFiniteMeasure τ] [IsFiniteMeasure ν] in
theorem density_zero (τ : Measure ℝ) (hp : ∀ᵐ M ∂ν, 0 < M) (t : ℝ) :
    density τ ν t 0 = rest ν t := by
  have he : part false τ t 0 = 0 := by simp [part,kernel,numerator]
  rw [density,he,zero_add]
  exact integral_congr_ae (hp.mono fun _ h => at_rest h t)

lemma average_cont (ht : 0 ≤ t) : Continuous (average τ ν ω t) := by
  have hc : Continuous (density τ ν t) := (part_cont false τ ht).add (part_cont true ν ht)
  apply continuous_of_dominated (F := fun (r : ℝ) (k : Space3) => density τ ν t (r • k))
    (bound := fun _ => 27*(τ univ).toReal + 27*(ν univ).toReal)
  · intro r
    exact (hc.comp (continuous_const.smul continuous_id)).aestronglyMeasurable
  · intro r
    filter_upwards with k
    exact (norm_add_le _ _).trans (add_le_add (part_bound false τ ht _) (part_bound true ν ht _))
  · exact integrable_const _
  · filter_upwards with k
    exact hc.comp (continuous_id.smul continuous_const)

/-- There is no exchange of the large-time and small-width limits. -/
theorem average_tendsto (τ : Measure ℝ) [IsFiniteMeasure τ]
    (ω : Measure Space3) [IsProbabilityMeasure ω] (hp : ∀ᵐ M ∂ν, 0 < M) (ht : 0 ≤ t) :
    Tendsto (average τ ν ω t) (𝓝[>] 0) (𝓝 (rest ν t)) := by
  have he : average τ ν ω t 0 = rest ν t := by
    simp [average,density_zero τ hp]
  rw [← he]
  exact (average_cont ht).continuousAt.continuousWithinAt

lemma rest_int (hp : ∀ᵐ M ∂ν, 0 < M) (ht : 0 ≤ t) :
    Integrable (fun M => weight M * Real.exp (-(t*M))) ν := by
  have h := (integrable_const (μ := ν) (27:ℝ)).mono' (kernel_meas true t 0).aestronglyMeasurable
    (ae_of_all _ (kernel_bound true ht 0))
  exact h.congr (hp.mono fun M hM => at_rest hM t)

lemma weight_int (hp : ∀ᵐ M ∂ν, 0 < M) : Integrable weight ν := by
  simpa using rest_int hp (le_refl 0)

lemma weight_pos {M : ℝ} (hp : 0 < M) : 0 < weight M := by
  unfold weight
  positivity

lemma rest_upper {D : ℝ} (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0) :
    Exponential (rest ν) D := by
  have hi := weight_int hp
  have h0 : 0 ≤ ∫ M, weight M ∂ν :=
    integral_nonneg_of_ae (hp.mono fun _ h => (weight_pos h).le)
  have he : ∀ᵐ M ∂ν, M ∉ Ioo 0 D := by simpa [ae_iff] using hz
  refine ⟨(∫ M, weight M ∂ν) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.exp_pos _).le)
  rw [← integral_mul_right]
  apply integral_mono_ae (rest_int hp hs) (hi.mul_const _)
  filter_upwards [hp,he] with M hM hn
  have hl : D ≤ M := le_of_not_gt fun h => hn ⟨hM,h⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hl hs))) (weight_pos hM).le

lemma rest_lower {b : ℝ} (hp : ∀ᵐ M ∂ν, 0 < M) (hb : ν (Ioo 0 b) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s → c * Real.exp (-(s*b)) ≤ rest ν s := by
  have hi := weight_int hp
  have hpos : ∀ᵐ M ∂ν.restrict (Ioo 0 b), 0 < weight M :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h => weight_pos h.1
  have hnn := hpos.mono fun _ h => h.le
  have hn : (∫ M in Ioo 0 b, weight M ∂ν) ≠ 0 := by
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi.integrableOn).mp he
    have he' : ∀ᵐ M ∂ν, M ∉ Ioo 0 b := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hz] with M h hM
      exact (weight_pos hM.1).ne' (h hM)
    exact hb (by simpa [ae_iff] using he')
  refine ⟨_,lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm hn),fun s hs => ?_⟩
  have hs' := rest_int hp hs
  refine le_trans ?_ (setIntegral_le_integral (s := Ioo 0 b) hs'
    (hp.mono fun _ h => mul_nonneg (weight_pos h).le (Real.exp_pos _).le))
  rw [← integral_mul_right]
  apply integral_mono_ae (hi.integrableOn.mul_const _) hs'.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with M hM
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hM.2.le hs))) (weight_pos hM.1).le

/-- A positive mass shell with conventional spatial momentum coordinates. -/
def embed (x : ℝ × Space3) : Four := (energy x.1 x.2,x.2)
def undo (x : ℝ × Space3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp x.1 * x.1^4 / (2 * energy x.1 x.2))
def slice (B : Set Four) (M : ℝ) := ∫⁻ k, (embed ⁻¹' B).indicator undo (M,k) ∂dx

/-- The measure ν is the spin-two shell coefficient weighted by
exp(-M)/M⁴. The shell measure d³k/(2E) appears explicitly in undo. -/
structure ShellLaw (σ : Measure Four) (ν : Measure ℝ) : Prop where
  positive : ∀ᵐ M ∂ν, 0 < M
  shells : ∀ B : Set Four, MeasurableSet B → σ B = ∫⁻ M, slice B M ∂ν

lemma embed_mass {M : ℝ} (hM : 0 < M) (k : Space3) :
    KL.mass (embed (M,k)) = M := by
  have he : mass2 (KL.lower (embed (M,k))) = M^2 := by
    simp [mass2_eq,KL.lower,embed,energy_sq,Spectrum.sq,Pairing.dot]
    ring
  rw [KL.mass,he,Real.sqrt_sq hM.le]

/-- At timelike momentum the two numerator polynomials reproduce the
diagonal Källén–Lehmann coefficients, after absorbing M⁻⁴. -/
lemma projectors {M : ℝ} (hM : 0 < M) (k : Space3) :
    numerator false M k = M^4 * (KL.proj (KL.lower (embed (M,k))) (KL.unit 1) (KL.unit 2))^2 ∧
    numerator true M k = M^4 *
      KL.coefficient (KL.lower (embed (M,k))) (KL.unit 1) (KL.unit 2) := by
  have hu : mass2 (KL.lower (embed (M,k))) = M^2 := by
    simp [mass2_eq,KL.lower,embed,energy_sq,Spectrum.sq,Pairing.dot]
    ring
  rw [KL.shear_coeff,KL.proj,hu]
  simp [numerator,KL.pairing,KL.mink,KL.unit,Fin.sum_univ_four,KL.lower,embed]
  constructor <;> field_simp <;> ring



lemma slice_meas {B : Set Four} (hB : MeasurableSet B) : Measurable (slice B) := by
  have he : Continuous embed := energy_joint.prod_mk continuous_snd
  have hu : Measurable undo :=
    ((measurable_fst.exp.mul (measurable_fst.pow_const 4)).div
      (measurable_const.mul energy_joint.measurable)).ennreal_ofReal
  exact (hu.indicator (he.measurable hB)).lintegral_prod_right'

lemma slice_zero (S : Set ℝ) {M : ℝ} (hM : 0 < M) :
    slice (KL.mass ⁻¹' S) M = 0 ↔ M ∉ S := by
  have hm (k : Space3) : (M,k) ∈ embed ⁻¹' (KL.mass ⁻¹' S) ↔ M ∈ S := by
    simp only [mem_preimage,embed_mass hM]
  constructor
  · intro he hin
    have hpos (k : Space3) : 0 < undo (M,k) :=
      ENNReal.ofReal_pos.mpr (div_pos (mul_pos (Real.exp_pos _) (by positivity))
        (mul_pos two_pos (hM.trans_le (energy_floor _ _))))
    have hs : slice (KL.mass ⁻¹' S) M = ∫⁻ k, undo (M,k) ∂dx :=
      lintegral_congr (fun k => indicator_of_mem ((hm k).mpr hin) _)
    have hu : Measurable (fun k => undo (M,k)) := by
      simp only [undo]
      exact (measurable_const.div (measurable_const.mul (energy_cont M).measurable)).ennreal_ofReal
    rw [hs,lintegral_eq_zero_iff hu] at he
    have hv : 0 < dx univ := isOpen_univ.measure_pos dx Set.univ_nonempty
    change ∀ᵐ k ∂dx, undo (M,k) = 0 at he
    rw [ae_iff] at he
    exact hv.ne' (measure_mono_null (fun k _ => (hpos k).ne') he)
  · intro hn
    have hs (k : Space3) : (M,k) ∉ embed ⁻¹' (KL.mass ⁻¹' S) := mt (hm k).mp hn
    simp [slice,indicator_of_not_mem (hs _)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Resolution E} {ρ σ : Measure Four}

omit [IsFiniteMeasure ν] in
lemma ShellLaw.mass_zero (H : ShellLaw σ ν) {S : Set ℝ} (hS : MeasurableSet S) :
    σ (KL.mass ⁻¹' S) = 0 ↔ ν S = 0 := by
  have hm := KL.mass_continuous.measurable hS
  rw [H.shells _ hm,lintegral_eq_zero_iff (slice_meas hm)]
  constructor
  · intro he
    have hn : ∀ᵐ M ∂ν, M ∉ S := by
      filter_upwards [he,H.positive] with M h hM
      exact (slice_zero S hM).mp h
    simpa [ae_iff] using hn
  · intro hz
    have hn : ∀ᵐ M ∂ν, M ∉ S := by simpa [ae_iff] using hz
    filter_upwards [hn,H.positive] with M h hM
    exact (slice_zero S hM).mpr h

lemma ShellLaw.sharp [CompleteSpace E] [Nontrivial E] (H : ShellLaw σ ν)
    (L : KL.Law A ρ σ) (T : Theory A) (hne : A.states.Nonempty) :
    Sharp (rest ν) A.spinEdge := by
  have ha := T.attained hne
  have he (b : ℝ) : ν (Ioo 0 b) = 0 ↔ A.σ₂ (Ioo 0 b) = 0 :=
    (H.mass_zero measurableSet_Ioo).symm.trans (L.mass_zero measurableSet_Ioo).symm
  refine ⟨rest_upper H.positive ((he _).mpr ((A.spin_threshold ha.1.1).mpr ha.1.2)),
    fun b hb => rest_lower H.positive ?_⟩
  intro hz
  have hp := ha.1.1.trans hb.le
  exact (not_le.mpr hb) (ha.2 ⟨hp,(A.spin_threshold hp).mp ((he _).mp hz)⟩)

end Shear
end
end SpinGap

#print axioms SpinGap.KL.shear_coeff
#print axioms SpinGap.KL.Law.shear_zero
#print axioms SpinGap.KL.Law.shear_floor
#print axioms SpinGap.Shear.kernel_bound
#print axioms SpinGap.Shear.kernel_cont
#print axioms SpinGap.Shear.density_zero
#print axioms SpinGap.Shear.average_tendsto
#print axioms SpinGap.Shear.rest_upper
#print axioms SpinGap.Shear.rest_lower
#print axioms SpinGap.Shear.ShellLaw.mass_zero
#print axioms SpinGap.Shear.ShellLaw.sharp
#print axioms SpinGap.Shear.projectors
