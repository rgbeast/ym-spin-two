import Packet

/-! A fixed momentum test of the undifferentiated shear correlator.
Two momenta related by a coordinate interchange have identical energy.
A signed polynomial combination eliminates all scalar weight. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Shear
open FreeScalar
noncomputable section

def swap13 (k : Space3) : Space3 := (k.2.2,k.2.1,k.1)
def delta (k : Space3) := k.2.2^2 - k.1^2
def contrast (f : Space3 → ℝ) (k : Space3) :=
  delta k * (k.2.2^2 * f k - k.1^2 * f (swap13 k))
def selected (t : ℝ) (k : Space3) (M : ℝ) :=
  contrast (fun y => kernel true t y M) k
def active (r : ℝ) := {k : Space3 | ‖k‖ < r ∧ delta k ≠ 0}
def SeesOrigin (ω : Measure Space3) := ∀ r : ℝ, 0 < r → ω (active r) ≠ 0
def fixed (τ ν : Measure ℝ) (ω : Measure Space3) (t : ℝ) :=
  ∫ k, contrast (density τ ν t) k ∂ω

variable {τ ν : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ν]
  {ω : Measure Space3} [IsProbabilityMeasure ω] {t b b' D : ℝ}

lemma energy_swap (M : ℝ) (k : Space3) : energy M (swap13 k) = energy M k := by
  unfold energy Spectrum.sq Pairing.dot swap13
  congr 1
  dsimp
  ring

theorem cancel_scalar (t : ℝ) (k : Space3) (M : ℝ) :
    contrast (fun y => kernel false t y M) k = 0 := by
  simp only [contrast,kernel,energy_swap]
  simp only [numerator,swap13,Bool.false_eq_true,if_false]
  ring

theorem select_spin (t : ℝ) (k : Space3) (M : ℝ) :
    selected t k M = Real.exp (M - (t+2)*energy M k) *
      ((delta k)^2 * (M^4 + M^2*k.2.1^2) / (4*energy M k)) := by
  simp only [selected,contrast,kernel,energy_swap]
  unfold delta
  simp [numerator,swap13]
  ring

lemma selected_pos (t : ℝ) (k : Space3) (M : ℝ) : 0 ≤ selected t k M := by
  rw [select_spin]
  have he : 0 ≤ energy M k := Real.sqrt_nonneg _
  positivity

lemma selected_strict (t : ℝ) {k : Space3} (hk : delta k ≠ 0) {M : ℝ} (hM : 0 < M) :
    0 < selected t k M := by
  rw [select_spin]
  have he := hM.trans_le (energy_floor M k)
  positivity

lemma selected_time (t : ℝ) (k : Space3) (M : ℝ) :
    selected t k M = selected 0 k M * Real.exp (-(t * energy M k)) := by
  rw [select_spin,select_spin,mul_right_comm (Real.exp _) _ (Real.exp _),← Real.exp_add]
  congr 2
  ring

lemma contrast_int (spin : Bool) (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (k : Space3) :
    Integrable (fun M => contrast (fun y => kernel spin t y M) k) ν :=
  (((kernel_int spin ν ht k).const_mul _).sub
    ((kernel_int spin ν ht (swap13 k)).const_mul _)).const_mul _

lemma contrast_part (spin : Bool) (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (k : Space3) :
    contrast (part spin ν t) k = ∫ M, contrast (fun y => kernel spin t y M) k ∂ν := by
  unfold contrast part
  rw [integral_mul_left,integral_sub ((kernel_int spin ν ht k).const_mul _)
    ((kernel_int spin ν ht (swap13 k)).const_mul _),integral_mul_left,integral_mul_left]

lemma fixed_eq (τ : Measure ℝ) [IsFiniteMeasure τ] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (ω : Measure Space3) (ht : 0 ≤ t) :
    fixed τ ν ω t = ∫ k, contrast (part true ν t) k ∂ω := by
  apply integral_congr_ae
  filter_upwards with k
  have h : contrast (part false τ t) k = 0 := by
    rw [contrast_part false τ ht]
    simp only [cancel_scalar,integral_zero]
  rw [← zero_add (contrast (part true ν t) k),← h]
  unfold contrast density
  ring


lemma contrast_cont {f : Space3 → ℝ} (h : Continuous f) : Continuous (contrast f) := by
  have hr : Continuous swap13 := by unfold swap13; fun_prop
  have hd : Continuous delta := by unfold delta; fun_prop
  unfold contrast
  exact hd.mul (((continuous_snd.comp continuous_snd).pow 2).mul h |>.sub
    ((continuous_fst.pow 2).mul (h.comp hr)))

lemma spatial_int (ν : Measure ℝ) [IsFiniteMeasure ν] (hw : InCube ω) (ht : 0 ≤ t) :
    Integrable (contrast (part true ν t)) ω := by
  have hm : ∀ᵐ k ∂ω, k ∈ Metric.closedBall (0:Space3) 1 := by
    simpa [Metric.mem_closedBall] using (show ∀ᵐ k ∂ω, ‖k‖ ≤ 1 from hw)
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact (contrast_cont (part_cont true ν ht)).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

lemma spatial_pos (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (k : Space3) :
    0 ≤ contrast (part true ν t) k := by
  rw [contrast_part true ν ht]
  exact integral_nonneg (selected_pos t k)

lemma spatial_strict (hl : ν (Ioo 0 b) ≠ 0) {k : Space3} (hk : delta k ≠ 0) :
    0 < contrast (part true (ν.restrict (Ioo 0 b)) 0) k := by
  rw [contrast_part true _ (le_refl 0)]
  apply (integral_pos_iff_support_of_nonneg (selected_pos 0 k) (contrast_int true _ (le_refl 0) k)).mpr
  apply lt_of_lt_of_le _ (measure_mono (show Ioo 0 b ⊆ Function.support (selected 0 k) from
    fun M hM => (selected_strict 0 hk hM.1).ne'))
  rwa [Measure.restrict_apply_self,pos_iff_ne_zero]

lemma active_open (r : ℝ) : IsOpen (active r) := by
  have hd : Continuous delta := by unfold delta; fun_prop
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_ne_fun hd continuous_const)

lemma active_energy {k : Space3} (hk : k ∈ active ((b-b')/2)) {M : ℝ}
    (hM : M ∈ Ioo 0 b') (hb : b' < b) : energy M k ≤ b := by
  let r := (b-b')/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hs : ‖r⁻¹ • k‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hr,inv_mul_le_iff₀ hr,mul_one]
    exact hk.1.le
  have hi := in_range hs hM hb (show |r| ≤ (b-b')/2 from (abs_of_pos hr).le)
  rwa [smul_inv_smul₀ hr.ne'] at hi

/-- The sharp upper bound uses only the spin measure. -/
theorem fixed_upper (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0) : Exponential (fixed τ ν ω) D := by
  have ha : ∀ᵐ M ∂ν, M ∉ Ioo 0 D := by simpa [ae_iff] using hz
  have hs : 0 ≤ fixed τ ν ω 0 := by
    rw [fixed_eq τ ν ω le_rfl]
    exact integral_nonneg (spatial_pos ν le_rfl)
  refine ⟨fixed τ ν ω 0 + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  rw [fixed_eq τ ν ω ht,fixed_eq τ ν ω le_rfl,← integral_mul_right]
  apply integral_mono_ae (spatial_int _ hw ht) ((spatial_int _ hw le_rfl).mul_const _)
  filter_upwards with k
  rw [contrast_part true ν ht,contrast_part true ν le_rfl,← integral_mul_right]
  refine integral_mono_ae (contrast_int true ν ht k) ((contrast_int true ν le_rfl k).mul_const _) ?_
  filter_upwards [hp,ha] with M hm h
  change selected t k M ≤ selected 0 k M * _
  rw [selected_time]
  have hl : D ≤ M := le_of_not_gt fun hg => h ⟨hm,hg⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (hl.trans (energy_floor _ _)) ht))) (selected_pos _ _ _)


theorem fixed_lower (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω) (ho : SeesOrigin ω)
    (hl : ν (Ioo 0 b') ≠ 0) (hb : b' < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * Real.exp (-(t*b)) ≤ fixed τ ν ω t := by
  let U := active ((b-b')/2)
  let μ := ν.restrict (Ioo 0 b')
  have hu : MeasurableSet U := (active_open _).measurableSet
  have hm : ω U ≠ 0 := ho _ (by linarith)
  have hpos : 0 < ∫ k in U, contrast (part true μ 0) k ∂ω := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (spatial_pos μ le_rfl))
      (spatial_int μ hw le_rfl).integrableOn).mpr
    apply lt_of_lt_of_le (pos_iff_ne_zero.mpr hm)
    exact measure_mono (fun k hk => ⟨(spatial_strict hl hk.2).ne',hk⟩)
  refine ⟨_,hpos,fun t ht => ?_⟩
  rw [fixed_eq τ ν ω ht,← integral_mul_right]
  apply le_trans _ (setIntegral_le_integral (s := U)
    (spatial_int ν hw ht) (ae_of_all _ (spatial_pos ν ht)))
  refine integral_mono_ae ((spatial_int μ hw le_rfl).integrableOn.mul_const _)
    (spatial_int ν hw ht).integrableOn ?_
  filter_upwards [ae_restrict_mem hu] with k hk
  rw [contrast_part true μ le_rfl,contrast_part true ν ht,← integral_mul_right]
  apply le_trans _ (setIntegral_le_integral (s := Ioo 0 b') (contrast_int true ν ht k)
    (ae_of_all _ (selected_pos t k)))
  apply integral_mono_ae ((contrast_int true μ le_rfl k).mul_const _)
    (contrast_int true μ ht k)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with M hM
  change selected 0 k M * _ ≤ selected t k M
  rw [selected_time t]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (active_energy hk hM hb) ht))) (selected_pos _ _ _)

theorem fixed_sharp (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω) (ho : SeesOrigin ω)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0)
    (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) : Sharp (fixed τ ν ω) D := by
  refine ⟨fixed_upper τ hw hp hz,?_⟩
  intro b hb
  obtain ⟨b',h₁,h₂⟩ := exists_between hb
  exact fixed_lower τ hw ho (hc b' h₁) h₂

end
end SpinGap.Shear

#print axioms SpinGap.Shear.cancel_scalar
#print axioms SpinGap.Shear.select_spin
#print axioms SpinGap.Shear.fixed_eq
#print axioms SpinGap.Shear.fixed_upper
#print axioms SpinGap.Shear.fixed_lower
#print axioms SpinGap.Shear.fixed_sharp

namespace SpinGap.Shear
open scoped ENNReal
noncomputable section

/-- The norm here is the product maximum, so the ball is the cube (-1,1)³. -/
def cube : Set Space3 := Metric.ball 0 1
def uniform : Measure Space3 := (dx cube)⁻¹ • dx.restrict cube

lemma cube_open : IsOpen cube := Metric.isOpen_ball

lemma cube_pos : 0 < dx cube :=
  cube_open.measure_pos dx ⟨0,Metric.mem_ball_self zero_lt_one⟩

lemma cube_finite : dx cube < ⊤ :=
  lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) measure_closedBall_lt_top

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel cube_pos.ne' cube_finite.ne

lemma uniform_inside : InCube uniform := by
  apply ae_smul_measure
  filter_upwards [ae_restrict_mem cube_open.measurableSet] with k hk
  exact le_of_lt (by simpa [cube,Metric.mem_ball] using hk)

lemma uniform_pos {s : Set Space3} (hs : IsOpen s) (hn : (s ∩ cube).Nonempty) : 0 < uniform s := by
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hs.measurableSet]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr cube_finite.ne)
    ((hs.inter cube_open).measure_pos _ hn).ne'

theorem uniform_sees : SeesOrigin uniform := by
  intro r hr
  apply (uniform_pos (active_open r) _).ne'
  obtain ⟨a,ha,hb⟩ := exists_between (lt_min hr zero_lt_one)
  have h : ‖((0,0,a) : Space3)‖ = a := by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos ha,ha.le]
  refine ⟨(0,0,a),⟨h.trans_lt (lt_min_iff.mp hb).1,?_⟩,?_⟩
  · simp [delta,ha.ne']
  · rw [cube,Metric.mem_ball,dist_zero_right,h]
    exact (lt_min_iff.mp hb).2

lemma uniform_int {f : Space3 → ℝ} (hf : Continuous f) : Integrable f uniform := by
  have hm : ∀ᵐ k ∂uniform, k ∈ Metric.closedBall (0:Space3) 1 := by
    simpa [Metric.mem_closedBall] using (show ∀ᵐ k ∂uniform, ‖k‖ ≤ 1 from uniform_inside)
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem uniform_mixed : 0 < ∫ k : Space3, k.1^2 * k.2.1^2 ∂uniform := by
  let f := fun k : Space3 => k.1^2 * k.2.1^2
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hn : 0 ≤ f := fun k => by dsimp [f]; positivity
  apply (integral_pos_iff_support_of_nonneg hn (uniform_int hc)).mpr
  apply uniform_pos (isOpen_ne_fun hc continuous_const)
  refine ⟨(1/2,1/2,0),?_,?_⟩
  · norm_num [f]
  · norm_num [cube,Metric.mem_ball,Prod.norm_def,Real.norm_eq_abs]

lemma swap_preserves : MeasurePreserving swap13 dx dx := by
  let a : Measure ℝ := volume
  have h₁ : MeasurePreserving Prod.swap (a.prod (a.prod a)) ((a.prod a).prod a) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h₂ : MeasurePreserving Prod.swap (a.prod a) (a.prod a) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h₃ : MeasurePreserving MeasurableEquiv.prodAssoc ((a.prod a).prod a) (a.prod (a.prod a)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable,Measure.prodAssoc_prod⟩
  exact h₃.comp ((h₂.prod (MeasurePreserving.id a)).comp h₁)

lemma swap_uniform : MeasurePreserving swap13 uniform uniform := by
  have h : swap13 ⁻¹' cube = cube := by
    ext k
    simp only [cube,mem_preimage,Metric.mem_ball,dist_zero_right,swap13,Prod.norm_def,max_lt_iff]
    tauto
  have hh := swap_preserves.restrict_preimage cube_open.measurableSet
  rw [h] at hh
  exact ⟨swap_preserves.measurable,by rw [uniform,Measure.map_smul,hh.map_eq]⟩

/-- One signed weight on one fixed cube gives a positive spectral reading. -/
def weighted (τ ν : Measure ℝ) (t : ℝ) :=
  2 * ∫ k, delta k * k.2.2^2 * density τ ν t k ∂uniform

theorem uniform_eq (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 ≤ t) : weighted τ ν t = fixed τ ν uniform t := by
  let f := fun k => delta k * k.2.2^2 * density τ ν t k
  have hc : Continuous (density τ ν t) := (part_cont false τ ht).add (part_cont true ν ht)
  have hf : Continuous f := by dsimp [f,delta]; fun_prop
  have hs : (∫ k, f (swap13 k) ∂uniform) = ∫ k, f k ∂uniform := by
    rw [← integral_map swap_uniform.measurable.aemeasurable hf.aestronglyMeasurable,swap_uniform.map_eq]
  change 2 * (∫ k, f k ∂uniform) = _
  rw [two_mul]
  conv_lhs => rhs; rw [← hs]
  rw [← integral_add]
  · apply integral_congr_ae
    filter_upwards with k
    simp only [contrast,delta,f,swap13]
    ring
  · exact uniform_int hf
  · exact uniform_int (hf.comp (show Continuous swap13 by unfold swap13; fun_prop))

end
end SpinGap.Shear

#print axioms SpinGap.Shear.uniform_inside
#print axioms SpinGap.Shear.uniform_sees
#print axioms SpinGap.Shear.uniform_mixed
#print axioms SpinGap.Shear.swap_uniform
#print axioms SpinGap.Shear.uniform_eq

namespace SpinGap.Shear

theorem weighted_sharp (τ : Measure ℝ) [IsFiniteMeasure τ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {D : ℝ} (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0)
    (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) : Sharp (weighted τ ν) D := by
  have he := fixed_sharp τ uniform_inside uniform_sees hp hz hc
  constructor
  · obtain ⟨c,hc',hc''⟩ := he.upper
    refine ⟨c,hc',?_⟩
    filter_upwards [hc'',eventually_ge_atTop (0:ℝ)] with t h ht
    rw [uniform_eq τ ν ht]
    exact h
  · intro b hb
    obtain ⟨c,hc',hc''⟩ := he.lower b hb
    refine ⟨c,hc',fun t ht => ?_⟩
    rw [uniform_eq τ ν ht]
    exact hc'' t ht

end SpinGap.Shear

#print axioms SpinGap.Shear.weighted_sharp
