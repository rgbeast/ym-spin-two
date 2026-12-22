import Shear

/-! The shear criterion for a single family of finite resolution
measurements. The width may depend on time. The cubic power corresponds
to the massless longitudinal shell in three spatial dimensions. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Shear
open FreeScalar
noncomputable section

def measured (τ ν : Measure ℝ) (ω : Measure Space3) (r : ℝ → ℝ) (t : ℝ) :=
  average τ ν ω t (r t)

def InCube (ω : Measure Space3) : Prop := ∀ᵐ k ∂ω, ‖k‖ ≤ 1

variable {τ ν : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    {ω : Measure Space3} [IsProbabilityMeasure ω] {t r D b b' : ℝ}

lemma split_time (spin : Bool) (t : ℝ) (k : Space3) (M : ℝ) :
    kernel spin t k M = kernel spin 0 k M * Real.exp (-(t * energy M k)) := by
  unfold kernel
  rw [mul_right_comm (Real.exp _) _ (Real.exp _),← Real.exp_add]
  congr 2
  ring

lemma coord_bounds {k : Space3} (h : ‖k‖ ≤ 1) (r : ℝ) :
    |(r • k).1| ≤ |r| ∧ |(r • k).2.1| ≤ |r| ∧ |(r • k).2.2| ≤ |r| := by
  have hn : ‖r • k‖ ≤ |r| := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left h (abs_nonneg r)
  simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using hn

lemma scalar_cubic {k : Space3} (hk : ‖k‖ ≤ 1) (ht : 0 ≤ t) (M r : ℝ) :
    kernel false t (r • k) M ≤ |r|^3 / 2 := by
  let y := r • k
  let e := energy M y
  have he : 0 ≤ e := Real.sqrt_nonneg _
  change Real.exp (M - (t+2)*e) * (y.1^2*y.2.1^2 / (2*e)) ≤ _
  rcases he.eq_or_lt with hz|he
  · rw [← hz]
    simp
    positivity
  have hu : Real.exp (M - (t+2)*e) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hM : M ≤ e := energy_floor _ _
    nlinarith
  apply le_trans (mul_le_of_le_one_left (by positivity) hu)
  rw [div_le_iff₀ (by positivity : 0 < 2*e)]
  obtain ⟨h1,h2,_⟩ := coord_bounds hk r
  have he1 : |y.1| ≤ e := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    unfold Spectrum.sq Pairing.dot
    nlinarith [sq_nonneg M,sq_nonneg y.2.1,sq_nonneg y.2.2]
  calc
    y.1^2*y.2.1^2 = (|y.1| * |y.1|) * |y.2.1|^2 := by rw [← pow_two,sq_abs,sq_abs]
    _ ≤ (e * |r|) * |r|^2 := mul_le_mul
      (mul_le_mul he1 h1 (abs_nonneg _) he.le) (pow_le_pow_left (abs_nonneg _) h2 2)
      (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma in_range {k : Space3} (hk : ‖k‖ ≤ 1) {M : ℝ} (hM : M ∈ Ioo 0 b')
    (hb : b' < b) (hr : |r| ≤ (b-b')/2) : energy M (r • k) ≤ b := by
  have hp := hM.1
  have hq := hM.2
  obtain ⟨h1,h2,h3⟩ := coord_bounds hk r
  have hsq {u : ℝ} (hu : |u| ≤ |r|) : u^2 ≤ ((b-b')/2)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left (abs_nonneg _) (hu.trans hr) 2
  rw [energy, Real.sqrt_le_iff]
  unfold Spectrum.sq Pairing.dot
  constructor
  · linarith
  · nlinarith [hsq h1,hsq h2,hsq h3, mul_nonneg (le_trans hp.le hq.le) (sub_nonneg.mpr hb.le)]

lemma kernel_int (spin : Bool) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (ht : 0 ≤ t) (k : Space3) : Integrable (kernel spin t k) ν :=
  (integrable_const (27:ℝ)).mono' (kernel_meas _ _ _).aestronglyMeasurable
    (ae_of_all _ (kernel_bound _ ht _))

lemma density_int (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (ω : Measure Space3) [IsProbabilityMeasure ω] (ht : 0 ≤ t) (r : ℝ) :
    Integrable (fun k => density τ ν t (r • k)) ω := by
  have hc : Continuous (density τ ν t) := (part_cont false τ ht).add (part_cont true ν ht)
  exact (integrable_const (27*(τ univ).toReal + 27*(ν univ).toReal)).mono'
    (hc.comp (continuous_const.smul continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun k => (norm_add_le _ _).trans
      (add_le_add (part_bound false τ ht _) (part_bound true ν ht _)))

/-- An explicit bound independent of the shape of the normalized profile. -/
theorem packet_upper (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0) (ht : 0 ≤ t) (r : ℝ) :
    average τ ν ω t r ≤
      (τ univ).toReal * (|r|^3/2) + (ν univ).toReal * (27*Real.exp (-(t*D))) := by
  have hf : ∀ᵐ M ∂ν, D ≤ M := by
    have ha : ∀ᵐ M ∂ν, M ∉ Ioo 0 D := by simpa [ae_iff] using hz
    filter_upwards [ha,hp] with M h hM
    exact le_of_not_gt fun hl => h ⟨hM,hl⟩
  let B := (τ univ).toReal * (|r|^3/2) + (ν univ).toReal * (27*Real.exp (-(t*D)))
  have he : (∫ _ : Space3, B ∂ω) = B := by simp
  change _ ≤ B
  rw [← he]
  apply integral_mono_ae (density_int τ ν ω ht r) (integrable_const _)
  filter_upwards [hw] with k hk
  apply add_le_add
  · rw [← smul_eq_mul,← integral_const]
    exact integral_mono_ae (kernel_int false τ ht _) (integrable_const _)
      (ae_of_all _ (fun M => scalar_cubic hk ht M r))
  · rw [← smul_eq_mul,← integral_const]
    apply integral_mono_ae (kernel_int true ν ht _) (integrable_const _)
    filter_upwards [hf] with M hM
    rw [split_time]
    have hm : kernel true 0 (r • k) M ≤ 27 :=
      (le_abs_self _).trans (kernel_bound true (le_refl 0) _ _)
    exact mul_le_mul hm (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (hM.trans (energy_floor _ _)) ht)))
      (Real.exp_pos _).le (by norm_num)

/-- Retain only the part of the spin law strictly below b', at time
zero. For a sufficiently narrow packet its energy is at most b. -/
lemma retain (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω)
    (ht : 0 ≤ t) (hb : b' < b) (hr : |r| ≤ (b-b')/2) :
    average 0 (ν.restrict (Ioo 0 b')) ω 0 r * Real.exp (-(t*b)) ≤
      average τ ν ω t r := by
  rw [average,← integral_mul_right]
  refine integral_mono_ae ((density_int 0 _ ω (le_refl 0) r).mul_const _)
    (density_int τ ν ω ht r) ?_
  filter_upwards [hw] with k hk
  have hpos : 0 ≤ part false τ t (r • k) := integral_nonneg fun M => kernel_pos _ _ _ _
  have hz : part false 0 0 (r • k) = 0 := by simp [part]
  rw [density,density,hz,zero_add]
  apply le_trans _ (le_add_of_nonneg_left hpos)
  rw [part,← integral_mul_right]
  apply le_trans _ (setIntegral_le_integral (s := Ioo 0 b')
    (kernel_int true ν ht (r • k)) (ae_of_all _ fun M => kernel_pos _ _ _ _))
  apply integral_mono_ae ((kernel_int true _ (le_refl 0) _).mul_const _)
    (kernel_int true _ ht _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with M hM
  rw [split_time true t]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (in_range hk hM hb hr) ht))) (kernel_pos _ _ _ _)

variable {width : ℝ → ℝ}

/-- The lower bound works at every speed of narrowing. -/
lemma packet_lower (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hl : ν (Ioo 0 b') ≠ 0) (hb : b' < b)
    (hr : Tendsto width atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, c * Real.exp (-(t*b)) ≤ measured τ ν ω width t := by
  let μ := ν.restrict (Ioo 0 b')
  have hm : ∀ᵐ M ∂μ, 0 < M := ae_restrict_of_ae hp
  have hn : μ (Ioo 0 b') ≠ 0 := by simpa [μ,Measure.restrict_apply_self] using hl
  obtain ⟨c,hc,hc'⟩ := rest_lower hm hn
  have hu : c ≤ rest μ 0 := by simpa using hc' 0 (le_refl 0)
  have h0 : average 0 μ ω 0 0 = rest μ 0 := by simp [average,density_zero 0 hm]
  have ht : Tendsto (fun t => average 0 μ ω 0 (width t)) atTop (𝓝 (rest μ 0)) := by
    rw [← h0]
    exact (average_cont (le_refl 0)).continuousAt.tendsto.comp hr
  have hlt : c/2 < rest μ 0 := by linarith
  have hw' : ∀ᶠ t in atTop, |width t| < (b-b')/2 := by
    exact hr.abs.eventually (gt_mem_nhds (by rw [abs_zero]; linarith))
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds hlt),hw',eventually_ge_atTop (0:ℝ)] with t ht h ht₀
  apply le_trans _ (retain τ hw ht₀ hb h.le)
  exact mul_le_mul_of_nonneg_right (le_of_lt ht) (Real.exp_pos _).le

theorem excessive_rate (hw : InCube ω) (hp : ∀ᵐ M ∂ν, 0 < M)
    (hz : Exponential (measured τ ν ω width) D) (hr : Tendsto width atTop (𝓝 0))
    (hb : b' < D) : ν (Ioo 0 b') = 0 := by
  by_contra hl
  obtain ⟨b,hb',hb⟩ := exists_between hb
  obtain ⟨c,hc,hc'⟩ := packet_lower τ hw hp hl hb' hr
  obtain ⟨C,hC,hC'⟩ := hz
  obtain ⟨t,hlo,hhi,hlarge⟩ := (hc'.and (hC'.and
      (eventually_gt_atTop ((Real.log C - Real.log c)/(D-b))))).exists
  have he := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hlo.trans hhi)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  linarith [(div_lt_iff (sub_pos.mpr hb)).mp hlarge]

lemma rate_bound (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0)
    (hr : Exponential (fun t => |width t|^3) D) :
    Exponential (measured τ ν ω width) D := by
  obtain ⟨c,hc,hu⟩ := hr
  refine ⟨(τ univ).toReal*(c/2) + 27*(ν univ).toReal + 1,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (0:ℝ)] with t ht ht₀
  apply le_trans (packet_upper τ hw hp hz ht₀ (width t))
  have h := mul_le_mul_of_nonneg_left ht (ENNReal.toReal_nonneg (a := τ univ))
  change (τ univ).toReal * |width t|^3 ≤ _ at h
  linarith [Real.exp_pos (-(t*D))]

def tuned (D t : ℝ) := Real.exp (-(t*D/3))
def fast (t : ℝ) := Real.exp (-(t^2))

lemma tuned_zero (hD : 0 < D) : Tendsto (tuned D) atTop (𝓝 0) := by
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id.atTop_mul_const hD).atTop_div_const (by norm_num : (0:ℝ) < 3))

lemma tuned_cube (D : ℝ) : Exponential (fun t => |tuned D t|^3) D := by
  refine ⟨1,zero_lt_one,Eventually.of_forall fun t => ?_⟩
  change |tuned D t|^3 ≤ 1 * Real.exp (-(t*D))
  rw [tuned,abs_of_pos (Real.exp_pos _),one_mul,pow_succ,pow_two,
    ← Real.exp_add,← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

lemma fast_zero : Tendsto fast atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))

lemma fast_cube (D : ℝ) : Exponential (fun t => |fast t|^3) D := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (0:ℝ)] with t h ht
  rw [fast,abs_of_pos (Real.exp_pos _),one_mul,pow_succ,pow_two,
    ← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)


variable {d : ℝ}

/-- No power requirement on the resolution for the sufficient test. -/
theorem packet_necessary (hw : InCube ω) (hp : ∀ᵐ M ∂ν, 0 < M)
    (hc : ∀ b : ℝ, d < b → ν (Ioo 0 b) ≠ 0)
    (hr : Tendsto width atTop (𝓝 0)) (h : Exponential (measured τ ν ω width) D) :
    D ≤ d := by
  by_contra! hl
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  exact hc b hb (excessive_rate hw hp h hr hb')

/-- The limit can be read on a single curve, without separately taking
a spatial limit, if the cubic error decays at least as fast as the target. -/
theorem packet_limit (τ : Measure ℝ) [IsFiniteMeasure τ] (hw : InCube ω)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 d) = 0)
    (hc : ∀ b : ℝ, d < b → ν (Ioo 0 b) ≠ 0)
    (hr : Tendsto width atTop (𝓝 0)) (hu : Exponential (fun t => |width t|^3) d) :
    Tendsto (fun t => -Real.log (measured τ ν ω width t) / t) atTop (𝓝 d) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := packet_lower τ hw hp (hc (d+1) (by linarith))
      (show d+1 < d+2 by linarith) hr
    obtain ⟨C,hC,hu'⟩ := rate_bound τ hw hp hz hu
    filter_upwards [ha',hu',eventually_gt_atTop (0:ℝ),
      eventually_gt_atTop (Real.log C / (d - b))] with t hl hh ht he
    have hpos := lt_of_lt_of_le (mul_pos ha (Real.exp_pos _)) hl
    have hlog := Real.log_le_log hpos hh
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
    rw [lt_div_iff ht]
    linarith [(div_lt_iff (sub_pos.mpr hb)).mp he]
  intro b hb
  obtain ⟨u,hu',hu''⟩ := exists_between hb
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  obtain ⟨a,ha,ha'⟩ := packet_lower τ hw hp (hc v hv) hv' hr
  filter_upwards [ha',eventually_gt_atTop (0:ℝ),
      eventually_gt_atTop (-Real.log a / (b-u))] with t hl ht he
  have hlog := Real.log_le_log (mul_pos ha (Real.exp_pos _)) hl
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  rw [div_lt_iff ht]
  linarith [(div_lt_iff (sub_pos.mpr hu'')).mp he]

end
end SpinGap.Shear

#print axioms SpinGap.Shear.scalar_cubic
#print axioms SpinGap.Shear.in_range
#print axioms SpinGap.Shear.packet_upper
#print axioms SpinGap.Shear.retain
#print axioms SpinGap.Shear.packet_lower
#print axioms SpinGap.Shear.excessive_rate
#print axioms SpinGap.Shear.rate_bound
#print axioms SpinGap.Shear.tuned_zero
#print axioms SpinGap.Shear.tuned_cube
#print axioms SpinGap.Shear.fast_zero
#print axioms SpinGap.Shear.fast_cube
#print axioms SpinGap.Shear.packet_necessary
#print axioms SpinGap.Shear.packet_limit
