import Operator
import Helicity

/-! The input below is the scalar multiplication form of the spectral theorem
with a multiplicity label included in X. Representatives are only used a.e.
No operator bound involving the spin-two threshold is an input. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace SpinGap.Diagonal
open Flux Polarization Operator
noncomputable section

def Admissible (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ e : ℝ, |f e| ≤ C

structure Resolution (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  p : X → Momentum
  t : X → Tensor
  momentum_meas : ∀ i, Measurable (fun x => p x i)
  tensor_meas : ∀ i j, Measurable (fun x => t x i j)
  physical : ∀ᵐ x ∂μ, Physical (p x) (t x)
  ψ : E → X → ℂ
  square : ∀ u, Integrable (fun x => ‖ψ u x‖ ^ 2) μ
  norm : ∀ u, (∫ x, ‖ψ u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2
  pair : ∀ u v, ⟪u,v⟫_ℂ = ∫ x, ⟪ψ u x, ψ v x⟫_ℂ ∂μ
  sub : ∀ u v, ∀ᵐ x ∂μ, ψ (u - v) x = ψ u x - ψ v x
  scale : ∀ (r : ℝ) u, ∀ᵐ x ∂μ, ψ (r • u) x = r • ψ u x
  point : ∀ (a b : Ix), ∃ u : E, ∀ᵐ x ∂μ, ψ u x = Real.exp (-(p x 0)) • t x a b
  mult : (ℝ → ℝ) → Op E
  eval : ∀ f, Admissible f → ∀ u, ∀ᵐ x ∂μ,
    ψ (mult f u) x = f (p x 0) • ψ u x

attribute [instance] Resolution.meas
namespace Resolution
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (R : Resolution E) {D : ℝ}

def Threshold (D : ℝ) : Prop :=
  ∀ᵐ x ∂R.μ, SpinTwo (R.p x) (R.t x) → D^2 ≤ mass2 (R.p x)

def High (D : ℝ) (v : E) : Prop := ∀ᵐ x ∂R.μ, R.p x 0 < D → R.ψ v x = 0

/-- Heat factors, spatial translations, rotations of labels and smearing
are all allowed in the coefficients of the created vector. -/
def Created (v : E) : Prop :=
  ∀ᵐ x ∂R.μ, ∃ c : Ix → Ix → Ix → ℂ,
    R.ψ v x = ∑ a, ∑ b, ∑ j, c a b j * curl (R.p x) (R.t x) a b j

/-- It suffices for the analytic argument that the curl itself has
no low-energy component. No covariance of a spin submeasure is needed. -/
def CurlFloor (D : ℝ) : Prop :=
  ∀ᵐ x ∂R.μ, R.p x 0 < D → ∀ i j k, curl (R.p x) (R.t x) i j k = 0

lemma curl_floor (hd : 0 < D) (hs : R.Threshold D) : R.CurlFloor D := by
  filter_upwards [R.physical,hs] with x h hx he
  exact h.edge hd hx he

lemma high_of_curl {v : E} (hs : R.CurlFloor D) (hv : R.Created v) :
    R.High D v := by
  filter_upwards [hs,hv] with x hx hxv he
  obtain ⟨c,hc⟩ := hxv
  simp only [hc,hx he,mul_zero,Finset.sum_const_zero]

lemma high {v : E} (hd : 0 < D) (hs : R.Threshold D) (hv : R.Created v) :
    R.High D v := R.high_of_curl (R.curl_floor hd hs) hv

lemma unique {u v : E} (h : ∀ᵐ x ∂R.μ, R.ψ u x = R.ψ v x) : u = v := by
  have he : ‖u-v‖ ^ 2 = 0 := by
    rw [← R.norm]
    apply integral_eq_zero_of_ae
    filter_upwards [R.sub u v,h] with x hs hh
    simp [hs,hh]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

lemma sa [CompleteSpace E] {f : ℝ → ℝ} (hf : Admissible f) :
    IsSelfAdjoint (R.mult f) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪R.mult f u,v⟫_ℂ = ⟪u,R.mult f v⟫_ℂ
  rw [R.pair, R.pair u]
  apply integral_congr_ae
  filter_upwards [R.eval _ hf u,R.eval _ hf v] with x hu hv
  rw [hu,hv]
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right]
  simp

lemma op_bound {f : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hc : 0 ≤ C)
    (hb : ∀ e, |f e| ≤ C) : ‖R.mult f‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro u
  apply (abs_le_of_sq_le_sq' _ (by positivity)).2
  rw [← R.norm (R.mult f u),mul_pow,← R.norm u]
  have he := integral_smul (μ := R.μ) (C^2) (fun x => ‖R.ψ u x‖^2)
  simp only [smul_eq_mul] at he
  rw [← he]
  apply integral_mono_ae (R.square _) ((R.square u).const_mul _)
  filter_upwards [R.eval f ⟨hf, C, hb⟩ u] with x h
  rw [h,norm_smul,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left (abs_nonneg _) (hb _) 2) (sq_nonneg _)

/-- Clamping the energy gives an operator on the whole space. On the
created vectors its action equals the original heat evolution. -/
def heat (D t e : ℝ) := Real.exp (-(max t 0 * max D e))
def inverse (D e : ℝ) := (max D e)⁻¹
def U (D t : ℝ) := R.mult (heat D t)
def T (D : ℝ) := R.mult (inverse D)

lemma clipped {t e : ℝ} (hd : 0 ≤ D) : |heat D t e| ≤ 1 := by
  rw [heat,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (le_max_right _ _) (hd.trans (le_max_left _ _))))

lemma heat_ok (hd : 0 ≤ D) (t : ℝ) : Admissible (heat D t) :=
  ⟨by unfold heat; fun_prop, 1, fun _ => clipped hd⟩

lemma inv_cap (hd : 0 < D) (e : ℝ) : |inverse D e| ≤ D⁻¹ := by
  have hp := hd.trans_le (le_max_left D e)
  rw [inverse,abs_of_pos (inv_pos.mpr hp)]
  simpa only [one_div] using one_div_le_one_div_of_le hd (le_max_left D e)

lemma inv_ok (hd : 0 < D) : Admissible (inverse D) :=
  ⟨(continuous_const.max continuous_id).inv₀
    (fun e => (hd.trans_le (le_max_left D e)).ne'), D⁻¹, inv_cap hd⟩

lemma bound (hd : 0 < D) : ‖R.T D‖ * D ≤ 1 := by
  have h := R.op_bound (inv_ok hd).1 (inv_nonneg.mpr hd.le) (inv_cap hd)
  exact (mul_le_mul_of_nonneg_right h hd.le).trans_eq (inv_mul_cancel₀ hd.ne')

lemma decay (hd : 0 < D) {t : ℝ} (ht : 0 ≤ t) :
    ‖R.U D t‖ ≤ Real.exp (-(D*t)) := by
  apply R.op_bound (heat_ok hd.le _).1 (Real.exp_pos _).le
  intro e
  rw [heat, max_eq_left ht,abs_of_pos (Real.exp_pos _),mul_comm D]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))

lemma init (hd : 0 ≤ D) : R.U D 0 = 1 := by
  ext v
  apply R.unique
  filter_upwards [R.eval _ (heat_ok hd 0) v] with x h
  simpa [U,heat] using h

lemma unchanged {v : E} (hd : 0 < D) (ht : R.CurlFloor D) (hv : R.Created v) (t : ℝ) :
    R.U D t v = R.U 0 t v := by
  apply R.unique
  filter_upwards [R.high_of_curl ht hv,R.eval _ (heat_ok hd.le t) v,
    R.eval _ (heat_ok le_rfl t) v] with x h h₁ h₂
  dsimp only [U]
  rw [h₁,h₂]
  rcases lt_or_ge (R.p x 0) D with hlt|hge
  · simp [h hlt]
  · rw [heat,heat,max_eq_right hge,max_eq_right (hd.le.trans hge)]

/-- Strong convergence from bounded pointwise convergence of scalar
multipliers. The null set in the realization may depend on the parameter. -/
lemma strong_zero {α : Type} {l : Filter α} [l.IsCountablyGenerated]
    (u : E) (z : α → E) (g : α → ℝ → ℝ)
    (realizes : ∀ᶠ t in l, ∀ᵐ x ∂R.μ, R.ψ (z t) x = g t (R.p x 0) • R.ψ u x)
    (small : ∀ e, Tendsto (fun t => g t e) l (𝓝 0))
    (cap : ∀ᶠ t in l, ∀ e, |g t e| ≤ 2) : Tendsto z l (𝓝 0) := by
  let f := fun t x => ‖g t (R.p x 0) • R.ψ u x‖^2
  have he : ∀ᶠ t in l, (fun x => ‖R.ψ (z t) x‖ ^ 2) =ᶠ[ae R.μ] f t := by
    filter_upwards [realizes] with t h
    filter_upwards [h] with x hx
    simp only [f, hx]
  have hm : ∀ᶠ t in l, AEStronglyMeasurable (f t) R.μ := by
    filter_upwards [he] with t h using (R.square _).aestronglyMeasurable.congr h
  have hi := (R.square u).const_mul (2^2:ℝ)
  have hb : ∀ᶠ t in l, ∀ᵐ x ∂R.μ, ‖f t x‖ ≤ 2^2 * ‖R.ψ u x‖^2 := by
    filter_upwards [cap] with t ht
    apply ae_of_all
    intro x
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left (abs_nonneg _) (ht _) _) (sq_nonneg _)
  have hl : ∀ᵐ x ∂R.μ, Tendsto (fun t => f t x) l (𝓝 ((fun _ => (0:ℝ)) x)) := by
    apply ae_of_all
    intro x
    simpa [f] using (((small (R.p x 0)).smul_const (R.ψ u x)).norm.pow 2)
  have ht := tendsto_integral_filter_of_dominated_convergence _ hm hb hi hl
  rw [integral_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards [he] with t h
  rw [← integral_congr_ae h,R.norm,Real.sqrt_sq (norm_nonneg _)]

lemma cont (hd : 0 ≤ D) (u : E) : Continuous (fun t => R.U D t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply R.strong_zero u _ (fun y e => heat D y e - heat D t e)
  · apply Eventually.of_forall
    intro y
    filter_upwards [R.sub (R.U D y u) (R.U D t u),R.eval _ (heat_ok hd y) u,
      R.eval _ (heat_ok hd t) u] with x hs hy ht
    rw [hs,U,U,hy,ht,sub_smul]
  · intro e
    have hh : Continuous (fun y => heat D y e) := by unfold heat; fun_prop
    simpa using (hh.tendsto t).sub_const (heat D t e)
  · exact Eventually.of_forall fun y e =>
      (abs_sub _ _).trans (by linarith [clipped (t := y) (e := e) hd,clipped (t := t) (e := e) hd])

def primitive (D e t : ℝ) := inverse D e * heat D t e

lemma scalar_derivative (hd : 0 < D) (e : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive D e) (-heat D t e) t := by
  have hh := (((hasDerivAt_id' t).mul_const (max D e)).neg.exp).const_mul (inverse D e)
  have hp := (hd.trans_le (le_max_left D e)).ne'
  have he : -heat D t e = inverse D e * (Real.exp (-(t * max D e)) * -(1 * max D e)) := by
    rw [heat,max_eq_left ht.le,inverse]
    field_simp
  rw [he]
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  simp only [primitive,heat,max_eq_left (le_of_lt hr)]

lemma scalar_slope (hd : 0 < D) (e : ℝ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hne : r ≠ t) : |slope (primitive D e) t r - (-heat D t e)| ≤ 2 := by
  have hb : |slope (primitive D e) t r| ≤ 1 := by
    rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
    simp only [← Real.norm_eq_abs]
    apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_Ioi (0:ℝ)) ht hr
    · intro x hx
      exact (scalar_derivative hd e hx).differentiableAt
    · intro x hx
      rw [(scalar_derivative hd e hx).deriv,norm_neg,Real.norm_eq_abs]
      exact clipped hd.le
  exact (abs_sub _ _).trans (by rw [abs_neg]; linarith [clipped (t := t) (e := e) hd.le])

lemma eval_primitive (hd : 0 < D) (u : E) (t : ℝ) :
    ∀ᵐ x ∂R.μ, R.ψ (R.T D (R.U D t u)) x = primitive D (R.p x 0) t • R.ψ u x := by
  filter_upwards [R.eval _ (inv_ok hd) (R.U D t u),R.eval _ (heat_ok hd.le t) u] with x h h'
  rw [T,h,U,h',smul_smul,primitive]

theorem derivative (hd : 0 < D) (u : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => R.T D (R.U D r u)) (-(R.U D t u)) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply R.strong_zero u _ (fun r e => slope (primitive D e) t r - (-heat D t e))
  · apply Eventually.of_forall
    intro r
    rw [slope_def_module]
    simp only [← neg_one_smul ℝ (R.U D t u)]
    filter_upwards [R.sub ((r-t)⁻¹ • (R.T D (R.U D r u) - R.T D (R.U D t u)))
        ((-1 : ℝ) • R.U D t u),
      R.scale (r-t)⁻¹ (R.T D (R.U D r u) - R.T D (R.U D t u)),
      R.sub (R.T D (R.U D r u)) (R.T D (R.U D t u)), R.eval_primitive hd u r,
      R.eval_primitive hd u t, R.scale (-1) (R.U D t u),R.eval _ (heat_ok hd.le t) u]
      with x hs h₁ h₂ h₃ h₄ h₅ h₆
    rw [hs,h₁,h₂,h₃,h₄,h₅,U,h₆,slope_def_module, ← sub_smul,smul_smul,smul_smul,
      neg_one_mul,← sub_smul,smul_eq_mul]
  · intro e
    simpa using (hasDerivAt_iff_tendsto_slope.mp
      (scalar_derivative hd e ht)).sub_const (-heat D t e)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
      with r hn hr e using scalar_slope hd e ht hr hn

end Resolution
end
end SpinGap.Diagonal

#print axioms SpinGap.Diagonal.Resolution.high
#print axioms SpinGap.Diagonal.Resolution.sa
#print axioms SpinGap.Diagonal.Resolution.unchanged
#print axioms SpinGap.Diagonal.Resolution.bound
#print axioms SpinGap.Diagonal.Resolution.decay
#print axioms SpinGap.Diagonal.Resolution.cont
#print axioms SpinGap.Diagonal.Resolution.derivative

#print axioms SpinGap.Diagonal.Resolution.curl_floor
#print axioms SpinGap.Diagonal.Resolution.high_of_curl
