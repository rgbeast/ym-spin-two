import SpinGap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Complex Set Filter Topology MeasureTheory
namespace SpinGap
noncomputable section

variable {D : ℝ} {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- Frequency and signed inverse energy on a compact parameter space. -/
structure Modes (D : ℝ) (K : Type) [TopologicalSpace K] where
  freq : C(K, ℝ)
  p : C(K, ℝ)
  support : ∀ k, |p k| * D ≤ 1

lemma no_pole {p : ℝ} {q : ℂ} (hp : |p| * D ≤ 1) (hq : q ∈ slit D) :
    1 + q * (I * p) ≠ 0 := by
  intro h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp [mul_re, mul_im] at a b
  have hn : p ≠ 0 := by intro he; rw [he] at a; norm_num at a
  rcases hq with h1|h1
  · exact hn (b.resolve_left h1)
  · have hmul : p * q.im = 1 := by nlinarith
    have hlt := mul_lt_mul_of_pos_left h1 (_root_.abs_pos.mpr hn)
    rw [← abs_mul, hmul, abs_one] at hlt
    exact (not_lt.mpr hp) hlt

namespace Modes

variable (M : Modes D K)

def phase : C(K, ℂ) :=
  ⟨fun k => -I * (M.freq k : ℂ), continuous_const.mul
    (Complex.continuous_ofReal.comp M.freq.continuous)⟩

def slope : C(K, ℂ) :=
  ⟨fun k => I * (M.p k : ℂ), continuous_const.mul
    (Complex.continuous_ofReal.comp M.p.continuous)⟩

def den (q : ℂ) : C(K, ℂ) := 1 + q • M.slope

omit [CompactSpace K] in
lemma unit {q : ℂ} (hq : q ∈ slit D) : IsUnit (M.den q) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  exact fun k => no_pole (M.support k) hq

def wave (q : ℂ) : C(K, ℂ) := NormedSpace.exp ℂ (q • M.phase)

def resol (q : ℂ) : C(K, ℂ) := Ring.inverse (M.den q)

lemma wave_eval (q : ℂ) (k : K) :
    M.wave q k = Complex.exp (q * (-I * M.freq k)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp ℂ (ContinuousMap.evalAlgHom ℂ ℂ k)
    (ContinuousMap.continuous_eval_const k) (q • M.phase)

omit [CompactSpace K] in
lemma resol_eval {q : ℂ} (hq : q ∈ slit D) (k : K) :
    M.resol q k = (1 + q * (I * M.p k))⁻¹ := by
  apply inv_eq_of_mul_eq_one_left _ |>.symm
  exact congrArg (fun f : C(K, ℂ) => f k) (Ring.inverse_mul_cancel _ (M.unit hq))

abbrev Triple (K : Type) [TopologicalSpace K] :=
  C(K, ℂ) × C(K, ℂ) × C(K, ℂ)

def kernel (q : ℂ) : Triple K :=
  (M.wave q, M.wave q * M.resol q, M.wave q * (M.resol q)^2)

lemma diff {q : ℂ} (hq : q ∈ slit D) :
    DifferentiableAt ℂ M.kernel q := by
  have hw : DifferentiableAt ℂ M.wave q :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (q • M.phase)).differentiableAt.comp q
      (differentiableAt_id.smul_const M.phase)
  have hr : DifferentiableAt ℂ M.resol q :=
    ((differentiableAt_const _).add
      (differentiableAt_id.smul_const M.slope)).inverse (M.unit hq)
  exact hw.prod ((hw.mul hr).prod (hw.mul (hr.pow 2)))

end Modes

abbrev Space3 := ℝ × ℝ × ℝ

def window (s : ℝ) : Set Space3 := {x | ‖x.2‖ ≤ s^2}

lemma win_meas (s : ℝ) : MeasurableSet (window s) :=
  (isClosed_le continuous_snd.norm continuous_const).measurableSet

lemma outside {s : ℝ} {x : Space3} (h : x ∉ window s) : s^2 ≤ ‖x‖ := by
  have hl : s^2 < ‖x.2‖ := lt_of_not_ge h
  exact hl.le.trans (le_max_right _ _)

def weight (n : ℕ) (x : Space3) : ℝ := (1 + ‖x‖) ^ (-(n : ℝ))

lemma weight_pos (n : ℕ) (x : Space3) : 0 < weight n x := by
  unfold weight
  positivity

/-- Extract a fixed integrable weight from the exponential tail. -/
lemma tail_weight (hd : 0 < D) (n : ℕ) :
    ∀ᶠ r : ℝ in atTop, r * Real.exp (-(D*r)) ≤
      Real.exp (-(D/2*r)) * (1+r) ^ (-(n : ℝ)) := by
  have hp := polynomial (Real.exp (D/2)) (n+1) (half_pos hd)
  obtain ⟨R,hR⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (0:ℝ)] with r hr hr0
  have hh := hR (1+r) (by linarith)
  rw [show (1+r)*(D/2) = D/2+D/2*r by ring, Real.exp_add] at hh
  have h1 := le_of_mul_le_mul_left hh (Real.exp_pos _)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc
    _ = (r * (1+r)^n) * Real.exp (-(D*r)) := by ring
    _ ≤ Real.exp (D/2*r) * Real.exp (-(D*r)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [pow_succ] at h1
      linarith [show 0 ≤ (1+r)^n by positivity]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

abbrev dx : Measure Space3 :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))

def oscillate (a : Space3 → ℂ) (q : ℝ) (x : Space3) : ℂ :=
  a x * Complex.exp (-I * q * x.1)

lemma phase_norm (a : Space3 → ℂ) (q : ℝ) (x : Space3) :
    ‖oscillate a q x‖ = ‖a x‖ := by
  simp [oscillate, norm_mul, norm_eq_abs, Complex.abs_exp, mul_re, mul_im]

def full (a : ℝ → Space3 → ℂ) (s q : ℝ) :=
  ∫ x, oscillate (a s) q x ∂dx

def cut (a : ℝ → Space3 → ℂ) (s q : ℝ) :=
  ∫ x, (window s).indicator (oscillate (a s) q) x ∂dx

structure Spatial (D : ℝ) (a : ℝ → Space3 → ℂ) : Prop where
  integrable : ∀ᶠ s in atTop, Integrable (a s) dx
  decay : ∃ C R : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ x : Space3, R ≤ ‖x‖ →
    ‖a s x‖ ≤ C * (‖x‖ * Real.exp (-(D*‖x‖)))

lemma large_square (R : ℝ) : ∀ᶠ s : ℝ in atTop, R ≤ s^2 := by
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (1 : ℝ)] with s h h'
  nlinarith

lemma spatial_bound {a : ℝ → Space3 → ℂ} (hd : 0 < D) (h : Spatial D a) :
    ∃ B : ℝ, ∀ᶠ s in atTop, ∀ q : ℝ,
      ‖cut a s q - full a s q‖ ≤ B * Real.exp (-(D/2*s^2)) := by
  obtain ⟨C,R,hc,hdec⟩ := h.decay
  let n := FiniteDimensional.finrank ℝ Space3 + 1
  have hi : Integrable (weight n) dx := by
    apply integrable_one_add_norm
    dsimp [n]
    exact_mod_cast Nat.lt_succ_self _
  obtain ⟨L,hl⟩ := eventually_atTop.1 (tail_weight hd n)
  refine ⟨C * ∫ x, weight n x ∂dx, ?_⟩
  filter_upwards [h.integrable, hdec, large_square R, large_square L]
    with s hs hdec' hr hL q
  have hosc : Integrable (oscillate (a s) q) dx := by
    apply hs.norm.mono'
    · exact hs.aestronglyMeasurable.mul
        (show Continuous (fun x : Space3 => Complex.exp (-I * q * x.1)) from
          Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable
    · exact ae_of_all _ fun x => (phase_norm _ _ _).le
  unfold cut full
  rw [← integral_sub (hosc.indicator (win_meas s)) hosc]
  let b := C * Real.exp (-(D/2*s^2))
  apply le_trans (norm_integral_le_of_norm_le (hi.const_mul b) ?_)
  · have hmul := integral_smul (μ := dx) b (weight n)
    simp only [smul_eq_mul] at hmul
    rw [hmul]
    dsimp [b]
    exact le_of_eq (by ring)
  apply ae_of_all
  intro x
  by_cases hx : x ∈ window s
  · rw [indicator_of_mem hx, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (weight_pos _ _).le
  rw [indicator_of_not_mem hx, zero_sub, norm_neg, phase_norm]
  have hh := outside hx
  apply (hdec' x (hr.trans hh)).trans
  dsimp [b]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (hl _ (hL.trans hh)).trans
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hh (half_pos hd).le))) (weight_pos _ _).le

lemma truncation {a : ℝ → Space3 → ℂ} (hd : 0 < D) (h : Spatial D a) (L : ℝ) :
    ∀ᶠ s in atTop, ∀ q : ℝ, ‖cut a s q - full a s q‖ ≤ Real.exp (s*(-L)) := by
  obtain ⟨B,hb⟩ := spatial_bound hd h
  filter_upwards [hb, eventually_ge_atTop B, eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop ((1+L)/(D/2))] with s hh h1 h2 h3 q
  apply (hh q).trans
  have h4 : B ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  apply le_trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hd)).mp h3) h2]

#print axioms truncation

/- Real-axis Laplace moments after rescaling time by the spectral energy. -/
def lap (z : ℂ) (t : ℝ) := Complex.exp (-(t : ℂ) * z)

lemma lap_norm {z : ℂ} (hz : z.re = 1) (t : ℝ) :
    ‖lap z t‖ = Real.exp (-t) := by
  simp [lap, norm_eq_abs, Complex.abs_exp, mul_re, hz]

lemma lap_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (lap z) (lap z t * (-z)) t := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t))
  unfold lap
  simpa only [neg_one_mul] using (hd.neg.mul_const z).cexp

lemma lap_lim {z : ℂ} (hz : z.re = 1) :
    Tendsto (lap z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [lap_norm hz]
  exact Real.tendsto_exp_neg_atTop_nhds_zero

lemma lap_lim1 {z : ℂ} (hz : z.re = 1) :
    Tendsto (fun t : ℝ => (t : ℂ) * lap z t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_mul, lap_norm hz, norm_eq_abs, abs_ofReal, _root_.abs_of_nonneg ht, pow_one]

lemma real_moments :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 0) := by
  have hd (x : ℝ) : HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp.neg
  have ht : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  constructor
  · exact integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x)
      (fun x _ => (Real.exp_pos _).le) ht
  have ht' : Tendsto (fun t : ℝ => -(t*Real.exp (-t)) + -Real.exp (-t)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg.add ht)
  apply integrableOn_Ioi_deriv_of_nonneg' _ (fun x hx =>
    mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) ht'
  intro x _
  convert (((hasDerivAt_id' x).mul (hasDerivAt_id' x).neg.exp).neg.add (hd x)) using 1
  ring

lemma moment_zero {z : ℂ} (hz : z.re = 1) :
    (∫ t : ℝ in Ioi 0, lap z t) = z⁻¹ := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hi : IntegrableOn (lap z) (Ioi 0) := by
    apply real_moments.1.mono'
    · exact (show Continuous (lap z) from continuous_iff_continuousAt.mpr $ fun t =>
        (lap_deriv z t).continuousAt).aestronglyMeasurable
    exact ae_of_all _ fun t => (lap_norm hz t).le
  have ht : Tendsto (fun t => lap z t * (-z⁻¹)) atTop (𝓝 0) := by
    simpa using (lap_lim hz).mul_const (-z⁻¹)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t => lap z t * (-z⁻¹))
    (by
      intro t _
      convert (lap_deriv z t).mul_const (-z⁻¹) using 1
      field_simp) hi ht
  simpa [lap] using h

set_option maxHeartbeats 900000 in
lemma moment_one {z : ℂ} (hz : z.re = 1) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) * lap z t) = (z⁻¹)^2 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) * lap z t) (Ioi 0) := by
    apply real_moments.2.mono'
    · exact (Complex.continuous_ofReal.mul (show Continuous (lap z) from continuous_iff_continuousAt.mpr $
        fun t => (lap_deriv z t).continuousAt)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, lap_norm hz, norm_eq_abs, abs_ofReal, _root_.abs_of_nonneg (le_of_lt ht)]
  let F := fun t : ℝ => (t : ℂ) * lap z t * (-z⁻¹) + lap z t * (-(z⁻¹)^2)
  have ht : Tendsto F atTop (𝓝 0) := by
    convert (((lap_lim1 hz).mul_const (-z⁻¹)).add
      ((lap_lim hz).mul_const (-(z⁻¹)^2))) using 2
    simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := F)
    (by
      intro t _
      have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t))
      convert (((hd.mul (lap_deriv z t)).mul_const (-z⁻¹)).add
        ((lap_deriv z t).mul_const (-(z⁻¹)^2))) using 1
      field_simp
      ring) hi ht
  simpa [F,lap] using h

namespace Modes

variable (M : Modes D K)

/-- The real-axis input uses only damped time integrals. No off-axis data. -/
def Moments (x : ℝ) (v : Triple K) : Prop :=
  ∀ k : K, let w := Complex.exp ((x : ℂ) * (-I * M.freq k))
           let z := 1 + (x : ℂ) * (I * M.p k)
           v.1 k = w ∧
           v.2.1 k = w * (∫ t : ℝ in Ioi 0, lap z t) ∧
           v.2.2 k = w * (∫ t : ℝ in Ioi 0, (t : ℂ) * lap z t)

lemma moments_eq (hd : 0 < D) {x : ℝ} {v : Triple K}
    (h : M.Moments x v) : v = M.kernel x := by
  have hx : (x : ℂ) ∈ slit D := Or.inr (by simpa using hd)
  have hres (k : K) : (1 + (x : ℂ) * (I * M.p k)).re = 1 := by
    simp [mul_re, mul_im]
  refine Prod.ext (ContinuousMap.ext fun k => ?_)
    (Prod.ext (ContinuousMap.ext fun k => ?_) (ContinuousMap.ext fun k => ?_))
  · exact (h k).1.trans (M.wave_eval x k).symm
  · change v.2.1 k = M.wave x k * M.resol x k
    rw [wave_eval, resol_eval M hx, (h k).2.1, moment_zero (hres k)]
  · change v.2.2 k = M.wave x k * (M.resol x k)^2
    rw [wave_eval, resol_eval M hx, (h k).2.2, moment_one (hres k)]

abbrev Coeff (K : Type) [TopologicalSpace K] [CompactSpace K] :=
  Triple K →L[ℂ] ℂ

abbrev Plane := ℝ × ℝ
abbrev du : Measure Plane := (volume : Measure ℝ).prod (volume : Measure ℝ)

def square (s : ℝ) : Set Plane := Icc (-(s^2)) (s^2) ×ˢ Icc (-(s^2)) (s^2)

lemma square_meas (s : ℝ) : MeasurableSet (square s) := measurableSet_Icc.prod measurableSet_Icc

lemma square_area (s : ℝ) : du (square s) < ⊤ ∧ (du (square s)).toReal = 4*s^4 := by
  rw [square, du, Measure.prod_prod, Real.volume_Icc]
  constructor
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith)]
    ring

lemma window_eq (s : ℝ) : window s = (univ : Set ℝ) ×ˢ square s := by
  ext x
  simp only [window, square, mem_setOf_eq, Set.mem_prod, mem_univ, true_and, mem_Icc, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]

lemma slice {a : ℝ → Space3 → ℂ} {s : ℝ} (ha : Integrable (a s) dx) (q : ℝ) :
    cut a s q = ∫ u in square s, (∫ t : ℝ, oscillate (a s) q (t,u)) ∂du := by
  have hi : Integrable (oscillate (a s) q) dx := by
    apply ha.norm.mono'
    · exact ha.aestronglyMeasurable.mul
        (show Continuous (fun x : Space3 => Complex.exp (-I * q * x.1)) from
          Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable
    exact ae_of_all _ fun x => (phase_norm _ _ _).le
  have he : dx.restrict (window s) =
      (volume : Measure ℝ).prod (du.restrict (square s)) := by
    rw [window_eq, dx, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [cut, integral_indicator (win_meas s), he]
  apply integral_prod_symm
  rw [← he]
  exact hi.integrableOn

def total (L : ℝ → Plane → Coeff K) (s : ℝ) : Coeff K :=
  ∫ u in square s, L s u ∂du

def J (L : ℝ → Plane → Coeff K) (s : ℝ) (q : ℂ) :=
  total L s (M.kernel q)

lemma hol (L : ℝ → Plane → Coeff K) (s : ℝ) :
    DifferentiableOn ℂ (M.J L s) (slit D) :=
  fun q hq => ((total L s).differentiable.differentiableAt.comp q
    (M.diff hq)).differentiableWithinAt

/-- Uniform bounds and the scalar spectral representation along a single line.
    The integer n allows the central bounded slab to grow polynomially in s. -/
structure Lines (a : ℝ → Space3 → ℂ) (L : ℝ → Plane → Coeff K) : Prop where
  local_int : ∀ᶠ s in atTop, IntegrableOn (L s) (square s) du
  local_bound : ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ s in atTop,
    ∀ u ∈ square s, ‖L s u‖ ≤ B*(s^n + 1 + ‖u‖)
  spectral : ∀ᶠ s in atTop, ∀ x : ℝ, ∃ v : Triple K, M.Moments x v ∧
    ∀ᵐ u ∂du.restrict (square s),
      L s u v = ∫ t : ℝ, oscillate (a s) x (t,u)

variable {M} {a : ℝ → Space3 → ℂ} {L : ℝ → Plane → Coeff K}

lemma match_cut (hd : 0 < D) (ha : Spatial D a) (hl : M.Lines a L) :
    ∀ᶠ s in atTop, ∀ x : ℝ, M.J L s x = cut a s x := by
  filter_upwards [ha.integrable, hl.local_int, hl.spectral] with s hs hi hr x
  obtain ⟨v,hv,hrep⟩ := hr x
  rw [J, ← M.moments_eq hd hv, total, ContinuousLinearMap.integral_apply hi, slice hs]
  exact integral_congr_ae hrep

lemma growth (hl : M.Lines a L) (S : Set ℂ) (hc : IsCompact S) (hS : S ⊆ slit D) :
    ∃ (C : ℝ) (n : ℕ), ∀ᶠ s in atTop, ∀ q ∈ S, ‖M.J L s q‖ ≤ C*s^n := by
  have hk : ContinuousOn M.kernel S :=
    fun q hq => (M.diff (hS hq)).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hc.bddAbove_image hk.norm
  obtain ⟨B,n,hb,hn⟩ := hl.local_bound
  let j := max n 2
  refine ⟨12*B*A,j+4,?_⟩
  filter_upwards [hl.local_int, hn, eventually_ge_atTop (1:ℝ)] with s hi h hs q hq
  have hlocal (u : Plane) (hu : u ∈ square s) : ‖L s u‖ ≤ 3*B*s^j := by
    have hu' : ‖u‖ ≤ s^2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.mpr hu.1) (abs_le.mpr hu.2)
    have hsum : s^n + 1 + ‖u‖ ≤ 3*s^j := by
      linarith [one_le_pow_of_one_le hs j, pow_le_pow_right hs (le_max_left n 2),
        pow_le_pow_right hs (le_max_right n 2)]
    apply (h u hu).trans
    exact (mul_le_mul_of_nonneg_left hsum hb).trans (le_of_eq (by ring))
  have h1 : ‖total L s‖ ≤ 3*B*s^j * (4*s^4) := by
    rw [← (square_area s).2]
    exact norm_setIntegral_le_of_norm_le_const (square_area s).1 hlocal hi.aestronglyMeasurable
  have h2 : ‖M.kernel q‖ ≤ A := hA (mem_image_of_mem _ hq)
  apply ((total L s).le_opNorm (M.kernel q)).trans
  apply le_trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  rw [pow_add]
  exact le_of_eq (by ring)

end Modes

/-- The two remaining real-axis bounds (the input from Hollenbeck). -/
structure Rates (m b : ℝ) (a : ℝ → Space3 → ℂ) : Prop where
  axis : ∀ S : Set ℝ, IsCompact S → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in atTop, ∀ x ∈ S, ‖full a s x‖ ≤
      Real.exp (s*(ε - Real.sqrt (m^2 + x^2/4)))
  origin : ∀ ε : ℝ, 0 < ε →
    ∃ᶠ s in atTop, Real.exp (s*(-b-ε)) ≤ ‖full a s 0‖

theorem build_approximation {m b : ℝ} {a : ℝ → Space3 → ℂ}
    {M : Modes D K} {L : ℝ → Modes.Plane → Modes.Coeff K}
    (hd : 0 < D) (ha : Spatial D a) (hl : M.Lines a L) (hr : Rates m b a) :
    Approximation m D b (full a) (M.J L) := by
  refine ⟨Eventually.of_forall (M.hol L), Modes.growth hl, ?_, hr.axis, hr.origin⟩
  intro N
  filter_upwards [Modes.match_cut hd ha hl, truncation hd ha N] with s h h' q
  rw [h q]
  exact h' q

theorem spectral_gap {m : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → Space3 → ℂ)
      (M : Modes D K) (L : ℝ → Modes.Plane → Modes.Coeff K),
      b < m + δ ∧ Spatial D a ∧ M.Lines a L ∧ Rates m b a) : D/2 ≤ m := by
  apply analytic_gap hm hd
  intro δ hδ
  obtain ⟨b,a,M,L,hb,ha,hl,hr⟩ := words δ hδ
  exact ⟨b,full a,M.J L,hb,build_approximation hd ha hl hr⟩

#print axioms Modes.hol
#print axioms Modes.match_cut
#print axioms Modes.growth
#print axioms build_approximation
#print axioms spectral_gap
/-- Change of spectral variables for either orientation of a tail. -/
lemma normalized_energy {E σ : ℝ} (hd : 0 < D) (he : D ≤ E) (hs : |σ| = 1)
    (q : ℂ) : |σ/E| * D ≤ 1 ∧
    (E : ℂ) * (1 + q * (I * (↑(σ/E) : ℂ))) = E + I * σ * q := by
  have hp := hd.trans_le he
  constructor
  · rw [abs_div, hs, _root_.abs_of_pos hp, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ hp, one_mul]
    exact he
  · have hn : (E : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    rw [ofReal_div]
    field_simp
    ring

end
end SpinGap
