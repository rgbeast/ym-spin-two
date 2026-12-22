import Profile
import Mathlib.Analysis.Distribution.FourierSchwartz

open MeasureTheory Set Filter Topology
open scoped FourierTransform RealInnerProductSpace
namespace SpinGap
noncomputable section
namespace Pairing
abbrev V := EuclideanSpace ℝ (Fin 3)
def coords (v : V) : Space3 := (v 0,v 1,v 2)
def vec (x : Space3) : V := ![x.1,x.2.1,x.2.2]

def basisChange : V ≃L[ℝ] Space3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := coords
      invFun := vec
      left_inv := by intro v; ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma measure_coords : MeasurePreserving coords volume dx := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ => ℝ))
  have g := h.comp ((volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).comp
    (PiLp.volume_preserving_equiv (Fin 3)))
  exact g

def dot (k x : Space3) : ℝ := k.1*x.1+k.2.1*x.2.1+k.2.2*x.2.2

lemma inner_coords (v : V) (x : Space3) : ⟪v,vec x⟫ = dot (coords v) x := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, vec, dot, coords]
  ring

def position (x : Space3) := (2*Real.pi)⁻¹ • vec x
def wave (k x : Space3) := Complex.exp (-Complex.I * ↑(dot k x))

lemma phase_coords (v : V) (x : Space3) :
    Complex.exp (↑(-2 * Real.pi * ⟪v, position x⟫) * Complex.I) = wave (coords v) x := by
  unfold position wave
  rw [real_inner_smul_right,inner_coords]
  have he : -2 * Real.pi * ((2*Real.pi)⁻¹ * dot (coords v) x) = -dot (coords v) x := by
    field_simp
    ring
  rw [he,Complex.ofReal_neg,neg_mul,neg_mul,mul_comm]

def shift (q : ℝ) : Space3 := (q,0,0)
def packet (u : Kernel) (q r : ℝ) (k : Space3) :=
  (r⁻¹^3) • Profile.shape u (r⁻¹ • (k-shift q))

lemma packet_smooth (u : Kernel) (q r : ℝ) : ContDiff ℝ ⊤ (packet u q r) :=
  ((Profile.shape_reg u).comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).const_smul (r⁻¹^3)

lemma packet_compact (u : Kernel) (q : ℝ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (packet u q r) := by
  have hc : HasCompactSupport (Profile.shape u) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space3) 1)
    intro y hy
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hy (by simp [Profile.shape,u.support y h]))
  have hh := hc.comp_homeomorph ((Homeomorph.subRight (shift q)).trans
    (Homeomorph.smulOfNeZero (α := Space3) r⁻¹ (inv_ne_zero hr.ne')))
  exact hh.smul_left (f := fun _ => r⁻¹^3)

def frequency (u : Kernel) (q : ℝ) {r : ℝ} (hr : 0 < r) : SchwartzMap V ℂ where
  toFun v := packet u q r (coords v)
  smooth' := (packet_smooth u q r).comp basisChange.contDiff
  decay' := by
    intro k j
    let f := packet u q r ∘ coords
    have hf : ContDiff ℝ ⊤ f := (packet_smooth u q r).comp basisChange.contDiff
    have hs : HasCompactSupport f := (packet_compact u q hr).comp_homeomorph basisChange.toHomeomorph
    have hi : HasCompactSupport (iteratedFDeriv ℝ j f) := hs.iteratedFDeriv j
    have hc : Continuous (fun v => ‖v‖^k * ‖iteratedFDeriv ℝ j f v‖) :=
      (continuous_norm.pow _).mul (hf.continuous_iteratedFDeriv le_top).norm
    obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B 0,fun v => ?_⟩
    change ‖v‖^k * ‖iteratedFDeriv ℝ j f v‖ ≤ _
    by_cases h : iteratedFDeriv ℝ j f v = 0
    · simp [h]
    exact (le_abs_self _).trans ((hB v (subset_closure h)).trans (le_max_left _ _))

lemma rescale (F : Space3 → ℂ) (q : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ k, (r⁻¹^3) • F (r⁻¹ • (k-shift q)) ∂dx) = ∫ y, F y ∂dx := by
  have hd : FiniteDimensional.finrank ℝ Space3 = 3 := by
    simp [Space3,FiniteDimensional.finrank_prod,FiniteDimensional.finrank_self]
  have hh : dx.IsAddHaarMeasure := inferInstance
  letI : dx.IsAddLeftInvariant := hh.toIsAddLeftInvariant
  have tr := integral_add_left_eq_self (μ := dx) (fun k => F (r⁻¹ • k)) (-shift q)
  simp only [add_comm (-shift q),← sub_eq_add_neg] at tr
  rw [integral_smul,tr,
    Measure.integral_comp_inv_smul_of_nonneg dx F hr.le,hd,smul_smul,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]

lemma wave_shift (q r : ℝ) (x y : Space3) :
    wave (r • y + shift q) x =
      Complex.exp (-Complex.I * q * x.1) * phase r (y,x) := by
  unfold wave phase arg
  rw [← Complex.exp_add]
  congr 1
  simp [dot,shift]
  ring

def spatial (u : Kernel) (q : ℝ) {r : ℝ} (hr : 0 < r) : SchwartzMap V ℂ :=
  SchwartzMap.fourierTransformCLE ℂ (frequency u q hr)

lemma spatial_formula (u : Kernel) (q : ℝ) {r : ℝ} (hr : 0 < r) (x : Space3) :
    spatial u q hr (position x) =
      ∫ y, u.φ y • wave (r • y + shift q) x ∂dx := by
  change 𝓕 (⇑(frequency u q hr)) (position x) = _
  rw [Real.fourierIntegral_eq']
  let F := fun y => u.φ y • wave (r • y + shift q) x
  let G := fun k => (r⁻¹^3) • F (r⁻¹ • (k-shift q))
  have hm : MeasurableEmbedding coords :=
    (show Continuous coords from basisChange.continuous).measurableEmbedding basisChange.injective
  apply Eq.trans _ (rescale F q hr)
  apply Eq.trans _ (measure_coords.integral_comp hm G)
  apply integral_congr_ae
  filter_upwards with v
  rw [phase_coords]
  change wave (coords v) x • packet u q r (coords v) = G (coords v)
  dsimp only [G,F,packet,Profile.shape]
  rw [smul_inv_smul₀ hr.ne',sub_add_cancel]
  simp only [Complex.real_smul,smul_eq_mul]
  ring

lemma average_eq (u : Kernel) (b : C(Space3,ℂ)) (hi : Integrable b dx)
    (q : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, b x * spatial u q hr (position x) ∂dx) = smooth (fun _ => b) u.φ 0 q r := by
  have hu : Integrable u.φ dx := by
    apply u.regular.continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space3) 1)
    intro y hy
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hy (u.support _ h))
  have ha : Integrable (amp u.φ b q) dxy := by
    apply (hu.norm.prod_mul hi.norm).mono' (amp_cont u b q).aestronglyMeasurable
    filter_upwards with p
    rw [amp,norm_smul,phase_norm]
  obtain ⟨hg,he⟩ := smooth_prod u b q r ha
  rw [← he,integral_prod_symm _ hg]
  apply integral_congr_ae
  filter_upwards with x
  rw [spatial_formula,← smul_eq_mul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [wave_shift,amp,oscillate,Complex.real_smul,smul_eq_mul]
  ring

def inverse (h : SchwartzMap V ℂ) : SchwartzMap V ℂ :=
  (SchwartzMap.fourierTransformCLE ℂ).symm h

lemma inverse_profile (u : Kernel) (s q : ℝ) {r : ℝ} (hr : 0 < r) (p : Momenta) :
    Real.exp (-(s-4)*meanE p) • inverse (spatial u q hr) (vec (Profile.momentum p)) =
      Profile.product u s q r p := by
  rw [inverse, spatial, ContinuousLinearEquiv.symm_apply_apply, Profile.product_value]
  change Real.exp _ • packet u q r (Profile.momentum p) = _
  have h : r⁻¹ • (Profile.momentum p - shift q) =
      ((transfer p-q)/r,(p.1.2.2.1-p.2.2.2.1)/r,(p.1.2.2.2-p.2.2.2.2)/r) := by
    ext <;> simp [Profile.momentum,shift,transfer,div_eq_mul_inv] <;> ring
  rw [packet,h]
  rfl

def positive (h : SchwartzMap V ℂ) (k : Space3) : ℂ :=
  ∫ x, Complex.exp (Complex.I * ↑(dot k x)) * h (position x) ∂dx

lemma positive_eq (h : SchwartzMap V ℂ) (k : Space3) :
    positive h k = (2*Real.pi)^3 • inverse h (vec k) := by
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let F := fun x : Space3 => Complex.exp (Complex.I * ↑(c * dot x k)) * h (vec x)
  have hd : FiniteDimensional.finrank ℝ Space3 = 3 := by
    simp [Space3,FiniteDimensional.finrank_prod,FiniteDimensional.finrank_self]
  have him : inverse h (vec k) = ∫ x, F x ∂dx := by
    have hm : MeasurableEmbedding coords :=
      (show Continuous coords from basisChange.continuous).measurableEmbedding basisChange.injective
    rw [inverse,SchwartzMap.fourierTransformCLE_symm_apply,Real.fourierIntegralInv_eq',
      ← measure_coords.integral_comp hm F]
    apply integral_congr_ae
    filter_upwards with v
    have hv : vec (coords v) = v := basisChange.symm_apply_apply v
    dsimp only [F,c]
    rw [inner_coords,hv,smul_eq_mul,mul_comm _ Complex.I]
  rw [him,← hd,← Measure.integral_comp_inv_smul_of_nonneg dx F hc.le]
  apply integral_congr_ae
  filter_upwards with x
  have hv : vec (c⁻¹ • x) = c⁻¹ • vec x := basisChange.symm.map_smul _ _
  have he : c * dot (c⁻¹ • x) k = dot k x := by
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    ring
  dsimp only [F]
  rw [hv,he]
  rfl

/-- Distributional position-space identity on arbitrary Schwartz tests.
The spectral phase is positive and has no normalization factor. -/
structure WeakSpectrum (m : ℝ) (a : ℝ → C(Space3,ℂ)) extends Kernel where
  W : Tempered
  supported : SupportedOn m W
  weak : ∀ᶠ s in atTop, ∀ h : SchwartzMap V ℂ, ∃ f : Tests,
    (∀ p ∈ shell m, ⇑f =ᶠ[𝓝 p] (fun z =>
      Real.exp (-(s-4)*meanE z) • positive h (Profile.momentum z))) ∧
    W f = ∫ x, a s x * h (position x) ∂dx

variable {m D : ℝ} {a : ℝ → C(Space3,ℂ)}

def WeakSpectrum.toFourier (T : WeakSpectrum m a)
    (hi : ∀ᶠ s in atTop, Integrable (⇑(a s)) dx) : FourierSpectrum m (fun s => ⇑(a s)) where
  toKernel := T.toKernel
  W := (Complex.ofReal ((2*Real.pi)^3)) • T.W
  supported := by
    intro f hf
    rw [ContinuousLinearMap.smul_apply,T.supported f hf,smul_zero]
  pairing := by
    filter_upwards [T.weak,hi] with s hw hsint q r hs hr hr1
    obtain ⟨f,hf,he⟩ := hw (spatial T.toKernel q hr)
    apply Eq.trans _ (he.trans (average_eq T.toKernel (a s) hsint q hr))
    rw [ContinuousLinearMap.smul_apply, ← _root_.map_smul T.W]
    apply T.supported.congr
    intro p hp
    filter_upwards [hf p hp,
      (Profile.explicitHeat T.toKernel).test_near m zero_lt_one le_rfl s q r hs hr hr1 hp]
      with z hz ht
    change (Complex.ofReal ((2*Real.pi)^3)) •
      ((Profile.explicitHeat T.toKernel).test m zero_lt_one le_rfl s q r hs hr hr1 z) = f z
    rw [ht,hz,positive_eq,smul_comm (Real.exp _) ((2*Real.pi)^3),inverse_profile]
    rw [Complex.real_smul,smul_eq_mul]
    rfl

end Pairing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Operator.weak_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Operator.Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Pairing.WeakSpectrum m a)) :
    D/2 ≤ m := by
  apply Operator.fourier_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,⟨f⟩,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,⟨f⟩,hw,⟨T.toFourier ((f.pointwise hd).spatial hd).integrable⟩⟩

#print axioms Pairing.measure_coords
#print axioms Pairing.phase_coords
#print axioms Pairing.frequency
#print axioms Pairing.rescale
#print axioms Pairing.spatial_formula
#print axioms Pairing.average_eq
#print axioms Pairing.inverse_profile
#print axioms Pairing.positive_eq
#print axioms Pairing.WeakSpectrum.toFourier
#print axioms Operator.weak_gap
end
end SpinGap
