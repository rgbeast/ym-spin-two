import Smooth

/-! The explicit compact cutoff separating the two groups of the word.
All derivatives here are real spacetime derivatives. -/
open Set Filter Topology Function MeasureTheory
namespace SpinGap.Flux
noncomputable section
namespace Window
open Real

def ramp (t : ℝ) := smoothTransition (t + 1/2)
def η := deriv ramp
def gate (t : ℝ) := smoothTransition ((4-t^2)/3)

def cube (x : Space3) := gate x.1 * gate x.2.1 * gate x.2.2
def box (y : Space4) := gate y.1 * cube y.2

lemma gate_mem (t : ℝ) : gate t ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

lemma gate_one {t : ℝ} (ht : ‖t‖ ≤ 1) : gate t = 1 := by
  rw [Real.norm_eq_abs] at ht
  apply smoothTransition.one_of_one_le
  nlinarith [abs_le.mp ht |>.1,abs_le.mp ht |>.2]

lemma gate_support {t : ℝ} (h : gate t ≠ 0) : ‖t‖ ≤ 2 := by
  by_contra! hn
  apply h
  apply smoothTransition.zero_of_nonpos
  rw [Real.norm_eq_abs] at hn
  rcases lt_abs.mp hn with h₁|h₁ <;> nlinarith

lemma gate_smooth : ContDiff ℝ ⊤ gate := by
  apply Real.smoothTransition.contDiff.comp (f := fun t : ℝ => (4 - t^2)/3)
  exact (contDiff_const.sub (contDiff_id.pow 2)).div_const 3

lemma cube_smooth : ContDiff ℝ ⊤ cube := by
  unfold cube
  exact ((gate_smooth.comp contDiff_fst).mul
    (gate_smooth.comp (contDiff_fst.comp contDiff_snd))).mul
    (gate_smooth.comp (contDiff_snd.comp contDiff_snd))

lemma box_smooth : ContDiff ℝ ⊤ box :=
  (gate_smooth.comp contDiff_fst).mul (cube_smooth.comp contDiff_snd)

lemma cube_one {x : Space3} (hx : ‖x‖ ≤ 1) : cube x = 1 := by
  simp only [Prod.norm_def,max_le_iff] at hx
  rw [cube,gate_one hx.1,gate_one hx.2.1,gate_one hx.2.2,one_mul,one_mul]

lemma box_one {y : Space4} (hy : ‖y‖ ≤ 1) : box y = 1 := by
  rw [Prod.norm_def,max_le_iff] at hy
  rw [box,gate_one hy.1,cube_one hy.2,one_mul]

lemma box_compact : HasCompactSupport box := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space4) 2)
  intro y hy
  change box y ≠ 0 at hy
  simp only [box,cube,mul_ne_zero_iff] at hy
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨gate_support hy.1,gate_support hy.2.1.1,gate_support hy.2.1.2,gate_support hy.2.2⟩

lemma cube_size (x : Space3) : ‖cube x‖ ≤ 1 := by
  have h (t : ℝ) : ‖gate t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (gate_mem t).1]
    exact (gate_mem t).2
  rw [cube,norm_mul,norm_mul]
  simpa using mul_le_mul (mul_le_mul (h x.1) (h x.2.1) (norm_nonneg _) zero_le_one)
    (h x.2.2) (norm_nonneg _) (by norm_num)

lemma ramp_smooth : ContDiff ℝ ⊤ ramp := by
  apply Real.smoothTransition.contDiff.comp (f := fun t : ℝ => t + 1/2)
  exact contDiff_id.add contDiff_const

lemma ramp_size (t : ℝ) : ‖ramp t‖ ≤ 1 := by
  rw [ramp,Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

lemma ramp_high {t : ℝ} (ht : 1/2 < t) : ramp =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [lt_mem_nhds ht] with s hs
  exact smoothTransition.one_of_one_le (by change _ ≤ s + 1/2; linarith)

lemma ramp_low {t : ℝ} (ht : t < -(1/2)) : ramp =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [gt_mem_nhds ht] with s hs
  exact smoothTransition.zero_of_nonpos (by change s + 1/2 ≤ _; linarith)

lemma η_smooth : ContDiff ℝ ⊤ η :=
  (ramp_smooth.fderiv_right (m := ⊤) le_top).clm_apply (contDiff_const (c := (1:ℝ)))

lemma η_support {t : ℝ} (ht : η t ≠ 0) : ‖t‖ ≤ 1/2 := by
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · by_contra! hn
    apply ht
    rw [η,(ramp_low hn).deriv_eq]
    simp
  · by_contra! hn
    apply ht
    rw [η,(ramp_high hn).deriv_eq]
    simp

lemma η_compact : HasCompactSupport η := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) (1/2))
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  exact η_support hy

lemma η_mass : ∫ t, η t = 1 := by
  have hlo : Tendsto ramp atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (-(1/2):ℝ)] with t ht
    exact (ramp_low ht).eq_of_nhds.symm
  have hhi : Tendsto ramp atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1/2:ℝ)] with t ht
    exact (ramp_high ht).eq_of_nhds.symm
  simpa using integral_of_hasDerivAt_of_tendsto
    (fun y => (ramp_smooth.differentiable le_top y).hasDerivAt)
    (η_smooth.continuous.integrable_of_hasCompactSupport η_compact) hlo hhi

def window (R : ℝ) (y : Space4) := box (R⁻¹ • y)
def χ (R : ℝ) (y : Space4) := ramp y.1 * window R y
def center (R : ℝ) (y : Space4) := η y.1 * window R y
def rim (R : ℝ) (i : Ix) (y : Space4) := ramp y.1 * partialD i (window R) y

variable {R : ℝ} {y : Space4}

lemma window_smooth (R : ℝ) : ContDiff ℝ ⊤ (window R) :=
  box_smooth.comp (contDiff_const.smul contDiff_id)

lemma window_compact (hR : 0 < R) : HasCompactSupport (window R) :=
  box_compact.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))

lemma window_one (hy : ‖y‖ < R) : window R =ᶠ[𝓝 y] fun _ => 1 := by
  have hr : 0 < R := lt_of_le_of_lt (norm_nonneg _) hy
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with z hz
  apply box_one
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
  exact le_of_lt hz

lemma center_eq (hR : 1 ≤ R) (x : Space3) (t : ℝ) :
    center R (t,x) = η t * cube (R⁻¹ • x) := by
  by_cases h : η t = 0
  · simp [center,h]
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hg : gate (R⁻¹ • t) = 1 := by
    apply gate_one
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
    linarith [η_support h]
  simp only [center,window,box,Prod.smul_fst,Prod.smul_snd,hg,one_mul]

lemma ramp4_smooth : ContDiff ℝ ⊤ (fun y : Space4 => ramp y.1) :=
  ramp_smooth.comp contDiff_fst

lemma ramp4_deriv (i : Ix) (y : Space4) :
    partialD i (fun x : Space4 => ramp x.1) y = if i = 0 then η y.1 else 0 := by
  have h := ((ramp_smooth.differentiable le_top (coord 0 y)).hasDerivAt).comp_hasFDerivAt
    y (coord 0).hasFDerivAt
  change fderiv ℝ (ramp ∘ coord 0) y (axis i) = _
  rw [h.fderiv,ContinuousLinearMap.smul_apply,axis_coord,time_coord]
  simp [η,smul_eq_mul,mul_ite]

lemma grad_split (R : ℝ) (i : Ix) (y : Space4) :
    partialD i (χ R) y = (if i = 0 then center R y else 0) + rim R i y := by
  unfold χ
  rw [d_mul i ramp4_smooth (window_smooth R),ramp4_deriv]
  unfold center rim
  split_ifs <;> ring

lemma rim_zero (i : Ix) (hy : ‖y‖ < R) :
    rim R i =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [d_constant i (window_one hy)] with x hx
  simp [rim,hx]

lemma window_deriv (R : ℝ) (i : Ix) (y : Space4) :
    partialD i (window R) y = R⁻¹ * partialD i box (R⁻¹ • y) := by
  let L : Space4 →L[ℝ] Space4 := R⁻¹ • ContinuousLinearMap.id ℝ Space4
  change fderiv ℝ (box ∘ L) y (axis i) = _
  rw [fderiv.comp y (box_smooth.differentiable le_top _) L.differentiableAt,L.fderiv,
    ContinuousLinearMap.comp_apply]
  simp [L,partialD]

lemma rim_bound (a i : Ix) :
    ∃ B : ℝ, ∀ R : ℝ, ∀ y : Space4, ‖coord a y * rim R i y‖ ≤ B := by
  have hc : HasCompactSupport (fun z => coord a z * partialD i box z) :=
    (d_compact i box_compact).mul_left
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous
    ((coord a).continuous.mul (d_smooth i box_smooth).continuous)
  refine ⟨B,?_⟩
  intro R y
  have he : coord a y * rim R i y =
      ramp y.1 * (coord a (R⁻¹ • y) * partialD i box (R⁻¹ • y)) := by
    rw [rim,window_deriv,_root_.map_smul,smul_eq_mul]
    ring
  rw [he,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_size _)).trans (hB _)

end Window

/-- Compact external supports fit into a fixed box, on either side of
the time interval used by the insertion. -/
structure Region where
  F : Set Space4
  L : ℝ
  size : ∀ y ∈ F, ‖y‖ ≤ L
  apart : ∀ y ∈ F, 1 < y.1 ∨ y.1 < -1

namespace Region
open Window
variable (S : Region) {R : ℝ}

lemma values (h : S.L < R) {y : Space4} (hy : y ∈ S.F) :
    χ R =ᶠ[𝓝 y] fun _ => if 0 < y.1 then 1 else 0 := by
  have hw := window_one ((S.size _ hy).trans_lt h)
  rcases S.apart y hy with hp|hn
  · have he := (ramp_high (t := y.1) (by linarith)).comp_tendsto continuous_fst.continuousAt
    filter_upwards [hw,he] with x hx hh
    change ramp x.1 = 1 at hh
    simp [χ,hh,hx,show 0 < y.1 by linarith]
  · have he := (ramp_low (t := y.1) (by linarith)).comp_tendsto continuous_fst.continuousAt
    filter_upwards [he] with x hh
    change ramp x.1 = 0 at hh
    simp [χ,hh,show ¬ 0 < y.1 by linarith]

def cut (h : S.L < R) (hr : 0 < R) : WardCut S.F where
  χ := χ R
  smooth := ramp4_smooth.mul (window_smooth _)
  compact := (window_compact hr).mul_left
  values := fun _ => S.values h

def mid (R : ℝ) (hr : 0 < R) : Test S.F := by
  refine ⟨center R,(η_smooth.comp contDiff_fst).mul (window_smooth _),
    (window_compact hr).mul_left,?_⟩
  intro y hy
  have he : (fun x : Space4 => ramp x.1) =ᶠ[𝓝 y] fun _ => if 0 < y.1 then 1 else 0 := by
    rcases S.apart y hy with hp|hn
    · rw [if_pos (show 0 < y.1 by linarith)]
      exact (ramp_high (t := y.1) (by linarith)).comp_tendsto continuous_fst.continuousAt
    · rw [if_neg (show ¬ 0 < y.1 by linarith)]
      exact (ramp_low (t := y.1) (by linarith)).comp_tendsto continuous_fst.continuousAt
  filter_upwards [d_constant 0 he] with x hx
  rw [ramp4_deriv,if_pos rfl] at hx
  simp [Window.center,hx]

def outer (h : S.L < R) (hr : 0 < R) (i : Ix) : Test S.F := by
  refine ⟨rim R i,ramp4_smooth.mul (d_smooth i (window_smooth _)),
    (d_compact i (window_compact hr)).mul_left,?_⟩
  exact fun y hy => rim_zero i ((S.size _ hy).trans_lt h)

theorem grad (h : S.L < R) (hr : 0 < R) (i : Ix) :
    (S.cut h hr).grad i = (if i = 0 then S.mid R hr else 0) + S.outer h hr i := by
  apply Subtype.ext
  funext x
  change partialD i (χ R) x = _
  rw [grad_split]
  split_ifs <;> rfl

end Region
end
end SpinGap.Flux

#print axioms SpinGap.Flux.Window.η_mass
#print axioms SpinGap.Flux.Window.rim_bound
#print axioms SpinGap.Flux.Region.grad
