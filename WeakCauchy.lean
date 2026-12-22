import SchwartzIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Holomorphy tested against arbitrary tempered distributions.
Use the Cauchy integral formula on a single small circle. Continuity
is required in Schwartz space, complex differentiability only after
point evaluation. -/
open MeasureTheory Set Filter Topology Metric Complex
open scoped Real NNReal
namespace SpinGap.SchwartzIntegral
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {G : ℂ → SchwartzMap P ℂ} {c w : ℂ} {R : ℝ}

def contour (G : ℂ → SchwartzMap P ℂ) (c : ℂ) (R : ℝ) (w : ℂ) (x : ℝ) :=
  deriv (circleMap c R) x • (circleMap c R x - w)⁻¹ • G (circleMap c R x)

lemma contour_cont (hc : ContinuousOn G (closedBall c R)) (hw : w ∈ ball c R) :
    Continuous (contour G c R w) := by
  have hr : 0 < R := dist_nonneg.trans_lt hw
  have hm (x : ℝ) := circleMap_mem_sphere c hr.le x
  have ha : Continuous (fun x => G (circleMap c R x)) :=
    hc.comp_continuous (continuous_circleMap _ _) (fun x => sphere_subset_closedBall (hm x))
  have hd : Continuous (deriv (circleMap c R)) := by
    simp_rw [show deriv (circleMap c R) = fun x => circleMap 0 R x * I from
      funext (deriv_circleMap c R)]
    exact (continuous_circleMap _ _).mul continuous_const
  have hne (x : ℝ) : circleMap c R x - w ≠ 0 := by
    intro h
    have hh := hm x
    rw [sub_eq_zero.mp h,mem_sphere] at hh
    exact (ne_of_lt (mem_ball.mp hw)) hh
  exact hd.smul ((((continuous_circleMap c R).sub continuous_const).inv₀ hne).smul ha)

lemma contour_sum (hc : ContinuousOn G (closedBall c R)) (hw : w ∈ ball c R) :
    SummableTests (volume.restrict (Ioc (0:ℝ) (2*π))) (contour G c R w) := by
  have h := contour_cont hc hw
  exact ⟨h,fun k j => (((sn_cont k j).comp h).continuousOn.integrableOn_Icc).mono_set
    Ioc_subset_Icc_self⟩

theorem cauchy (W : SchwartzMap P ℂ →L[ℂ] ℂ)
    (hc : ContinuousOn G (closedBall c R)) (hw : w ∈ ball c R)
    (hd : ∀ p : P, DiffContOnCl ℂ (fun z => G z p) (ball c R)) :
    ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • W (G z)) = W (G w) := by
  have h := contour_sum hc hw
  have he : (2 * π * I : ℂ)⁻¹ • h.test = G w := by
    apply SchwartzMap.ext
    intro p
    rw [SchwartzMap.smul_apply]
    change (2 * π * I : ℂ)⁻¹ • (∫ t in Ioc (0:ℝ) (2*π), contour G c R w t p) = G w p
    have hh := (hd p).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
    rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)] at hh
    simpa only [contour,SchwartzMap.smul_apply] using hh
  rw [← he,_root_.map_smul,interchange h W]
  rw [circleIntegral,intervalIntegral.integral_of_le (by positivity)]
  simp only [contour,_root_.map_smul]

theorem analytic (W : SchwartzMap P ℂ →L[ℂ] ℂ)
    (hc : ContinuousOn G (closedBall c R)) (hr : 0 < R)
    (hd : ∀ p : P, DiffContOnCl ℂ (fun z => G z p) (ball c R)) :
    AnalyticAt ℂ (fun z => W (G z)) c := by
  lift R to ℝ≥0 using hr.le
  have hi : CircleIntegrable (fun z => W (G z)) c R :=
    ((W.continuous.comp_continuousOn hc).mono sphere_subset_closedBall).circleIntegrable R.2
  have h := hasFPowerSeriesOn_cauchy_integral hi hr
  apply h.analyticAt.congr
  filter_upwards [ball_mem_nhds c hr] with w hw
  exact cauchy W hc hw hd

end
end SpinGap.SchwartzIntegral

#print axioms SpinGap.SchwartzIntegral.contour_sum
#print axioms SpinGap.SchwartzIntegral.cauchy
#print axioms SpinGap.SchwartzIntegral.analytic
