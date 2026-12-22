import WeakCauchy
import Residual
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Fourier–Laplace values inside a cone of strict damping.
No boundary regularity of the distribution is required. -/
open MeasureTheory Set Filter Topology Metric
namespace SpinGap.Residual
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Set P} {L K : Form P} {c : ℝ}

def interior (A : Set P) : Set (Form P) :=
  {L | ∃ c : ℝ, 0 < c ∧ Damped A c L}

lemma Damped.perturb (hd : Damped A c L) (hk : dist K L < c/2) :
    Damped A (c/2) K := by
  intro p hp
  have h := (Complex.re_le_abs ((K-L) p)).trans ((K-L).le_opNorm p)
  rw [dist_eq_norm] at hk
  rw [ContinuousLinearMap.sub_apply,Complex.sub_re] at h
  linarith [hd p hp,mul_le_mul_of_nonneg_right hk.le (norm_nonneg p)]

lemma interior_open (A : Set P) : IsOpen (interior A) := by
  apply Metric.isOpen_iff.mpr
  rintro L ⟨c,hc,hd⟩
  exact ⟨c/2,half_pos hc,fun _ hk => ⟨c/2,half_pos hc,hd.perturb hk⟩⟩

lemma interior_convex (A : Set P) : Convex ℝ (interior A) := by
  rintro L ⟨c,hc,hl⟩ K ⟨d,hd,hk⟩ a b ha hb he
  have hp := lt_min hc hd
  refine ⟨min c d,hp,fun p h => ?_⟩
  have h₁ := (hl p h).trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (min_le_left c d) (norm_nonneg _)))
  have h₂ := (hk p h).trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (min_le_right c d) (norm_nonneg _)))
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun t => t * (min c d * ‖p‖)) he]

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

open scoped Classical in
def packet (A : Set P) (L : Form P) : SchwartzMap P ℂ :=
  if h : L ∈ interior A then test h.choose_spec.1 L h.choose_spec.2 else 0

lemma packet_apply (h : L ∈ interior A) (p : P) :
    packet A L p = cutoff A zero_lt_one p • Complex.exp (L p) := by
  rw [packet,dif_pos h]
  rfl

lemma packet_near (h : L ∈ interior A) {p : P} (hp : p ∈ A) :
    ⇑(packet A L) =ᶠ[𝓝 p] fun y => Complex.exp (L y) := by
  rw [packet,dif_pos h]
  exact test_near _ _ _ hp

theorem packet_cont (h : L ∈ interior A) : ContinuousAt (packet A) L := by
  obtain ⟨c,hc,hd⟩ := h
  let U := closedBall L (c/4)
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_closedBall L (c/4))
  have hh (u : U) : Damped A (c/2) u.val :=
    hd.perturb ((mem_closedBall.mp u.property).trans_lt (by linarith))
  have ht := continuous_test (A := A) (half_pos hc) (L := fun u : U => u.val)
    continuous_subtype_val hh
  have he : Continuous (fun u : U => packet A u.val) := by
    convert ht using 1
    funext u
    apply SchwartzMap.ext
    exact fun p => packet_apply ⟨_,half_pos hc,hh u⟩ p
  have hct : ContinuousOn (packet A) U := continuousOn_iff_continuous_restrict.mpr he
  exact hct.continuousAt
    (closedBall_mem_nhds L (by positivity : 0 < c/4))

def line (L K : Form P) (z : ℂ) := L + z • K
def domain (A : Set P) (L K : Form P) := line L K ⁻¹' interior A

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma line_cont (L K : Form P) : Continuous (line L K) :=
  continuous_const.add (continuous_id.smul continuous_const)

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma domain_open (A : Set P) (L K : Form P) : IsOpen (domain A L K) :=
  (interior_open A).preimage (line_cont _ _)

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma domain_connected (A : Set P) (L K : Form P) :
    IsPreconnected (domain A L K) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb he
  have h := interior_convex A hx hy ha hb he
  have he' : line L K (a • x + b • y) = a • line L K x + b • line L K y := by
    ext1 p
    simp only [line,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      add_smul,smul_add,smul_assoc]
    rw [add_add_add_comm,← add_smul,he,one_smul]
  exact show line L K _ ∈ _ from he'.symm ▸ h

theorem line_analytic (W : SchwartzMap P ℂ →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun z => W (packet A (line L K z))) (domain A L K) := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((domain_open A L K).mem_nhds hz)
  apply SchwartzIntegral.analytic W (G := fun z => packet A (line L K z)) _ hr
  · intro p
    have hall : Differentiable ℂ (fun w : ℂ =>
        cutoff A zero_lt_one p • Complex.exp (L p + w * K p)) := by
      simp only [Complex.real_smul]
      exact (differentiable_const _).mul ((differentiable_const _).add
        (differentiable_id.mul (differentiable_const _))).cexp
    have he (w : ℂ) (hw : w ∈ closedBall z r) :
        packet A (line L K w) p =
          cutoff A zero_lt_one p • Complex.exp (L p + w * K p) := packet_apply (hr' hw) _
    refine ⟨?_,?_⟩
    · exact hall.differentiableOn.congr (fun w hw => he w (ball_subset_closedBall hw))
    · rw [closure_ball z hr.ne']
      exact hall.continuous.continuousOn.congr he
  · intro u hu
    exact ((packet_cont (hr' hu)).comp (line_cont L K).continuousAt).continuousWithinAt

theorem line_zero (W : SchwartzMap P ℂ →L[ℂ] ℂ)
    (hl : L ∈ interior A) {z : ℂ} (hz : line L K z ∈ interior A)
    (h : ∀ᶠ t : ℝ in 𝓝 0, W (packet A (line L K t)) = 0) :
    W (packet A (line L K z)) = 0 := by
  let g := fun u => W (packet A (line L K u))
  have hc : (0:ℂ) ∈ closure ({u | g u = 0} \ {0}) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr hε)
    have hm : b ∈ ball (0:ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hb]
      exact (lt_min_iff.mp hb').1
    refine ⟨↑b,⟨hr' hm,Complex.ofReal_ne_zero.mpr hb.ne'⟩,?_⟩
    rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact (lt_min_iff.mp hb').2
  have h₀ : 0 ∈ domain A L K := by
    change L + (0 : ℂ) • K ∈ interior A
    rw [show (0:ℂ) • K = 0 from by ext1 p; simp,add_zero]
    exact hl
  exact (line_analytic W).eqOn_of_preconnected_of_mem_closure (analyticOnNhd_const (v := 0))
    (domain_connected A L K) h₀ hc hz

end
end SpinGap.Residual
#print axioms SpinGap.Residual.packet_cont
#print axioms SpinGap.Residual.line_analytic
#print axioms SpinGap.Residual.line_zero
