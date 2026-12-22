import FixedShear

/-! An exact spin test without a sharp momentum cutoff. Pair spatial
momenta related by exchanging axes one and three. The window can be
the squared Fourier amplitude of a compactly supported spatial test. -/
open MeasureTheory Set Filter Topology Metric
namespace SpinGap.Shear
open FreeScalar
noncomputable section

lemma norm_le_energy (M : ℝ) (k : Space3) : ‖k‖ ≤ energy M k := by
  have he := energy_sq M k
  have hp : 0 ≤ energy M k := Real.sqrt_nonneg _
  unfold Spectrum.sq Pairing.dot at he
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg M,sq_nonneg k.1,sq_nonneg k.2.1,sq_nonneg k.2.2]

/-- A uniform spatial moment bound after the fixed heat damping,
including mass zero. -/
lemma kernel_moment (n : ℕ) (spin : Bool) {t : ℝ} (ht : 0 ≤ t) (k : Space3) (M : ℝ) :
    ‖kernel spin t k M‖ * ‖k‖^4 ≤
      ((↑(n+7).factorial : ℝ) * Real.exp 1) * SpinGap.weight n k := by
  let e := energy M k
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hk : ‖k‖ ≤ e := norm_le_energy M k
  have h : (1+e)^(n+7) ≤ Real.exp (1+e) * ↑(n+7).factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < ↑(n+7).factorial)).mp
      (Real.pow_div_factorial_le_exp (1+e) (by positivity) _)
  rw [SpinGap.weight,Real.rpow_neg (by positivity),Real.rpow_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ Real.exp (-e) * e^3 * ‖k‖^4 * (1+‖k‖)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (kernel_small spin ht k M) (by positivity)) (by positivity)
    _ = Real.exp (-e) * ((1+‖k‖)^n * (‖k‖^4 * e^3)) := by ring
    _ ≤ Real.exp (-e) * ((1+e)^n * ((1+e)^4 * (1+e)^3)) := by
      gcongr <;> linarith
    _ = Real.exp (-e) * (1+e)^(n+7) := by ring
    _ ≤ Real.exp (-e) * (Real.exp (1+e) * ↑(n+7).factorial) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,show -e+(1+e) = 1 by ring,mul_comm]

lemma fourth_moment (spin : Bool) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun k => ‖k‖^4 * part spin ν t k) dx := by
  let n := FiniteDimensional.finrank ℝ Space3 + 1
  have hi : Integrable (SpinGap.weight n) dx := by
    apply integrable_one_add_norm
    dsimp [n]
    exact_mod_cast Nat.lt_succ_self _
  let C : ℝ := ↑(n+7).factorial * Real.exp 1
  apply ((hi.const_mul C).mul_const (ν univ).toReal).mono'
    (((continuous_norm.pow 4).mul (part_cont spin ν ht)).aestronglyMeasurable)
  filter_upwards with k
  rw [mul_comm (‖k‖^4),part,← integral_mul_right]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with M
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖^4)]
  exact kernel_moment n spin ht k M

structure Aperture where
  w : Space3 → ℝ
  continuous : Continuous w
  nonneg : ∀ k, 0 ≤ w k
  bound : ∀ k, w k ≤ 1
  unit : w 0 = 1
  symmetric : ∀ k, w (swap13 k) = w k

namespace Aperture
variable (P : Aperture) {τ ν : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ν]
  {b b' t D : ℝ}

/-- The two unpaired terms are positive measurements. -/
def side (parallel : Bool) (k : Space3) :=
  P.w k * k.2.2^2 * (if parallel then k.2.2 else k.1)^2

def test (τ ν : Measure ℝ) (t : ℝ) :=
  2 * ((∫ k, P.side true k * density τ ν t k ∂dx) -
    ∫ k, P.side false k * density τ ν t k ∂dx)

lemma side_cont (i : Bool) : Continuous (P.side i) := by
  have hc := P.continuous
  unfold side
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

lemma side_le (i : Bool) (k : Space3) : |P.side i k| ≤ ‖k‖^4 := by
  have hx : |k.1| ≤ ‖k‖ := by simp [Prod.norm_def,Real.norm_eq_abs]
  have hz : |k.2.2| ≤ ‖k‖ := by simp [Prod.norm_def,Real.norm_eq_abs]
  have ha : |if i then k.2.2 else k.1| ≤ ‖k‖ := by split <;> assumption
  rw [side,abs_mul,abs_mul,abs_of_nonneg (P.nonneg _),abs_pow,abs_pow]
  apply le_trans (mul_le_mul (mul_le_mul (P.bound k) (pow_le_pow_left (abs_nonneg _) hz 2)
    (sq_nonneg _) zero_le_one) (pow_le_pow_left (abs_nonneg _) ha 2)
    (sq_nonneg _) (by positivity))
  exact le_of_eq (by ring)

lemma side_int (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (i : Bool) (ht : 0 ≤ t) :
    Integrable (fun k => P.side i k * density τ ν t k) dx := by
  have hi : Integrable (fun k => ‖k‖^4 * density τ ν t k) dx := by
    simpa only [density,mul_add] using (fourth_moment false τ ht).add (fourth_moment true ν ht)
  have hc : Continuous (density τ ν t) := (part_cont false τ ht).add (part_cont true ν ht)
  apply hi.mono ((P.side_cont i).mul hc).aestronglyMeasurable
  filter_upwards with k
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖^4),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (P.side_le i k) (norm_nonneg _)

def paired (ν : Measure ℝ) (t : ℝ) (k : Space3) :=
  P.w k * contrast (part true ν t) k

lemma paired_pos (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (k : Space3) :
    0 ≤ P.paired ν t k :=
  mul_nonneg (P.nonneg k) (spatial_pos ν ht k)

theorem paired_formula (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (ht : 0 ≤ t) :
    Integrable (P.paired ν t) dx ∧ P.test τ ν t = ∫ k, P.paired ν t k ∂dx := by
  let f := fun k => P.side true k * density τ ν t k - P.side false k * density τ ν t k
  have hi : Integrable f dx := (P.side_int τ ν true ht).sub (P.side_int τ ν false ht)
  have hr : Integrable (fun k => f (swap13 k)) dx :=
    (swap_preserves.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : P.paired ν t = fun k => f k + f (swap13 k) := by
    funext k
    have h : contrast (part false τ t) k = 0 := by
      rw [contrast_part false τ ht]
      simp only [cancel_scalar,integral_zero]
    have hh : contrast (density τ ν t) k = contrast (part true ν t) k := by
      rw [← zero_add (contrast (part true ν t) k),← h]
      unfold contrast density
      ring
    rw [paired,← hh]
    simp only [f,side,P.symmetric,contrast,delta,if_true,Bool.false_eq_true,if_false]
    simp only [swap13]
    ring
  refine ⟨by rw [he]; exact hi.add hr,?_⟩
  simp only [he]
  have hs : (∫ k, f (swap13 k) ∂dx) = ∫ k, f k ∂dx := by
    have hm : AEStronglyMeasurable f (Measure.map swap13 dx) := by
      rw [swap_preserves.map_eq]
      exact hi.aestronglyMeasurable
    rw [← integral_map swap_preserves.measurable.aemeasurable hm,
      swap_preserves.map_eq]
  rw [integral_add hi hr,hs,← two_mul,test,← integral_sub (P.side_int τ ν true ht)
    (P.side_int τ ν false ht)]

lemma paired_int (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    Integrable (P.paired ν t) dx :=
  (P.paired_formula ν ν ht).1

theorem upper (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0) :
    Exponential (P.test τ ν) D := by
  have ha : ∀ᵐ M ∂ν, M ∉ Ioo 0 D := by simpa [ae_iff] using hz
  have hs : 0 ≤ P.test τ ν 0 := by
    rw [(P.paired_formula τ ν le_rfl).2]
    exact integral_nonneg (P.paired_pos ν le_rfl)
  refine ⟨P.test τ ν 0 + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  rw [(P.paired_formula τ ν ht).2,(P.paired_formula τ ν le_rfl).2,← integral_mul_right]
  apply integral_mono_ae (P.paired_int _ ht) ((P.paired_int _ le_rfl).mul_const _)
  filter_upwards with k
  rw [paired,paired,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg k)
  rw [contrast_part true ν ht,contrast_part true ν le_rfl,← integral_mul_right]
  refine integral_mono_ae (contrast_int true ν ht k) ((contrast_int true ν le_rfl k).mul_const _) ?_
  filter_upwards [hp,ha] with M hm h
  change selected t k M ≤ selected 0 k M * _
  rw [selected_time]
  have hl : D ≤ M := le_of_not_gt fun hg => h ⟨hm,hg⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (hl.trans (energy_floor _ _)) ht))) (selected_pos _ _ _)

lemma patch_pos {r : ℝ} (hr : 0 < r) :
    0 < dx (active r ∩ {k | 0 < P.w k}) := by
  have hp : IsOpen {k | 0 < P.w k} := isOpen_lt continuous_const P.continuous
  obtain ⟨c,hc,hs⟩ := Metric.isOpen_iff.mp hp 0 (show 0 < P.w 0 by rw [P.unit]; exact one_pos)
  obtain ⟨a,ha,hb⟩ := exists_between (lt_min hr hc)
  have h : ‖((0,0,a) : Space3)‖ = a := by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos ha,ha.le]
  apply ((active_open r).inter hp).measure_pos dx
  refine ⟨(0,0,a),⟨h.trans_lt (lt_min_iff.mp hb).1,?_⟩,hs ?_⟩
  · simp [delta,ha.ne']
  · rw [mem_ball,dist_zero_right,h]
    exact (lt_min_iff.mp hb).2

theorem lower (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hl : ν (Ioo 0 b') ≠ 0) (hb : b' < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * Real.exp (-(t*b)) ≤ P.test τ ν t := by
  let U := active ((b-b')/2)
  let μ := ν.restrict (Ioo 0 b')
  have hu : MeasurableSet U := (active_open _).measurableSet
  have hpos : 0 < ∫ k in U, P.paired μ 0 k ∂dx := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (P.paired_pos μ le_rfl))
      (P.paired_int μ le_rfl).integrableOn).mpr
    apply lt_of_lt_of_le (P.patch_pos (show 0 < (b-b')/2 by linarith))
    exact measure_mono (fun k hk => ⟨(mul_pos (show 0 < P.w k from hk.2)
      (spatial_strict hl hk.1.2)).ne',hk.1⟩)
  refine ⟨_,hpos,fun t ht => ?_⟩
  rw [(P.paired_formula τ ν ht).2,← integral_mul_right]
  apply le_trans _ (setIntegral_le_integral (s := U)
    (P.paired_int ν ht) (ae_of_all _ (P.paired_pos ν ht)))
  refine integral_mono_ae ((P.paired_int μ le_rfl).integrableOn.mul_const _)
    (P.paired_int ν ht).integrableOn ?_
  filter_upwards [ae_restrict_mem hu] with k hk
  rw [paired,paired,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg k)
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

theorem sharp (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0)
    (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) : Sharp (P.test τ ν) D := by
  refine ⟨P.upper τ hp hz,?_⟩
  intro b hb
  obtain ⟨b',h₁,h₂⟩ := exists_between hb
  exact P.lower τ (hc b' h₁) h₂

end Aperture
end
end SpinGap.Shear
#print axioms SpinGap.Shear.norm_le_energy
#print axioms SpinGap.Shear.kernel_moment
#print axioms SpinGap.Shear.fourth_moment
#print axioms SpinGap.Shear.Aperture.side_int
#print axioms SpinGap.Shear.Aperture.paired_formula
#print axioms SpinGap.Shear.Aperture.upper
#print axioms SpinGap.Shear.Aperture.lower
#print axioms SpinGap.Shear.Aperture.sharp
