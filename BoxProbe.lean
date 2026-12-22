import Aperture
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-! The Fourier multipliers of compact averages and endpoint differences.
Replacing one uniform interval by a signed endpoint pair multiplies
the transform by i times the corresponding momentum. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Shear.Box
noncomputable section
variable {a t D : ℝ} {τ ν : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ν]

def wave (x y : ℝ) : ℂ := Complex.exp (↑(x*y) * Complex.I)
def mean (a x : ℝ) := (∫ y in (-a)..a, wave x y) / (2*(a:ℂ))
def diff (a x : ℝ) := (wave x a - wave x (-a)) / (2*(a:ℂ))

lemma wave_norm (x y : ℝ) : ‖wave x y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma mean_zero (ha : 0 < a) : mean a 0 = 1 := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [mean,wave,intervalIntegral.integral_const,← Complex.coe_smul]
  field_simp
  ring

lemma mean_cont (a : ℝ) : Continuous (mean a) := by
  have h : Continuous (fun x => ∫ y in (-a)..a, wave x y) := by
    apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 1)
    · intro x
      exact (show Continuous (wave x) by unfold wave; fun_prop).aestronglyMeasurable
    · exact fun x => ae_of_all _ (fun y _ => (wave_norm x y).le)
    · exact intervalIntegrable_const
    · filter_upwards with y _
      unfold wave
      fun_prop
  exact h.div_const _

lemma mean_norm (ha : 0 < a) (x : ℝ) : ‖mean a x‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a)
    (f := wave x) (fun y _ => (wave_norm x y).le)
  rw [one_mul,sub_neg_eq_add,abs_of_pos (add_pos ha ha),← two_mul] at h
  rw [mean,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    Complex.norm_ofNat,div_le_iff₀ (by positivity),one_mul]
  exact h

lemma diff_mean (a x : ℝ) :
    diff a x = ↑x * Complex.I * mean a x := by
  have h : (∫ y in (-a)..a, ↑x * Complex.I * wave x y) = wave x a - wave x (-a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      have h := (((hasDerivAt_id' y).const_mul x).ofReal_comp.mul_const Complex.I).cexp
      unfold wave
      simpa [wave,Function.comp_def,mul_comm] using h
    · apply Continuous.intervalIntegrable
      unfold wave
      fun_prop
  rw [diff,← h,intervalIntegral.integral_const_mul,mean,mul_div_assoc]

/-- Squared transform of the common double average in all three directions. -/
def product (a : ℝ) (k : Space3) := mean a k.1 * mean a k.2.1 * mean a k.2.2

def window (a : ℝ) (ha : 0 < a) : Aperture where
  w k := ‖product a k‖^4
  continuous := by
    have hc := mean_cont a
    unfold product
    fun_prop
  nonneg _ := by positivity
  bound k := by
    have h : ‖product a k‖ ≤ 1 := by
      rw [product,norm_mul,norm_mul]
      exact mul_le_one (mul_le_one (mean_norm ha _) (norm_nonneg _) (mean_norm ha _))
        (norm_nonneg _) (mean_norm ha _)
    exact pow_le_one 4 (norm_nonneg _) h
  unit := by simp [product,mean_zero ha]
  symmetric := by
    intro k
    simp only [product,swap13,norm_mul]
    ring

/-- The positive readings correspond to two finite signed spatial
measures built by convolution in each coordinate. -/
def probe (a : ℝ) (parallel : Bool) (k : Space3) :=
  if parallel then
    (mean a k.1)^2 * (mean a k.2.1)^2 * (diff a k.2.2)^2
  else
    (mean a k.1 * diff a k.1) * (mean a k.2.1)^2 * (mean a k.2.2 * diff a k.2.2)

lemma probe_eq (a : ℝ) (i : Bool) (k : Space3) :
    probe a i k = -((↑k.2.2 : ℂ) * ↑(if i then k.2.2 else k.1) * (product a k)^2) := by
  cases i
  · simp only [probe,diff_mean,product,Bool.false_eq_true,if_false]
    linear_combination (norm := ring) ((↑k.2.2 : ℂ) * ↑k.1 *
      (mean a k.1 * mean a k.2.1 * mean a k.2.2)^2) * Complex.I_sq
  · simp only [probe,diff_mean,product,if_true]
    rw [mul_pow,mul_pow,Complex.I_sq]
    ring

theorem probe_power (ha : 0 < a) (i : Bool) (k : Space3) :
    ‖probe a i k‖ ^ 2 = (window a ha).side i k := by
  rw [probe_eq,norm_neg,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  simp only [Aperture.side,window]
  ring

def reading (τ ν : Measure ℝ) (a t : ℝ) :=
  2 * ((∫ k, ‖probe a true k‖^2 * density τ ν t k ∂dx) -
    ∫ k, ‖probe a false k‖^2 * density τ ν t k ∂dx)

theorem sharp (τ : Measure ℝ) [IsFiniteMeasure τ] (ha : 0 < a)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0)
    (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) : Sharp (reading τ ν a) D := by
  have he : reading τ ν a = (window a ha).test τ ν := by
    funext t
    simp only [reading,Aperture.test,probe_power ha]
  rw [he]
  exact (window a ha).sharp τ hp hz hc

end
end SpinGap.Shear.Box
#print axioms SpinGap.Shear.Box.mean_zero
#print axioms SpinGap.Shear.Box.mean_cont
#print axioms SpinGap.Shear.Box.mean_norm
#print axioms SpinGap.Shear.Box.diff_mean
#print axioms SpinGap.Shear.Box.probe_eq
#print axioms SpinGap.Shear.Box.probe_power
#print axioms SpinGap.Shear.Box.sharp
