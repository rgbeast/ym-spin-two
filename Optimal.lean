import SpinGap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Sharpness at the analytic step. The free-field realization in
the paper is a separate sharpness statement for the physical class. -/
open Set Filter Topology Complex
namespace SpinGap.Optimal
noncomputable section

def rad (D : ℝ) (q : ℂ) := (↑D / 2)^2 + q^2 / 4
def root (z : ℂ) := Complex.exp (Complex.log z / 2)
def family (D t : ℝ) (q : ℂ) := Complex.exp (-(↑t * root (rad D q)))

variable {D : ℝ}

lemma cut (hd : 0 < D) {q : ℂ} (hq : q ∈ slit D) : rad D q ∈ Complex.slitPlane := by
  have h : (rad D q).re = (D^2+q.re^2-q.im^2)/4 ∧
      (rad D q).im = q.re * q.im / 2 := by
    simp [rad,pow_two,mul_re,mul_im,div_ofNat_re,div_ofNat_im]
    constructor <;> ring
  change 0 < (rad D q).re ∨ (rad D q).im ≠ 0
  rw [h.1,h.2]
  rcases hq with hn|hl
  · by_cases hz : q.im = 0
    · left; rw [hz]; nlinarith [sq_nonneg q.re]
    · right; exact div_ne_zero (mul_ne_zero hn hz) two_ne_zero
  · left
    nlinarith [sq_nonneg q.re,abs_lt.mp hl |>.1,abs_lt.mp hl |>.2]

lemma re_nonneg (z : ℂ) : 0 ≤ (root z).re := by
  rw [root,Complex.exp_re,div_ofNat_im,Complex.log_im]
  apply mul_nonneg (Real.exp_pos _).le
  exact Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Complex.neg_pi_lt_arg z],by linarith [Complex.arg_le_pi z]⟩

lemma root_of_pos {x : ℝ} (hx : 0 < x) : root ↑x = ↑(Real.sqrt x) := by
  have he : Real.exp (Real.log x / 2) = Real.sqrt x := by
    conv => rhs; rw [← Real.exp_log hx]
    rw [show Real.log x = Real.log x / 2 + Real.log x / 2 by ring]
    have hg : Real.exp (Real.log x/2 + Real.log x/2) = Real.exp (Real.log x/2)^2 :=
      by rw [Real.exp_add,pow_two]
    rw [hg,Real.sqrt_sq (Real.exp_pos _).le]
    congr 1
    ring
  rw [root,← Complex.ofReal_log hx.le,← he]
  push_cast
  rfl

lemma hol (hd : 0 < D) (t : ℝ) : DifferentiableOn ℂ (family D t) (slit D) := by
  intro q hq
  have hf : DifferentiableAt ℂ (rad D) q :=
    (differentiableAt_const _).add ((differentiableAt_id.pow 2).div_const _)
  have hg : DifferentiableAt ℂ (fun q => root (rad D q)) q :=
    ((hf.clog (cut hd hq)).div_const (2:ℂ)).cexp
  exact ((differentiableAt_const (↑t:ℂ)).mul hg).neg.cexp.differentiableWithinAt

lemma norm (D t : ℝ) (q : ℂ) :
    ‖family D t q‖ = Real.exp (-(t * (root (rad D q)).re)) := by
  simp [family,norm_eq_abs,Complex.abs_exp,mul_re]

lemma real_line (hd : 0 < D) (t : ℝ) {q : ℂ} (hq : q.im = 0) :
    ‖family D t q‖ = Real.exp (-(t * Real.sqrt ((D/2)^2 + q.re^2/4))) := by
  have h : rad D q = ↑(((D/2)^2 + q.re^2/4) : ℝ) := by
    have he : (↑q.re : ℂ) = q := by apply Complex.ext <;> simp [hq]
    unfold rad
    push_cast
    rw [he]
  rw [norm,h,root_of_pos (by positivity),ofReal_re]

lemma origin (hd : 0 < D) (t : ℝ) :
    ‖family D t 0‖ = Real.exp (-(t * (D/2))) := by
  simpa [Real.sqrt_sq (half_pos hd).le] using real_line hd t (q := 0) rfl

theorem extremal (hd : 0 < D) : SlitFamily (D/2) D (D/2) (family D) where
  hol := Eventually.of_forall (hol hd)
  growth := by
    intro K _ _ ε he
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht q _
    rw [norm]
    exact Real.exp_le_exp.mpr ((neg_nonpos.mpr (mul_nonneg ht (re_nonneg _))).trans
      (mul_nonneg ht he.le))
  decay := by
    intro K _ _ ε he
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht q _ hq
    rw [real_line hd t hq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  origin := by
    intro ε he
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [origin hd t]
    exact Real.exp_le_exp.mpr (by nlinarith)

theorem best {c : ℝ}
    (h : ∀ m D : ℝ, 0 ≤ m → 0 < D →
      (∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (J : ℝ → ℂ → ℂ), b < m + δ ∧ SlitFamily m D b J) →
      c * D ≤ m) : c ≤ 1/2 := by
  have he := h (1/2) 1 (by norm_num) zero_lt_one (fun _ hδ =>
    ⟨1/2,family 1,by linarith,extremal zero_lt_one⟩)
  simpa using he

end
end SpinGap.Optimal

#print axioms SpinGap.Optimal.real_line
#print axioms SpinGap.Optimal.extremal
#print axioms SpinGap.Optimal.best
