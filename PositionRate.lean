import PositionError
import Detector

/-! A compact two-position reading has the same exponential edge as
the curl. A sparse bound detects an open energy cut even without a
separate hypothesis on the boost invariance of the spin support. -/
open Set Filter Topology MeasureTheory
namespace SpinGap.Planar
open Diagonal
noncomputable section
variable {a t c d b e r s C : ℝ} {f j : ℝ → ℝ} {W : Matrix}

/-- A shift within two units and the explicit normalization arising
from the mean value theorem. -/
def Window (j f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∃ u ∈ Ioo t (t+2), j t = (u+c)*f u/(t+c+2)^2

theorem window (L : W.Law) (ha : 0 < a) (hc : a < c)
    (h : ∀ t : ℝ, 0 ≤ t → W.reflected (t+c) = f t) :
    Window ((paths a W.shear).signal a c) f c := by
  intro t ht
  obtain ⟨s,⟨hs,hs'⟩,he⟩ := L.intermediate ha (show a < t+c by linarith)
  refine ⟨s-c,⟨by linarith,by linarith⟩,?_⟩
  rw [Paths.signal,he,← h (s-c) (by linarith),sub_add_cancel]

lemma factor (hc : 0 < c) (ht : 0 ≤ t) (hu : t < s) (he : 0 < e) :
    c/(c+2)/(e⁻¹+c+2) ≤ (s+c)/(t+c+2)^2 * Real.exp (t*e) := by
  have h₁ : c/(c+2) ≤ (s+c)/(t+c+2) := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hu hc]
  have h₂ : 1/(e⁻¹+c+2) ≤ Real.exp (t*e)/(t+c+2) := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    have hx := Real.add_one_le_exp (t*e)
    have hy : 1 ≤ Real.exp (t*e) := Real.one_le_exp (by positivity)
    have hz : t ≤ Real.exp (t*e) * e⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ he]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hy hc.le]
  convert mul_le_mul h₁ h₂ (by positivity) (by have : 0 < s := ht.trans_lt hu; positivity) using 1
  all_goals (simp only [div_eq_mul_inv,← inv_pow]; ring)

namespace Window
variable (w : Window j f c)
include w

lemma upper (hc : 0 < c) (hd : 0 ≤ d) (h : Exponential f d) : Exponential j d := by
  obtain ⟨C,hC,hu⟩ := h
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 hu
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop t₀] with t ht ht'
  obtain ⟨s,⟨hs,hs'⟩,he⟩ := w t ht
  have hx : 0 < s := ht.trans_lt hs
  have h₁ := (h₀ s (ht'.trans hs.le)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hs.le hd))) hC.le)
  rw [he,div_le_iff₀ (by positivity),mul_comm _ ((t+c+2)^2)]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (t+c)]

lemma lower (hc : 0 < c) (hb : 0 ≤ b) (he : b < e) (hC : 0 < C)
    (h : ∀ s : ℝ, 0 ≤ s → C * Real.exp (-(s*b)) ≤ f s) :
    ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, 0 ≤ t → k * Real.exp (-(t*e)) ≤ j t := by
  have hδ := sub_pos.mpr he
  refine ⟨c/(c+2)/((e-b)⁻¹+c+2)*(C*Real.exp (-(2*b))),by positivity,?_⟩
  intro t ht
  obtain ⟨s,⟨hs,hs'⟩,heq⟩ := w t ht
  have hx := ht.trans_lt hs
  have h₁ := factor hc ht hs hδ
  have h₂ : C * Real.exp (-((t+2)*b)) ≤ f s :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hs'.le hb))) hC.le).trans (h s hx.le)
  rw [heq]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ C * Real.exp (-(2*b))))
    (Real.exp_pos (-(t*e))).le)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ s+c)) (sq_nonneg _))
  apply le_of_eq
  rw [show -((t+2)*b) = t*(e-b) + (-(2*b)) + (-(t*e)) by ring,Real.exp_add,Real.exp_add]
  ring

theorem sharp (hc : 0 < c) (hd : 0 ≤ d) (h : Sharp f d) : Sharp j d := by
  refine ⟨w.upper hc hd h.upper,?_⟩
  intro e he
  obtain ⟨b,hb,hb'⟩ := exists_between he
  obtain ⟨C,hC,h⟩ := h.lower b hb
  exact w.lower hc (hd.trans hb.le) hb' hC h

end Window

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {v : E}

def Sparse (j : ℝ → ℝ) (d : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ t in atTop, j t ≤ C * Real.exp (-(t*d))

lemma Sparse.exclude (hd : Sparse j d) (he : e < d) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 ≤ t → C * Real.exp (-(t*e)) ≤ j t) : False := by
  obtain ⟨k,hk,hk'⟩ := hd
  obtain ⟨t,ht,ht',ht''⟩ := (hk'.and_eventually ((eventually_ge_atTop (0:ℝ)).and
    (eventually_gt_atTop ((Real.log k - Real.log C)/(d-e))))).exists
  have hl := Real.log_le_log (mul_pos hC (Real.exp_pos _)) ((h t ht').trans ht)
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hk.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  linarith [(div_lt_iff (sub_pos.mpr he)).mp ht'']

theorem Window.cut (w : Window j (A.correlator v) c) (hc : 0 < c) (hd : Sparse j d) :
    A.High d v := by
  have hm : Measurable A.energy := A.momentum_meas 0
  letI := Resolution.law_finite hm v
  have hcut (b : ℝ) (hb : b < d) : A.High b v := by
    by_cases hb' : 0 ≤ b
    · rw [← Resolution.law_zero hm v]
      by_contra hn
      obtain ⟨e,h₁,h₂⟩ := exists_between hb
      obtain ⟨k,hk,h⟩ := w.lower hc hb' h₁ (ENNReal.toReal_pos hn (measure_ne_top _ _))
        (fun _ => Resolution.corr_lower hm v b)
      exact hd.exclude h₂ hk h
    · filter_upwards [A.physical] with x hx hl
      exact (hb' (hx.future.trans hl.le)).elim
  have hn : ∀ᵐ x ∂A.μ, ∀ n : ℕ, A.p x 0 < d - 1/(n+1:ℝ) → A.ψ v x = 0 :=
    ae_all_iff.mpr fun n => hcut (d - 1/(n+1:ℝ)) (sub_lt_self _ (by positivity))
  filter_upwards [hn] with x hx hl
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hl)
  exact hx n (by linarith)

/-- The approximate functions may be chosen anew on each sampled
window. The error and upper bound must hold at the same arbitrarily
late times. -/
def Observation (a c d : ℝ) (Q : ℝ → Paths) (P : Paths) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ t in atTop, (Q t).Sampleable a (t+c) ∧
    (Q t).reading a (t+c) ≤ C * Real.exp (-(t*d)) ∧
    P.Close (Q t) (t+c) (C * Real.exp (-(t*d)))

theorem Observation.sparse {Q : ℝ → Paths} (L : W.Law) (ha : 0 < a) (hc : a < c)
    (h : Observation a c d Q (paths a W.shear)) :
    Sparse ((paths a W.shear).signal a c) d := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(2+4/a^2)*C,by positivity,?_⟩
  apply (h.and_eventually (eventually_ge_atTop (0:ℝ))).mono
  rintro t ⟨⟨hq,hu,he⟩,ht⟩
  have hr : a < t+c := by linarith
  have hp := Paths.sampleable ((L.trace_cont ha).mono
    (show Icc (t+c) (t+c+2) ⊆ Ioi a from fun _ hx => hr.trans_le hx.1))
  have hb := (abs_le.mp (Paths.stability ha hr.le he hp hq)).2
  unfold Paths.signal
  rw [mul_assoc (2+4/a^2) C,show 2+4/a^2 = (1+4/a^2)+1 by ring,add_mul,one_mul]
  linarith


end
end SpinGap.Planar
#print axioms SpinGap.Planar.window
#print axioms SpinGap.Planar.Window.lower
#print axioms SpinGap.Planar.Window.sharp
#print axioms SpinGap.Planar.Window.cut
#print axioms SpinGap.Planar.Observation.sparse
