import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-! Two positions of a single undifferentiated component suffice to
measure the whole timelike spin-two threshold. In the 01-plane,
T₀₂ and T₁₂ transform as a vector. The mixed reading is symmetrized.
All formulas concern separated points. -/
open Set Filter Topology
namespace SpinGap.Planar
noncomputable section

/-- The real symmetric part of the Euclidean two-point matrix in
the index pair (02,12), at displacement (s,x,0,0). -/
structure Matrix where
  normal : ℝ → ℝ → ℝ
  shear : ℝ → ℝ → ℝ
  mixed : ℝ → ℝ → ℝ

namespace Matrix

/-- Curl the first slot, then the second. Translation invariance
gives a minus sign which is canceled by the reflected time index. -/
def first (W : Matrix) (s x : ℝ) :=
  deriv (fun r => W.shear r x) s - deriv (W.mixed s) x

def second (W : Matrix) (s x : ℝ) :=
  deriv (W.normal s) x - deriv (fun r => W.mixed r x) s

def reflected (W : Matrix) (s : ℝ) :=
  deriv (fun r => W.first r 0) s + deriv (W.second s) 0

/-- Only axial values, their smoothness and rotations in a single
plane are needed. The radial parameter for f and g is squared length. -/
structure Law (W : Matrix) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  df : ℝ → ℝ
  ddf : ℝ → ℝ
  dg : ℝ → ℝ
  der : ∀ q, 0 < q → HasDerivAt f (df q) q
  der₂ : ∀ q, 0 < q → HasDerivAt df (ddf q) q
  derG : ∀ q, 0 < q → HasDerivAt g (dg q) q
  transverse : ∀ r, 0 < r → W.shear r 0 = f (r^2)
  axial : ∀ r, 0 < r → W.normal r 0 = f (r^2) + r^2 * g (r^2)
  rotate : ∀ r, 0 < r → ∀ c d : ℝ, c^2 + d^2 = 1 →
    W.normal (r*c) (r*d) = c^2 * W.normal r 0 + d^2 * W.shear r 0 ∧
    W.shear (r*c) (r*d) = d^2 * W.normal r 0 + c^2 * W.shear r 0 ∧
    W.mixed (r*c) (r*d) = c*d * (W.normal r 0 - W.shear r 0)

namespace Law
variable {W : Matrix} (L : Law W) {s x r : ℝ}

theorem radial (hs : 0 < s) (x : ℝ) :
    W.normal s x = L.f (s^2+x^2) + s^2 * L.g (s^2+x^2) ∧
    W.shear s x = L.f (s^2+x^2) + x^2 * L.g (s^2+x^2) ∧
    W.mixed s x = s*x * L.g (s^2+x^2) := by
  let R := Real.sqrt (s^2+x^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr : R^2 = s^2+x^2 := Real.sq_sqrt (by positivity)
  have hc : (s/R)^2 + (x/R)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,hr,div_self (by positivity)]
  have h := L.rotate R hR (s/R) (x/R) hc
  rw [mul_div_cancel₀ _ hR.ne',mul_div_cancel₀ _ hR.ne',L.axial _ hR,
    L.transverse _ hR] at h
  rw [← hr,h.1,h.2.1,h.2.2]
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := (field_simp; ring)) L.f (R^2) * hc
  · linear_combination (norm := (field_simp; ring)) L.f (R^2) * hc
  · field_simp
    ring

def b (q : ℝ) := 2*L.df q - L.g q
def db (q : ℝ) := 2*L.ddf q - L.dg q
def primitive (s : ℝ) := s^2 * L.b (s^2)

lemma b_deriv {q : ℝ} (hq : 0 < q) : HasDerivAt L.b (L.db q) q :=
  ((L.der₂ q hq).const_mul 2).sub (L.derG q hq)

theorem first_radial (hs : 0 < s) (x : ℝ) : W.first s x = s * L.b (s^2+x^2) := by
  have hq : 0 < s^2 + x^2 := by positivity
  have h := ((hasDerivAt_id' s).pow 2).add_const (x^2)
  have h' := ((hasDerivAt_id' x).pow 2).const_add (s^2)
  have h₁ := ((L.der _ hq).comp s h).add (((L.derG _ hq).comp s h).const_mul (x^2))
  have h₂ := ((hasDerivAt_id' x).const_mul s).mul ((L.derG _ hq).comp x h')
  have ht := h₁.congr_of_eventuallyEq (f₁ := fun r => W.shear r x) (by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact (L.radial hr x).2.1)
  have hx := h₂.congr_of_eventuallyEq (f₁ := W.mixed s)
    (Eventually.of_forall fun y => (L.radial hs y).2.2)
  rw [first,ht.deriv,hx.deriv,b]
  simp only [Function.comp_apply]
  ring

theorem second_radial (hs : 0 < s) (x : ℝ) : W.second s x = x * L.b (s^2+x^2) := by
  have hq : 0 < s^2 + x^2 := by positivity
  have h := ((hasDerivAt_id' s).pow 2).add_const (x^2)
  have h' := ((hasDerivAt_id' x).pow 2).const_add (s^2)
  have h₁ := ((L.der _ hq).comp x h').add (((L.derG _ hq).comp x h').const_mul (s^2))
  have h₂ := ((hasDerivAt_id' s).mul_const x).mul ((L.derG _ hq).comp s h)
  have hx := h₁.congr_of_eventuallyEq (f₁ := W.normal s)
    (Eventually.of_forall fun y => (L.radial hs y).1)
  have ht := h₂.congr_of_eventuallyEq (f₁ := fun r => W.mixed r x) (by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact (L.radial hr x).2.2)
  rw [second,hx.deriv,ht.deriv,b]
  simp only [Function.comp_apply]
  ring

theorem reflected_radial (hs : 0 < s) :
    W.reflected s = 2 * (L.b (s^2) + s^2 * L.db (s^2)) := by
  have h := (hasDerivAt_id' s).pow 2
  have h' := ((hasDerivAt_id' (0:ℝ)).pow 2).const_add (s^2)
  have h₁ := (hasDerivAt_id' s).mul ((L.b_deriv (by positivity : 0 < s^2)).comp (h := fun u : ℝ => u^2) s h)
  have h₂ := (hasDerivAt_id' (0:ℝ)).mul ((L.b_deriv (by positivity : 0 < s^2+0^2)).comp 0 h')
  have ht := h₁.congr_of_eventuallyEq (f₁ := fun r => W.first r 0) (by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    simpa using L.first_radial hr 0)
  have hx := h₂.congr_of_eventuallyEq (f₁ := W.second s)
    (Eventually.of_forall fun y => L.second_radial hs y)
  rw [reflected,ht.deriv,hx.deriv]
  simp only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),add_zero]
  ring

theorem primitive_deriv (hs : 0 < s) :
    HasDerivAt L.primitive (s * W.reflected s) s := by
  have h := (hasDerivAt_id' s).pow 2
  rw [L.reflected_radial hs]
  convert h.mul ((L.b_deriv (by positivity : 0 < s^2)).comp (h := fun u : ℝ => u^2) s h) using 1
  simp only [Function.comp_apply]
  ring

end Law
end Matrix
end
end SpinGap.Planar

#print axioms SpinGap.Planar.Matrix.Law.radial
#print axioms SpinGap.Planar.Matrix.Law.first_radial
#print axioms SpinGap.Planar.Matrix.Law.second_radial
#print axioms SpinGap.Planar.Matrix.Law.reflected_radial
#print axioms SpinGap.Planar.Matrix.Law.primitive_deriv
