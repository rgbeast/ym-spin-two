import LocalWard
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Ordinary, once continuously differentiable stress readings on the
complement of the word. This module derives all local distributional
identities from pointwise symmetry and conservation. -/
open Set Filter Topology MeasureTheory
namespace SpinGap.Flux
noncomputable section

local instance haar_dy : dy.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume dx
variable {F : Set Space4} {g k : Space4 → ℂ}

def Off (F : Set Space4) (g : Space4 → ℂ) : Prop :=
  ∀ y ∉ F, ContinuousAt g y

def COne (F : Set Space4) (g : Space4 → ℂ) : Prop :=
  ∀ y ∉ F, ContDiffAt ℝ 1 g y

def dg (i : Ix) (g : Space4 → ℂ) (y : Space4) := fderiv ℝ g y (axis i)

def eval (f : Test F) (g : Space4 → ℂ) : ℂ :=
  ∫ y, ↑(f.val y) * g y ∂dy

lemma COne.cont (h : COne F g) : Off F g := fun y hy => (h y hy).continuousAt

lemma Off.int (h : Off F g) (f : Test F) :
    Integrable (fun y => (↑(f.val y) : ℂ) * g y) dy := by
  have hc : HasCompactSupport (fun y => (↑(f.val y) : ℂ)) :=
    f.property.2.1.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ F
  · have hz : (fun z => (↑(f.val z) : ℂ) * g z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [f.property.2.2 y hy] with z he
      simp [he]
    exact (continuousAt_congr hz).mpr continuousAt_const
  exact (Complex.ofRealCLM.continuous.comp f.property.1.continuous).continuousAt.mul (h y hy)

lemma COne.partial (h : COne F g) (i : Ix) : Off F (dg i g) :=
  fun y hy => ((ContinuousLinearMap.apply ℝ ℂ (axis i)).continuous.continuousAt).comp
    ((h y hy).fderiv_right (m := 0) (by simp)).continuousAt

lemma Off.hom (h : Off F g) : ∃ H : Test F →+ ℂ, ∀ f, H f = eval f g := by
  refine ⟨⟨⟨fun f => eval f g,?_⟩,?_⟩,fun _ => rfl⟩
  · change (∫ y, (↑((0 : Space4 → ℝ) y) : ℂ) * g y ∂dy) = 0
    simp
  · intro f k
    change eval (f + k) g = eval f g + eval k g
    unfold eval
    rw [← integral_add (h.int f) (h.int k)]
    congr 1
    funext y
    change (↑(f.val y + k.val y) : ℂ) * g y = _
    rw [Complex.ofReal_add,add_mul]

lemma derivative_integral {u : Space4 → ℂ} (hu : Differentiable ℝ u)
    (hi : Integrable u dy) (i : Ix) (hD : Integrable (dg i u) dy) :
    ∫ y, dg i u y ∂dy = 0 := by
  have ht := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := dy) (f := fun _ => (1:ℝ)) (v := axis i) (g := u)
    (by simp) (by simpa [dg] using hD) (by simpa using hi) (differentiable_const _) hu
  simpa [dg] using ht

lemma by_parts (h : COne F g) (i : Ix) (f : Test F) :
    eval ((calculus F).D i f) g = -eval f (dg i g) := by
  let u : Space4 → ℂ := fun y => f.val y • g y
  have hz (y) (hy : y ∈ F) : u =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [f.property.2.2 y hy] with z he
    simp [u,he]
  have hd : Differentiable ℝ u := by
    intro y
    by_cases hy : y ∈ F
    · exact (differentiableAt_const 0).congr_of_eventuallyEq (hz _ hy)
    exact (f.property.1.differentiable le_top y).smul ((h y hy).differentiableAt le_rfl)
  have hi : Integrable u dy := by simpa only [u,Complex.real_smul] using h.cont.int f
  have he : dg i u = fun y => (↑(((calculus F).D i f).val y) : ℂ) * g y +
      (↑(f.val y) : ℂ) * dg i g y := by
    funext y
    change fderiv ℝ u y (axis i) = ↑(fderiv ℝ f.val y (axis i)) * g y +
      ↑(f.val y) * fderiv ℝ g y (axis i)
    by_cases hy : y ∈ F
    · rw [(hz y hy).fderiv_eq,(f.property.2.2 y hy).fderiv_eq,(f.property.2.2 y hy).eq_of_nhds]
      simp
    dsimp only [u]
    rw [fderiv_smul (f.property.1.differentiable le_top y) ((h y hy).differentiableAt le_rfl)]
    simp [Complex.real_smul,add_comm]
  have h₁ := h.cont.int ((calculus F).D i f)
  have h₂ := (h.partial i).int f
  have ht := derivative_integral hd hi i (he.symm ▸ h₁.add h₂)
  rw [he,integral_add h₁ h₂] at ht
  exact eq_neg_of_add_eq_zero_left ht

lemma Off.sub (h : Off F g) (h' : Off F k) : Off F (fun y => g y - k y) :=
  fun y hy => (h y hy).sub (h' y hy)

lemma Off.div3 (h : Off F g) : Off F (fun y => g y / 3) :=
  fun y hy => (h y hy).div_const _

lemma off_sum {u : Ix → Space4 → ℂ} (h : ∀ i, Off F (u i)) :
    Off F (fun y => ∑ i, u i y) :=
  fun y hy => by
    simp only [Fin.sum_univ_four]
    exact (((h 0 y hy).add (h 1 y hy)).add (h 2 y hy)).add (h 3 y hy)

lemma eval_sub (f : Test F) (h : Off F g) (h' : Off F k) :
    eval f (fun y => g y - k y) = eval f g - eval f k := by
  unfold eval
  simp only [mul_sub]
  exact integral_sub (h.int f) (h'.int f)

lemma eval_div (f : Test F) (g : Space4 → ℂ) :
    eval f (fun y => g y / 3) = eval f g / 3 := by
  simp only [eval,← mul_div_assoc]
  exact integral_div _ _

lemma eval_sum (f : Test F) {u : Ix → Space4 → ℂ} (h : ∀ i, Off F (u i)) :
    eval f (fun y => ∑ i, u i y) = ∑ i, eval f (u i) := by
  simp only [eval,Finset.mul_sum]
  exact integral_finset_sum _ (fun i _ => (h i).int f)

lemma eval_zero (f : Test F) (h : ∀ x ∉ F, g x = 0) : eval f g = 0 := by
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro y
  by_cases hy : y ∈ F
  · simp [(f.property.2.2 y hy).eq_of_nhds]
  simp [h y hy]

structure ClassicalStress (F : Set Space4) where
  T : Ix → Ix → Space4 → ℂ
  smooth : ∀ a b, COne F (T a b)
  symm : ∀ a b y, y ∉ F → T a b y = T b a y
  conservation : ∀ b y, y ∉ F → ∑ a, dg a (T b a) y = 0

namespace ClassicalStress
variable (S : ClassicalStress F)

def weak : Stress (calculus F) where
  T a b := ((S.smooth a b).cont.hom).choose
  symm := by
    intro a b f
    rw [((S.smooth a b).cont.hom).choose_spec,((S.smooth b a).cont.hom).choose_spec]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ F
    · simp [(f.property.2.2 y hy).eq_of_nhds]
    rw [S.symm a b y hy]
  conserved := by
    intro b f
    have hb (a : Ix) : ((S.smooth b a).cont.hom).choose ((calculus F).D a f) =
        -eval f (dg a (S.T b a)) :=
      (((S.smooth b a).cont.hom).choose_spec _).trans (by_parts (S.smooth b a) a f)
    simp_rw [hb]
    rw [Finset.sum_neg_distrib,← eval_sum f (fun i => (S.smooth b i).partial i),
      eval_zero f (S.conservation b),neg_zero]

lemma apply (a b) (f : Test F) : S.weak.T a b f = eval f (S.T a b) :=
  ((S.smooth a b).cont.hom).choose_spec f

def traceTerm (a b c : Ix) (y : Space4) : ℂ :=
  if b = c then ∑ j, dg a (S.T j j) y else 0

lemma traceOff (a b c : Ix) : Off F (S.traceTerm a b c) := by
  unfold traceTerm
  by_cases e : b = c
  · simp only [e,if_true]
    exact off_sum fun j => (S.smooth j j).partial a
  · intro y _
    simp only [e,if_false]
    exact continuousAt_const

lemma traceEval (a b c : Ix) (f : Test F) :
    eval f (S.traceTerm a b c) =
      -(if b = c then S.weak.tr ((calculus F).D a f) else 0) := by
  unfold traceTerm
  by_cases e : b = c
  · simp only [e,if_true,Stress.tr,S.apply,
      eval_sum f (fun j => (S.smooth j j).partial a)]
    simp_rw [fun j => by_parts (S.smooth j j) a f]
    rw [Finset.sum_neg_distrib,neg_neg]
  · simp only [e,if_false,neg_zero]
    exact eval_zero f (fun _ _ => rfl)

/-- The pointwise Euclidean trace-adjusted curl. -/
def curl (a b c : Ix) (y : Space4) :=
  dg a (S.T b c) y - dg b (S.T a c) y -
    (S.traceTerm a b c y - S.traceTerm b a c y) / 3

lemma regular (a b c) : Off F (S.curl a b c) :=
  (((S.smooth b c).partial a).sub ((S.smooth a c).partial b)).sub
    (((S.traceOff a b c).sub (S.traceOff b a c)).div3)

theorem distribution (a b c) (f : Test F) :
    S.weak.K a b c f = eval f (S.curl a b c) := by
  have h₁ := (S.smooth b c).partial a
  have h₂ := (S.smooth a c).partial b
  have h₃ := S.traceOff a b c
  have h₄ := S.traceOff b a c
  unfold curl
  rw [eval_sub f (h₁.sub h₂) (h₃.sub h₄).div3,eval_sub f h₁ h₂,
    eval_div,eval_sub f h₃ h₄,S.traceEval,S.traceEval,Stress.K,S.apply,S.apply,
    by_parts (S.smooth b c),by_parts (S.smooth a c)]
  ring

end ClassicalStress

open Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Classical data only at a fixed separation. Neither a boundary at
infinity nor any equality of distributional derivatives is assumed. -/
structure ClassicalWard (A : Resolution E) (v : Fin 3 → Space3 → ℂ) (κ Q : ℂ) where
  S : Region
  stress : ClassicalStress S.F
  one : ∃ w : WardCut S.F, Q = κ * ∑ c, eval (w.grad c) (stress.T 0 c)
  read : ∀ j x, v j x = ∫ t, ↑(Window.η t) * stress.curl j.succ 0 0 (t,x)
  exterior : ∀ a c, Exterior A S.L (stress.curl a 0 c)

variable {A : Resolution E} {v : Fin 3 → Space3 → ℂ} {κ Q : ℂ}

def ClassicalWard.localWard (W : ClassicalWard A v κ Q) : LocalWard A v κ Q where
  S := W.S
  stress := W.stress.weak
  one := by
    obtain ⟨w,h⟩ := W.one
    refine ⟨w,?_⟩
    simpa only [Stress.flux,ClassicalStress.apply] using h
  k a c := W.stress.curl a 0 c
  regular a c := W.stress.regular a 0 c
  pair a c f := W.stress.distribution a 0 c f
  read := W.read
  exterior := W.exterior

end
end SpinGap.Flux

#print axioms SpinGap.Flux.by_parts
#print axioms SpinGap.Flux.ClassicalStress.weak
#print axioms SpinGap.Flux.ClassicalStress.distribution
#print axioms SpinGap.Flux.ClassicalWard.localWard
