import Surface
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compact smooth tests away from the external word supports. -/
open Set Filter Topology Function
namespace SpinGap.Flux
noncomputable section

def coord (i : Ix) : Space4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ![y.1,y.2.1,y.2.2.1,y.2.2.2] i
      map_add' := by intro p q; fin_cases i <;> rfl
      map_smul' := by intro a p; fin_cases i <;> rfl }

def axis (i : Ix) : Space4 :=
  ![(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)] i

lemma axis_coord (i j : Ix) : coord j (axis i) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coord,axis]

def partialD (i : Ix) (f : Space4 → ℝ) (x : Space4) := fderiv ℝ f x (axis i)

variable {f g : Space4 → ℝ} {p : Space4} {i j : Ix} {c : ℝ}

lemma d_smooth (i : Ix) (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (partialD i f) :=
  (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const

lemma d_compact (i : Ix) (hf : HasCompactSupport f) : HasCompactSupport (partialD i f) :=
  hf.fderiv_apply ℝ (axis i)

lemma d_constant (i : Ix) (h : f =ᶠ[𝓝 p] fun _ => c) :
    partialD i f =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  simp [partialD,hx]

lemma d_mul (i : Ix) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (x : Space4) :
    partialD i (fun y => f y * g y) x =
      f x * partialD i g x + g x * partialD i f x := by
  simp [partialD,fderiv_mul (hf.differentiable le_top x) (hg.differentiable le_top x)]

lemma d_comm (i j : Ix) (hf : ContDiff ℝ ⊤ f) :
    partialD i (partialD j f) = partialD j (partialD i f) := by
  funext x
  have h := (hf.fderiv_right (m := ⊤) le_top).differentiable le_top
  have hs := second_derivative_symmetric
    (fun y => (hf.differentiable le_top y).hasFDerivAt) (h x).hasFDerivAt (axis i) (axis j)
  unfold partialD
  rw [fderiv_clm_apply (h x) (differentiableAt_const (axis j)),
    fderiv_clm_apply (h x) (differentiableAt_const (axis i))]
  simp [hs]

/-- Real test functions. The excluded set can be the union of all
external word supports. -/
def testSpace (F : Set Space4) : AddSubgroup (Space4 → ℝ) where
  carrier := {u | ContDiff ℝ ⊤ u ∧ HasCompactSupport u ∧ ∀ x ∈ F, u =ᶠ[𝓝 x] fun _ => 0}
  zero_mem' := by
    refine ⟨contDiff_const,?_,fun _ _ => EventuallyEq.rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact (K := ∅) isCompact_empty
      (fun _ hx => (hx rfl).elim)
  add_mem' := by
    rintro f g ⟨hf,hf',hf₀⟩ ⟨hg,hg',hg₀⟩
    refine ⟨hf.add hg,hf'.add hg',?_⟩
    intro x hx
    filter_upwards [hf₀ x hx,hg₀ x hx] with y hy hz
    simp [hy,hz]
  neg_mem' := by
    rintro f ⟨hf,hf',hf₀⟩
    refine ⟨hf.neg,hf'.comp_left (g := fun t => -t) neg_zero,?_⟩
    intro x hx
    filter_upwards [hf₀ x hx] with y hy
    simp [hy]

abbrev Test (F : Set Space4) := ↥(testSpace F)

def multiply (F : Set Space4) (i : Ix) : Test F →+ Test F where
  toFun := fun u => ⟨(fun y => coord i y * u.val y),
    (coord i).contDiff.mul u.property.1,u.property.2.1.mul_left,by
      intro x hx
      filter_upwards [u.property.2.2 x hx] with y hy
      simp [hy]⟩
  map_zero' := by apply Subtype.ext; funext y; change coord i y * 0 = 0; ring
  map_add' := by
    intro u v
    apply Subtype.ext
    funext y
    exact mul_add _ _ _

def differentiate (F : Set Space4) (i : Ix) : Test F →+ Test F where
  toFun := fun u => ⟨partialD i u.val,d_smooth i u.property.1,d_compact i u.property.2.1,
    fun x hx => d_constant i (u.property.2.2 x hx)⟩
  map_zero' := by
    apply Subtype.ext
    funext y
    exact (d_constant (p := y) (f := fun _ => 0) (c := 0) i EventuallyEq.rfl).eq_of_nhds
  map_add' := by
    intro u v
    apply Subtype.ext
    funext y
    change fderiv ℝ (fun z => u.val z + v.val z) y (axis i) = _
    rw [fderiv_add (u.property.1.differentiable le_top y)
      (v.property.1.differentiable le_top y)]
    rfl

def calculus (F : Set Space4) : Calculus (Test F) where
  X := multiply F
  D := differentiate F
  leibniz := by
    intro i j u
    apply Subtype.ext
    funext x
    change partialD i (fun y => coord j y * u.val y) x = _
    rw [d_mul i (coord j).contDiff u.property.1]
    have he : partialD i (coord j) x = if i = j then 1 else 0 := by
      rw [partialD,ContinuousLinearMap.fderiv,axis_coord]
    rw [he]
    split_ifs
    · rw [mul_one]; rfl
    · rw [mul_zero]; rfl

/-- The cutoff is allowed to meet both supports. Only its derivatives
are required to be local tests. -/
structure WardCut (F : Set Space4) where
  χ : Space4 → ℝ
  smooth : ContDiff ℝ ⊤ χ
  compact : HasCompactSupport χ
  values : ∀ x ∈ F, χ =ᶠ[𝓝 x] fun _ => if 0 < x.1 then 1 else 0

variable {F : Set Space4}

def WardCut.grad (w : WardCut F) (a : Ix) : Test F :=
  ⟨partialD a w.χ,d_smooth _ w.smooth,d_compact _ w.compact,
    fun x hx => d_constant _ (w.values x hx)⟩

theorem WardCut.closed (w : WardCut F) (a c : Ix) :
    (calculus F).D a (w.grad c) = (calculus F).D c (w.grad a) :=
  Subtype.ext (d_comm a c w.smooth)

lemma time_coord (x : Space4) : coord 0 x = x.1 := rfl

lemma space_coord (i : Fin 3) (x : Space4) :
    coord i.succ x = Pairing.vec x.2 i := by fin_cases i <;> rfl

end
end SpinGap.Flux

#print axioms SpinGap.Flux.calculus
#print axioms SpinGap.Flux.WardCut.closed
