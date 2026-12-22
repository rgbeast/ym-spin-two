import Exchange

open Filter Topology
namespace SpinGap.Components
noncomputable section
open Pairing Exchange

/-- Shift the first spatial momentum, keeping both energies fixed. -/
def leg (e : Space3) : Momenta := ((0,e),0)

def plane (s : ℝ) (x : Space3) (z : Momenta) : ℂ :=
  Real.exp (-(s-4)*meanE z) • Complex.exp (Complex.I * ↑(dot (Profile.momentum z) x))

lemma translate (s : ℝ) (x e : Space3) (z : Momenta) (t : ℝ) :
    plane s x (z + t • leg e) =
      plane s x z * Complex.exp ((t : ℂ) * (Complex.I * ↑(dot e x))) := by
  have hE : meanE (z + t • leg e) = meanE z := by simp [meanE,leg]
  have hk : Profile.momentum (leg e) = e := by
    change e - (0 : Space3) = e
    exact sub_zero _
  have hd : dot (Profile.momentum (z + t • leg e)) x =
      dot (Profile.momentum z) x + t * dot e x := by
    rw [map_add, map_smul, hk]
    simp [dot]
    ring
  unfold plane
  rw [hE,hd,smul_mul_assoc,← Complex.exp_add,Complex.ofReal_add,Complex.ofReal_mul]
  congr 2
  ring

lemma plane_deriv (s : ℝ) (x e : Space3) (z : Momenta) :
    lineDeriv ℝ (plane s x) z (leg e) = Complex.I * ↑(dot e x) * plane s x z := by
  unfold lineDeriv
  simp_rw [translate]
  have h := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const
    (Complex.I * ↑(dot e x))).cexp.const_mul (plane s x z)).deriv
  simpa [mul_comm] using h

def partialW (e : Space3) (W : Tempered) : Tempered :=
  -(W.comp (SchwartzMap.pderivCLM ℂ (leg e)))

variable {m s : ℝ} {W : Tempered}

lemma support_partial (h : SupportedOn m W) (e : Space3) :
    SupportedOn m (partialW e W) := by
  intro f hf
  change -W (SchwartzMap.pderivCLM ℂ (leg e) f) = 0
  apply neg_eq_zero.mpr
  apply h
  intro p hp
  filter_upwards [(hf p hp).eventuallyEq_nhds] with z hz
  rw [SchwartzMap.pderivCLM_apply,hz.fderiv_eq,fderiv_const]
  rfl

lemma action (h : SupportedOn m W) (e x : Space3) (f : Tests)
    (hf : ∀ p ∈ shell m, ⇑f =ᶠ[𝓝 p] plane s x) :
    partialW e W f = -Complex.I * ↑(dot e x) * W f := by
  have he : W (SchwartzMap.pderivCLM ℂ (leg e) f) =
      W ((Complex.I * ↑(dot e x)) • f) := by
    apply h.congr
    intro p hp
    filter_upwards [(hf p hp).eventuallyEq_nhds] with z hz
    change SchwartzMap.pderivCLM ℂ (leg e) f z = Complex.I * ↑(dot e x) * f z
    rw [SchwartzMap.pderivCLM_eq_lineDeriv,hz.eq_of_nhds,← plane_deriv]
    unfold lineDeriv
    apply Filter.EventuallyEq.deriv_eq
    have ht : Tendsto (fun t : ℝ => z + t • leg e) (𝓝 0) (𝓝 z) := by
      simpa using (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => z + t • leg e)).tendsto 0
    exact hz.comp_tendsto ht
  change -W (SchwartzMap.pderivCLM ℂ (leg e) f) = _
  rw [he,map_smul,smul_eq_mul,neg_mul,neg_mul]

def axis (j : Fin 3) : Space3 := ![(1,0,0),(0,1,0),(0,0,1)] j

lemma coord (j : Fin 3) (x : Space3) : dot (axis j) x = vec x j := by
  fin_cases j <;> simp [axis,dot,vec]

def combined (U : Fin 3 → Tempered) : Tempered := ∑ j, partialW (axis j) (U j)

lemma support_combined {U : Fin 3 → Tempered} (hu : ∀ j, SupportedOn m (U j)) :
    SupportedOn m (combined U) := by
  intro f hf
  rw [combined, ContinuousLinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j _ => support_partial (hu j) (axis j) f hf

/-- Only the local values of the individual tests matter. -/
def Represents (m s : ℝ) (x : Space3) (W : Tempered) (v : ℂ) :=
  ∃ g : Tests, W g = v ∧ ∀ p ∈ shell m, ⇑g =ᶠ[𝓝 p] plane s x

lemma combine_action {U : Fin 3 → Tempered} {v : Fin 3 → ℂ}
    (hu : ∀ j, SupportedOn m (U j)) (x : Space3)
    (hv : ∀ j, Represents m s x (U j) (v j)) (f : Tests)
    (hf : ∀ p ∈ shell m, ⇑f =ᶠ[𝓝 p] plane s x) :
    combined U f = -Complex.I * ∑ j, ↑(vec x j) * v j := by
  rw [combined,ContinuousLinearMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨g,hg,hp⟩ := hv j
  have he := (hu j).congr (f := f) (g := g)
    (fun p h => (hf p h).trans (hp p h).symm)
  rw [action (hu j) (axis j) x f hf,coord,he,hg,mul_assoc]

/-- A single family of extensions for the phase, independent of the fields. -/
def Extensions (m : ℝ) :=
  ∀ᶠ s in atTop, ∃ A : Family,
    ∀ p ∈ shell m, ∀ᶠ z in 𝓝 p, ∀ x, A.F x z = plane s x z

structure Data (m : ℝ) (a : ℝ → C(Space3,ℂ)) extends Kernel where
  U : Fin 3 → Tempered
  supported : ∀ j, SupportedOn m (U j)
  components : ∀ᶠ s in atTop, ∀ x, ∃ v : Fin 3 → ℂ,
    (∀ j, Represents m s x (U j) (v j)) ∧
    a s x = -Complex.I * ∑ j, ↑(vec x j) * v j

def Data.toPoint {a : ℝ → C(Space3,ℂ)} (T : Data m a)
    (exts : Extensions m) : PointSpectrum m a where
  toKernel := T.toKernel
  W := combined T.U
  supported := support_combined T.supported
  plane := by
    filter_upwards [exts,T.components] with s hs hc
    obtain ⟨A,hA⟩ := hs
    refine ⟨A,?_,hA⟩
    intro x
    obtain ⟨v,hv,ha⟩ := hc x
    rw [ha]
    apply combine_action T.supported x hv
    intro p hp
    filter_upwards [hA p hp] with z hz
    exact hz x

end
end SpinGap.Components

namespace SpinGap.Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem component_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (exts : Components.Extensions m)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Components.Data m a)) :
    D/2 ≤ m := by
  apply exchange_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toPoint exts⟩⟩
end SpinGap.Operator

#print axioms SpinGap.Components.translate
#print axioms SpinGap.Components.plane_deriv
#print axioms SpinGap.Components.support_partial
#print axioms SpinGap.Components.action
#print axioms SpinGap.Components.coord
#print axioms SpinGap.Components.support_combined
#print axioms SpinGap.Components.combine_action
#print axioms SpinGap.Components.Data.toPoint
#print axioms SpinGap.Operator.component_gap
