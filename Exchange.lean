import Pairing
import SchwartzIntegral

open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace SpinGap.Exchange
noncomputable section

abbrev sn (k j : ℕ) : Seminorm ℂ Tests := SchwartzMap.seminorm ℂ k j

lemma sn_cont (k j : ℕ) : Continuous (sn k j) :=
  (schwartz_withSeminorms ℂ Momenta ℂ).continuous_seminorm (k,j)

/-- The general integration theorem specialized to the two adjacent momenta. -/
abbrev SummableTests (G : Space3 → Tests) := SchwartzIntegral.SummableTests dx G

theorem interchange {G : Space3 → Tests} (H : SummableTests G) (W : Tempered) :
    W H.test = ∫ x, W (G x) ∂dx :=
  SchwartzIntegral.interchange H W

open Pairing

def toPosition : Space3 ≃L[ℝ] Pairing.V :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (2*Real.pi)⁻¹ • basisChange.symm x
      invFun := fun v => basisChange ((2*Real.pi) • v)
      left_inv := fun x => by dsimp only; rw [smul_inv_smul₀ (by positivity),ContinuousLinearEquiv.apply_symm_apply]
      right_inv := fun v => by dsimp only; rw [ContinuousLinearEquiv.symm_apply_apply,inv_smul_smul₀ (by positivity)]
      map_add' := by intro x y; dsimp only; rw [map_add,smul_add]
      map_smul' := by intro r x; dsimp only; rw [_root_.map_smul,smul_comm]; rfl }

def physical (h : SchwartzMap Pairing.V ℂ) : SchwartzMap Space3 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toPosition h

/-- A polynomial bound in the spatial argument for each Schwartz seminorm. -/
structure Family where
  F : Space3 → Tests
  cont : Continuous F
  growth : ∀ k j, ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
    ∀ x, sn k j (F x) ≤ C * (1 + ‖x‖^n)

def Family.weighted (A : Family) (h : SchwartzMap Pairing.V ℂ) (x : Space3) :=
  physical h x • A.F x

theorem Family.summable (A : Family) (h : SchwartzMap Pairing.V ℂ) :
    SummableTests (A.weighted h) where
  cont := (physical h).continuous.smul A.cont
  finite := by
    intro k j
    obtain ⟨C,n,_,hb⟩ := A.growth k j
    letI : dx.IsAddHaarMeasure := inferInstance
    have hi := ((physical h).integrable (μ := dx)).norm
    have hp := SchwartzMap.integrable_pow_mul dx (physical h) n
    have hc : Continuous (A.weighted h) := (physical h).continuous.smul A.cont
    apply ((hi.add hp).const_mul C).mono' ((sn_cont k j).comp hc).aestronglyMeasurable
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_of_nonneg (apply_nonneg _ _),weighted,map_smul_eq_mul]
    apply (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans
    simp only [Pi.add_apply]
    exact le_of_eq (by ring)

structure PointSpectrum (m : ℝ) (a : ℝ → C(Space3,ℂ)) extends Kernel where
  W : Tempered
  supported : SupportedOn m W
  plane : ∀ᶠ s in atTop, ∃ A : Family,
    (∀ x, W (A.F x) = a s x) ∧
    ∀ p ∈ shell m, ∀ᶠ z in 𝓝 p, ∀ x, A.F x z =
      Real.exp (-(s-4)*meanE z) • Complex.exp (Complex.I * ↑(dot (Profile.momentum z) x))

variable {m : ℝ} {a : ℝ → C(Space3,ℂ)}

def PointSpectrum.toWeak (T : PointSpectrum m a) : WeakSpectrum m a where
  toKernel := T.toKernel
  W := T.W
  supported := T.supported
  weak := by
    filter_upwards [T.plane] with s hs h
    obtain ⟨A,hA,hp⟩ := hs
    refine ⟨(A.summable h).test,?_,?_⟩
    · intro p hmem
      filter_upwards [hp p hmem] with z hz
      change (∫ x, A.weighted h x z ∂dx) = _
      unfold positive
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      change physical h x • A.F x z = _
      rw [hz,smul_comm]
      change Real.exp _ • (h (position x) * _) = _
      rw [mul_comm (h (position x))]
    · rw [interchange]
      apply integral_congr_ae
      filter_upwards with x
      rw [Family.weighted,_root_.map_smul,hA,smul_eq_mul,mul_comm]
      rfl

end
end SpinGap.Exchange

namespace SpinGap.Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exchange_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Exchange.PointSpectrum m a)) :
    D/2 ≤ m := by
  apply weak_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toWeak⟩⟩
end SpinGap.Operator
#print axioms SpinGap.Exchange.interchange
#print axioms SpinGap.Exchange.Family.summable
#print axioms SpinGap.Exchange.PointSpectrum.toWeak
#print axioms SpinGap.Operator.exchange_gap
