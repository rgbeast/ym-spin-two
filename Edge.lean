import Universal

/-! The sharp spin-two edge exists in every nontrivial theory.
Its definition uses the supremum of all admissible lower bounds.
Neither a positive gap nor any point spectrum is assumed. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace SpinGap
open Flux Polarization Diagonal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Resolution E}

lemma Polarization.SpinTwo.component {p : Momentum} {t : Tensor} (h : SpinTwo p t) :
    ∃ a b, t a b ≠ 0 := by
  by_contra! hz
  apply (spin_iff.mp h).2
  exact ⟨0,by funext a b; simp [hz,scalar]⟩

lemma Polarization.SpinTwo.energy_pos {p : Momentum} {t : Tensor} (h : SpinTwo p t)
    (hp : Physical p t) : 0 < p 0 := by
  have he := h.1
  rw [mass2_eq] at he
  nlinarith [hp.future,sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]

namespace Diagonal.Resolution

variable (A)

def thresholds : Set ℝ := {d | 0 ≤ d ∧ A.Threshold d}

def spinEdge := sSup A.thresholds

lemma thresholds_nonempty : A.thresholds.Nonempty := by
  refine ⟨0,le_rfl,Eventually.of_forall ?_⟩
  intro x hx
  simpa using hx.1.le

/-- Damped stress components ensure that nonzero spin-two amplitudes
belong to the joint spectrum of the excitation space. -/
lemma supported_spin :
    ∀ᵐ x ∂A.μ, SpinTwo (A.p x) (A.t x) → A.momentum x ∈ A.states := by
  choose u hu using A.point
  have he : ∀ᵐ x ∂A.μ, ∀ a b, A.ψ (u a b) x = Real.exp (-(A.p x 0)) • A.t x a b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (hu a)
  have hs : ∀ᵐ x ∂A.μ, ∀ a b, 0 < A.energy x → A.ψ (u a b) x ≠ 0 →
      A.momentum x ∈ A.states :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => A.supported (u a b)
  filter_upwards [he,hs,A.physical] with x hx h hp hspin
  obtain ⟨a,b,hab⟩ := hspin.component
  apply h a b (hspin.energy_pos hp)
  rw [hx]
  exact smul_ne_zero (Real.exp_pos _).ne' hab

lemma mass_at {d : ℝ} (hd : 0 ≤ d) (S : Spectrum.Sector d)
    {x : A.X} (hx : A.momentum x ∈ S.states) : d^2 ≤ mass2 (A.p x) := by
  have h := Spectrum.mass S hd hx
  simp only [momentum,energy,Spectrum.sq,Pairing.dot,neg_mul_neg,← pow_two] at h
  rw [mass2_eq]
  linarith

lemma threshold_gap (h : A.Boosts) (hne : A.states.Nonempty) : A.Threshold A.gap := by
  filter_upwards [A.supported_spin] with x hx hs
  exact A.mass_at (A.gap_nonneg hne) (A.sector h) (hx hs)

lemma threshold_sup (hb : BddAbove A.thresholds) : A.Threshold A.spinEdge := by
  obtain ⟨s,_,hl,hs⟩ := exists_seq_tendsto_sSup A.thresholds_nonempty hb
  have he : ∀ᵐ x ∂A.μ, ∀ n, SpinTwo (A.p x) (A.t x) → (s n)^2 ≤ mass2 (A.p x) :=
    ae_all_iff.mpr fun n => (hs n).2
  filter_upwards [he] with x hx ht
  exact le_of_tendsto (hl.pow 2) (Eventually.of_forall fun n => hx n ht)

end Diagonal.Resolution

namespace Theory
variable [CompleteSpace E] [Nontrivial E] (T : Theory A) (hne : A.states.Nonempty)
include T hne

lemma upper : 2 * A.gap ∈ upperBounds A.thresholds := by
  intro d hd
  rcases hd.1.eq_or_lt with he|hp
  · linarith [A.gap_nonneg hne]
  · linarith [T.gap hp hd.2 hne]

/-- The two edges are comparable, with exact endpoints. -/
theorem edges : A.gap ≤ A.spinEdge ∧ A.spinEdge ≤ 2 * A.gap :=
  ⟨le_csSup ⟨_,T.upper hne⟩ ⟨A.gap_nonneg hne,A.threshold_gap T.boost hne⟩,
    csSup_le A.thresholds_nonempty (T.upper hne)⟩

theorem attained : IsGreatest A.thresholds A.spinEdge :=
  ⟨⟨(A.gap_nonneg hne).trans (T.edges hne).1,A.threshold_sup ⟨_,T.upper hne⟩⟩,
    fun _ h => le_csSup ⟨_,T.upper hne⟩ h⟩

/-- Even if the bottom of the spin-two spectrum is not an atom, every
open upper cut above it detects a non-null set of timelike spin-two modes. -/
theorem spin_below {b : ℝ} (hb : A.spinEdge < b) :
    ∃ᶠ x in ae A.μ, SpinTwo (A.p x) (A.t x) ∧ mass2 (A.p x) < b^2 := by
  by_contra hf
  apply (not_le.mpr hb)
  apply (T.attained hne).2
  refine ⟨(T.attained hne).1.1.trans hb.le,?_⟩
  filter_upwards [not_frequently.mp hf] with x hx hs
  exact le_of_not_gt fun h => hx ⟨hs,h⟩

theorem gap_iff : 0 < A.gap ↔ 0 < A.spinEdge := by
  obtain ⟨h₁,h₂⟩ := T.edges hne
  constructor <;> intro h <;> linarith

end Theory
end
end SpinGap

#print axioms SpinGap.Diagonal.Resolution.supported_spin
#print axioms SpinGap.Diagonal.Resolution.threshold_gap
#print axioms SpinGap.Theory.edges
#print axioms SpinGap.Theory.attained
#print axioms SpinGap.Theory.spin_below
#print axioms SpinGap.Theory.gap_iff
