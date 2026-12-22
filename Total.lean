import Surface
import Rotation
import Local

/-! Spectral projections select words without a uniform lower bound on their weights. -/
open MeasureTheory Topology Set Filter
namespace SpinGap
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type}

/-- Projection on the open energy window (0,b). The second field is the
lower-edge property of the physical spectrum on the vacuum complement. -/
structure Windows (m : ℝ) (F : ι → H) where
  proj : ℝ → H →L[ℂ] H
  floor : ∀ b, proj b = 0 → b ≤ m
  energy : ι → Measure ℝ
  finite : ∀ i, IsFiniteMeasure (energy i)
  positive : ∀ i, ∀ᵐ x ∂energy i, 0 ≤ x
  measure : ∀ i b, (energy i (Ioo 0 b)).toReal = ‖proj b (F i)‖ ^ 2

variable {m D : ℝ} {F : ι → H} (w : Windows m F)

/-- The projection may be arbitrarily small on every chosen word.
Totality rules out its vanishing on all of them. -/
theorem Windows.detect (ht : Dense (Submodule.span ℂ (range F) : Set H))
    {b : ℝ} (hb : m < b) : ∃ i, 0 < w.energy i (Ioo 0 b) := by
  by_contra! h
  apply (not_le.mpr hb) (w.floor b _)
  apply ContinuousLinearMap.ext_on ht
  rintro _ ⟨i,rfl⟩
  have he := w.measure i b
  simp only [nonpos_iff_eq_zero.mp (h i)] at he
  change 0 = ‖w.proj b (F i)‖ ^ 2 at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)

theorem Windows.edge (ht : Dense (Submodule.span ℂ (range F) : Set H))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℝ) (i : ι), b < m + δ ∧ ∀ η : ℝ, 0 < η → 0 < w.energy i (Ioo 0 (b+η)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_add_of_pos_right m hδ)
  obtain ⟨i,hi⟩ := w.detect ht hb
  exact ⟨b,i,hb',fun η h => hi.trans_le (measure_mono (Ioo_subset_Ioo_right
    (le_add_of_nonneg_right h.le)))⟩

/-- An auxiliary three-momentum mollifier, independent of the theory. -/
def unitKernel : Kernel := by
  let p : ContDiffBump (0:Space3) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨p.normed dx, p.contDiff_normed, ?_, p.integral_normed⟩
  intro x hx
  by_contra hn
  have hh : x ∈ Function.support (p.normed dx) := hn
  rw [p.support_normed_eq, Metric.mem_ball, dist_zero_right] at hh
  exact (not_lt_of_ge hx.le) hh

namespace Operator
open Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- One word. The finite Ward test is retained at the same separation
as the centered Laplace representation. -/
structure Reading {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Resolution E) (S : Spectrum.Sector m) (κ : ℂ) (μ : Measure ℝ) where
  a : ℝ → C(Space3,ℂ)
  v : Fin 3 → ℝ → Space3 → ℂ
  rotation : Rotation A a
  source : ∀ j, Intervals.Ordered S (v j)
  moment : ∀ᶠ s in atTop, ∀ x, a s x = -Complex.I * ∑ j, ↑(Pairing.vec x j) * v j s x
  finiteWard : ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, ∃ J : ℂ,
    Nonempty (Flux.Tests A (fun j => v j s) κ J) ∧
      Real.exp (-(s*ε)) * ‖(↑(∫ t, kernelE s t ∂μ) : ℂ)‖ ≤ ‖J‖

variable {A : Resolution E} [Nontrivial E] {S : Spectrum.Sector m} {κ : ℂ} {μ : Measure ℝ}

def Reading.components (r : Reading A S κ μ) : Intervals.Data S r.a :=
  ⟨unitKernel,r.v,r.source,r.moment⟩

def Reading.reflected (r : Reading A S κ μ) (hm : 0 ≤ m) (hd : 0 < D)
    (hs : A.CurlFloor D) : Reflected E D r.a :=
  r.rotation.reflected hd hs (Local.spatial_growth r.components hm r.rotation.pos.le)

theorem Reading.response (r : Reading A S κ μ) (hm : 0 ≤ m) (hd : 0 < D)
    (hs : A.CurlFloor D) (hk : κ ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, Real.exp (-(s*ε)) *
      ‖(2 * Complex.I / κ) * (↑(∫ t, kernelE s t ∂μ) : ℂ)‖ ≤ ‖full (fun t => ⇑(r.a t)) s 0‖ := by
  intro ε hε
  have ha := (((r.reflected hm hd hs).pointwise hd).spatial hd).integrable
  refine ((r.finiteWard ε hε).and_eventually (ha.and r.moment)).mono ?_
  rintro s ⟨⟨J,⟨u⟩,hj⟩,hi,h⟩
  have he : full (fun t => ⇑(r.a t)) s 0 = (2 * Complex.I / κ) * J := by
    simpa [full, oscillate] using u.ward_limit hd hs hk (r.a s) hi h
  rw [he,norm_mul,norm_mul,← mul_assoc,mul_comm (Real.exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)

/-- No near-minimizing word, infinite-volume Ward identity or packet
is an input. The reflection and ordered Schwinger data remain hypotheses. -/
theorem compact_gap (hm : 0 ≤ m) (hd : 0 < D) (hs : A.CurlFloor D) (hk : κ ≠ 0)
    (ht : Dense (Submodule.span ℂ (range F) : Set H))
    (all : ∀ i, Nonempty (Reading A S κ (w.energy i))) : D/2 ≤ m := by
  apply interval_gap (E := E) hm hd S
  intro δ hδ
  obtain ⟨b,i,hb,hi⟩ := w.edge ht hδ
  obtain ⟨r⟩ := all i
  exact ⟨b,r.a,hb,⟨r.reflected hm hd hs⟩,
    ⟨⟨w.energy i,w.finite i,w.positive i,hi,κ,hk,r.response hm hd hs hk⟩⟩,
    ⟨r.components⟩⟩

end Operator
end
end SpinGap
#print axioms SpinGap.Windows.detect
#print axioms SpinGap.Windows.edge
#print axioms SpinGap.unitKernel
#print axioms SpinGap.Operator.Reading.response
#print axioms SpinGap.Operator.compact_gap
