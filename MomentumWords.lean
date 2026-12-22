import ConeWords
import LocalCriterion

/-! Totality directly from momentum distributions. The Euclidean
vectors are defined by applying these distributions to cut-off
exponentials. There is no tube, boundary value, or analyticity
assumption in this interface. -/
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace SpinGap.Cone
open Tube Profile Diagonal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Resolution E}
  {n : ℕ}

abbrev Distribution (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) :=
  RawTest n →L[ℂ] E

def scalar (D : Distribution E n) (v : E) := (innerSL ℂ v).comp D

def Spectral (D : Distribution E n) :=
  ∀ v : E, Carriers.OnCompact (cone n) (scalar D v)

/-- For each gap, applying any smooth frequency filter to a dense set
of product tests yields finite sums of translation matrix elements.
The left vector may be restricted to a dense domain. -/
def MatrixElements (A : Resolution E) (D : Distribution E n) :=
  Dense {v : E | ∀ i : Fin n, Dense (Insertion.Products A
    (ContinuousLinearMap.proj i) (fun _ => scalar D v) (fun _ w => w))}

theorem MatrixElements.spectral {D : Distribution E n} (h : MatrixElements A D) :
    Spectral D := by
  intro v f hf hz
  have hc : IsClosed {w : E | ⟪w,D f⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine closure_minimal ?_ hc (h v)
  intro w hw
  let G := fun i : Fin n => {p : Points n | Intervals.forward (p i)}
  have hg (i) : IsClosed (G i) := isClosed_le
    (continuous_snd.comp (continuous_apply i)).norm (continuous_fst.comp (continuous_apply i))
  have hh (i) : Carriers.OnCompact (G i) (scalar D w) := Insertion.internal_carrier (hw i)
  apply Insertion.all_inter Finset.univ hg hh f hf
  exact fun p hp => hz p (fun i => hp i (Finset.mem_univ _))

def atPoint (D : Distribution E n) (y : Points n) :=
  D (Residual.packet (cone n) (exponent n y))

theorem atPoint_cont (D : Distribution E n) : ContinuousOn (atPoint D) (positive n) := by
  intro y hy
  exact (D.continuous.continuousAt.comp
    ((Residual.packet_cont (damping hy)).comp (exponent n).continuous.continuousAt)).continuousWithinAt

variable [CompleteSpace E]

def smeared (D : Distribution E n) (φ : Smear n) :=
  ∫ y, φ.f y • atPoint D y ∂volumeN n

theorem sample_annihilator {D : Distribution E n} (hs : Spectral D) {B : Patch n}
    (S : Samples B) {v : E} (h : ∀ k, ⟪v,smeared D (S.test k)⟫_ℂ = 0) :
    scalar D v = 0 := by
  have hc : IsClosed {u : E | ⟪v,u⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  apply patch_unique (B := B) (hs v)
  intro x hx
  have he := Smear.approximates_family S.test (atPoint_cont D) (B.inside hx) (S.fine x hx)
  exact closure_minimal (show range (fun i => smeared D (S.test i)) ⊆ _ by
    rintro _ ⟨i,rfl⟩; exact h i) hc he

/-- All real-time inputs are specified in the Fourier variables
conjugate to the spacetime gaps. Lists of length zero are allowed. -/
structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  I : Type
  length : I → ℕ
  fields : ∀ i, Distribution E (length i)
  support : ∀ i, Spectral (fields i)
  cyclic : Dense (Submodule.span ℂ (range
    (fun j : Σ i, RawTest (length i) => fields j.1 j.2)) : Set E)

namespace Family
variable (P : Family E) {U : ∀ i, Patch (P.length i)} (S : ∀ i, Samples (U i))

def sample (j : P.I × ℕ) := smeared (P.fields j.1) ((S j.1).test j.2)

theorem sample_total : Dense (Submodule.span ℂ (range (P.sample S)) : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro v hv
  have h := (Submodule.mem_orthogonal' _ _).mp hv
  have he : innerSL ℂ v = 0 := by
    apply ContinuousLinearMap.ext_on P.cyclic
    rintro _ ⟨⟨i,φ⟩,rfl⟩
    have hz := sample_annihilator (P.support i) (S i) (v := v)
      (fun k => h _ (Submodule.subset_span (mem_range_self (f := P.sample S) (i,k))))
    exact congrArg (fun W : RawTest (P.length i) →L[ℂ] ℂ => W φ) hz
  change v = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact congrArg (fun L : E →L[ℂ] ℂ => L v) he

end Family
end
end SpinGap.Cone

namespace SpinGap
open Diagonal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Resolution E}

structure MomentumData (A : Resolution E) where
  vacuum : Vacuum.State E
  simple : A.SimpleVacuum vacuum
  covariance : A.LawCovariance
  κ : ℂ
  nonzero : κ ≠ 0
  family : Cone.Family E
  patch : ∀ i, Tube.Patch (family.length i)
  samples : ∀ i, Tube.Samples (patch i)
  words : ∀ i k, Nonempty (SampledWord A vacuum κ
    (Cone.smeared (family.fields i) ((samples i).test k)))

def MomentumData.theory (C : MomentumData A) : Theory A where
  vacuum := C.vacuum
  unique := C.simple.unique
  boost := C.covariance.boosts
  κ := C.κ
  nonzero := C.nonzero
  ι := C.family.I × ℕ
  F := C.family.sample C.samples
  total := C.family.sample_total C.samples
  words := fun p => (C.words p.1 p.2).map SampledWord.word

def MomentumData.of_patches (o : Vacuum.State E) (h : A.SimpleVacuum o) (hc : A.LawCovariance)
    (κ : ℂ) (hk : κ ≠ 0) (F : Cone.Family E) (U : ∀ i, Tube.Patch (F.length i))
    (w : ∀ i, ∀ φ : Tube.Smear (F.length i), tsupport φ.f ⊆ (U i).U →
      Nonempty (SampledWord A o κ (Cone.smeared (F.fields i) φ))) : MomentumData A where
  vacuum := o
  simple := h
  covariance := hc
  κ := κ
  nonzero := hk
  family := F
  patch := U
  samples := fun i => (U i).samples.some
  words := fun i k => w i _ ((U i).samples.some.inside k)

end
end SpinGap

#print axioms SpinGap.Cone.MatrixElements.spectral
#print axioms SpinGap.Cone.atPoint_cont
#print axioms SpinGap.Cone.sample_annihilator
#print axioms SpinGap.Cone.Family.sample_total
#print axioms SpinGap.MomentumData.theory
#print axioms SpinGap.MomentumData.of_patches
