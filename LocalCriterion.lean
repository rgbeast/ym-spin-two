import Covariance
import TubeTotal
import DoubleReflection

/-! Assemble the criterion from real-time cyclicity, a unique invariant
vacuum, boost covariance of vector laws and local Euclidean samples. -/
open Set Filter MeasureTheory
open scoped InnerProductSpace
namespace SpinGap
open Diagonal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Resolution E}

/-- The spatial data are scalar limits on ordered approximants. No
uniform bound or double-reflection identity is an input. -/
structure SampledWord (A : Resolution E) (o : Vacuum.State E) (κ : ℂ) (u : E) where
  v : Fin 3 → ℝ → Space3 → ℂ
  spatial : Reflection.Data A v
  fourier : ∀ j, Vacuum.FourierData A o (v j)
  regular : ∀ᶠ s in atTop, ∀ j, Continuous (v j s)
  response : ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, ∃ Q J : ℂ,
    HasDerivAt (fun t => ⟪u,A.U 0 t u⟫_ℂ) (-Q) s ∧
    Nonempty (Flux.ClassicalWard A (fun j => v j s) κ J) ∧
    Real.exp (-(s*ε)) * ‖Q‖ ≤ ‖J‖

def SampledWord.word {o : Vacuum.State E} {κ : ℂ} {u : E}
    (W : SampledWord A o κ u) : Word A o κ u :=
  ⟨W.v,W.spatial.spatial,W.fourier,W.regular,W.response⟩

def SampledWord.of_exact {o : Vacuum.State E} {κ : ℂ} {u : E}
    (v : Fin 3 → ℝ → Space3 → ℂ) (spatial : Reflection.Data A v)
    (fourier : ∀ j, Vacuum.FourierData A o (v j))
    (ward : ∀ᶠ s in atTop, ∃ Q : ℂ, HasDerivAt (fun t => ⟪u,A.U 0 t u⟫_ℂ) (-Q) s ∧
      Nonempty (Flux.ClassicalWard A (fun j => v j s) κ Q)) : SampledWord A o κ u :=
  let W := Word.of_exact v spatial.spatial fourier ward
  ⟨v,spatial,fourier,W.regular,W.response⟩

/-- No spectral infimum, Euclidean totality, or support invariance is
specified. Each chosen patch can be bounded and arbitrarily small.
The word index is countable when the list index is countable. -/
structure LocalData (A : Resolution E) where
  vacuum : Vacuum.State E
  simple : A.SimpleVacuum vacuum
  covariance : A.LawCovariance
  κ : ℂ
  nonzero : κ ≠ 0
  family : Tube.Family E
  analytic : ∀ i, (family.fields i).SectionAnalytic
  patch : ∀ i, Tube.Patch (family.length i)
  samples : ∀ i, Tube.Samples (patch i)
  words : ∀ i k, Nonempty (SampledWord A vacuum κ
    ((family.fields i).smeared ((samples i).test k)))

def LocalData.theory (C : LocalData A) : Theory A where
  vacuum := C.vacuum
  unique := C.simple.unique
  boost := C.covariance.boosts
  κ := C.κ
  nonzero := C.nonzero
  ι := C.family.I × ℕ
  F := C.family.sample C.samples
  total := C.family.sample_total C.samples C.analytic
  words := fun p => (C.words p.1 p.2).map SampledWord.word

/-- Providing the data on each open patch suffices. The normalized
countable sample system is chosen independently of the spectral laws. -/
def LocalData.of_patches (o : Vacuum.State E) (h : A.SimpleVacuum o) (hc : A.LawCovariance)
    (κ : ℂ) (hk : κ ≠ 0) (F : Tube.Family E)
    (ha : ∀ i, (F.fields i).SectionAnalytic) (U : ∀ i, Tube.Patch (F.length i))
    (w : ∀ i, ∀ φ : Tube.Smear (F.length i), tsupport φ.f ⊆ (U i).U →
      Nonempty (SampledWord A o κ ((F.fields i).smeared φ))) : LocalData A where
  vacuum := o
  simple := h
  covariance := hc
  κ := κ
  nonzero := hk
  family := F
  analytic := ha
  patch := U
  samples := fun i => (U i).samples.some
  words := fun i k => w i _ ((U i).samples.some.inside k)

/-- The version using all smooth normalized positive tests only needs
analyticity on complex lines and the weak boundary limit. -/
def Theory.of_tube (o : Vacuum.State E) (h : A.SimpleVacuum o) (hc : A.LawCovariance)
    (κ : ℂ) (hk : κ ≠ 0) (F : Tube.Family E)
    (w : ∀ i, ∀ φ : Tube.Smear (F.length i),
      Nonempty (Word A o κ ((F.fields i).smeared φ))) : Theory A where
  vacuum := o
  unique := h.unique
  boost := hc.boosts
  κ := κ
  nonzero := hk
  ι := F.Index
  F := F.word
  total := F.total
  words := fun p => w p.1 p.2

end
end SpinGap
#print axioms SpinGap.SampledWord.word
#print axioms SpinGap.SampledWord.of_exact
#print axioms SpinGap.LocalData.theory
#print axioms SpinGap.LocalData.of_patches
#print axioms SpinGap.Theory.of_tube
