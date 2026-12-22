import SpatialProbe

/-! The fourth angular moment and a two-component local measurement.
Only a cyclic permutation and a 45 degree change of coordinates
are needed. The identity also holds on the massless shell. -/
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SpinGap.Shear.Point
open Pairing FreeScalar
noncomputable section

def cycle (k : Space3) : Space3 := (k.2.1,k.2.2,k.1)
def turn (k : Space3) : Space3 :=
  ((k.1+k.2.1)/Real.sqrt 2,(k.1-k.2.1)/Real.sqrt 2,k.2.2)

lemma turn_twice (k : Space3) : turn (turn k) = k := by
  ext <;> simp [turn] <;> field_simp

def permute : Space3 ≃ₗ[ℝ] Space3 where
  toFun := cycle
  invFun := cycle ∘ cycle
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagonal : Space3 ≃ₗ[ℝ] Space3 where
  toFun := turn
  invFun := turn
  left_inv := turn_twice
  right_inv := turn_twice
  map_add' := by intro x y; ext <;> simp [turn] <;> ring
  map_smul' := by intro r x; ext <;> simp [turn] <;> ring

lemma cycle_sq (k : Space3) : Spectrum.sq (cycle k) = Spectrum.sq k := by
  simp [Spectrum.sq,dot,cycle]
  ring

lemma turn_sq (k : Space3) : Spectrum.sq (turn k) = Spectrum.sq k := by
  simp only [Spectrum.sq,dot,turn,← pow_two,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma square (v : Pairing.V) : ‖v‖^2 = Spectrum.sq (coords v) := by
  have hv : vec (coords v) = v := basisChange.symm_apply_apply v
  rw [← real_inner_self_eq_norm_sq,Spectrum.sq,← inner_coords,hv]

lemma preserves (R : Space3 ≃ₗ[ℝ] Space3) (h : ∀ k, Spectrum.sq (R k) = Spectrum.sq k) :
    MeasurePreserving R dx dx := by
  let L := (basisChange.toLinearEquiv.trans R).trans basisChange.symm.toLinearEquiv
  have he (v : Pairing.V) : coords (L v) = R (coords v) := basisChange.apply_symm_apply _
  let U : Pairing.V ≃ₗᵢ[ℝ] Pairing.V := {
    toLinearEquiv := L
    norm_map' := by
      intro v
      have hs : ‖L v‖^2 = ‖v‖^2 := by rw [square,square,he,h]
      nlinarith [norm_nonneg (L v),norm_nonneg v] }
  have hR : Measurable R := R.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hR,?_⟩
  rw [← measure_coords.map_eq,Measure.map_map hR measure_coords.measurable,
    show R ∘ coords = coords ∘ U from funext fun v => (he v).symm,
    ← Measure.map_map measure_coords.measurable U.measurePreserving.measurable,
    U.measurePreserving.map_eq]

lemma cycle_volume : MeasurePreserving cycle dx dx := preserves permute cycle_sq
lemma turn_volume : MeasurePreserving turn dx dx := preserves diagonal turn_sq

def triple (f : Space3 → ℝ) (k : Space3) := f k + f (cycle k) + f (cycle (cycle k))
def angular (f : Space3 → ℝ) (k : Space3) := 3 * triple f k + 2 * triple (f ∘ turn) k

lemma preserve_integral {R : Space3 → Space3} (hR : MeasurePreserving R dx dx)
    {f : Space3 → ℝ} (hf : Integrable f dx) :
    Integrable (f ∘ R) dx ∧ (∫ k, f (R k) ∂dx) = ∫ k, f k ∂dx := by
  refine ⟨(hR.integrable_comp hf.aestronglyMeasurable).mpr hf,?_⟩
  have hm : AEStronglyMeasurable f (dx.map R) := by rw [hR.map_eq]; exact hf.aestronglyMeasurable
  rw [← integral_map hR.measurable.aemeasurable hm,hR.map_eq]

lemma triple_integral {f : Space3 → ℝ} (hf : Integrable f dx) :
    Integrable (triple f) dx ∧ (∫ k, triple f k ∂dx) = 3 * ∫ k, f k ∂dx := by
  obtain ⟨h₁,e₁⟩ := preserve_integral cycle_volume hf
  obtain ⟨h₂,e₂⟩ := preserve_integral cycle_volume h₁
  refine ⟨(hf.add h₁).add h₂,?_⟩
  unfold triple
  simp only [Function.comp_apply] at e₂
  erw [integral_add (hf.add h₁) h₂,integral_add hf h₁]
  simp only [Function.comp_apply,e₂,e₁]
  ring

theorem angular_integral {f : Space3 → ℝ} (hf : Integrable f dx) :
    Integrable (angular f) dx ∧ (∫ k, angular f k ∂dx) = 15 * ∫ k, f k ∂dx := by
  obtain ⟨ht,et⟩ := preserve_integral turn_volume hf
  obtain ⟨h₁,e₁⟩ := triple_integral hf
  obtain ⟨h₂,e₂⟩ := triple_integral ht
  refine ⟨(h₁.const_mul _).add (h₂.const_mul _),?_⟩
  unfold angular
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_mul_left,integral_mul_left,e₁,e₂]
  simp only [Function.comp_apply,et]
  ring

theorem quartic (k : Space3) :
    angular (fun u => u.1^2*u.2.1^2) k = Spectrum.sq k ^ 2 := by
  simp only [angular,triple,Function.comp_apply,turn,cycle,div_pow,
    Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Spectrum.sq,dot]
  ring

def energyKernel (t : ℝ) (k : Space3) (M : ℝ) :=
  Real.exp (M - (t+2)*energy M k) * (Spectrum.sq k ^ 2 / (2 * energy M k))

lemma angular_kernel (t : ℝ) (k : Space3) (M : ℝ) :
    energyKernel t k M = angular (fun u => kernel false t u M) k := by
  have hc (p : Space3) : energy M (cycle p) = energy M p := by rw [energy,energy,cycle_sq]
  have ht (p : Space3) : energy M (turn p) = energy M p := by rw [energy,energy,turn_sq]
  rw [energyKernel,← quartic]
  simp only [angular,triple,Function.comp_apply,kernel,hc,ht,numerator,Bool.false_eq_true,if_false]
  ring

variable {t : ℝ}

def energyPart (ν : Measure ℝ) (t : ℝ) (k : Space3) := ∫ M, energyKernel t k M ∂ν

lemma triple_part (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) (R : Space3 → Space3)
    (k : Space3) :
    Integrable (fun M => triple (fun u => kernel false t (R u) M) k) ν ∧
    (∫ M, triple (fun u => kernel false t (R u) M) k ∂ν) =
      triple (part false ν t ∘ R) k := by
  have h (u) := kernel_int false ν ht (R u)
  refine ⟨((h _).add (h _)).add (h _),?_⟩
  unfold triple
  erw [integral_add ((h k).add (h (cycle k))) (h (cycle (cycle k))),integral_add (h k) (h (cycle k))]
  rfl

lemma energy_rep (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    energyPart ν t = angular (part false ν t) := by
  funext k
  obtain ⟨hi,ei⟩ := triple_part ν ht id k
  obtain ⟨ht,et⟩ := triple_part ν ht turn k
  unfold energyPart
  simp_rw [angular_kernel]
  unfold angular
  erw [integral_add (hi.const_mul 3) (ht.const_mul 2),integral_mul_left,integral_mul_left,
      et]
  exact congrArg (fun r => 3*r + 2*triple (part false ν t ∘ turn) k) ei

theorem energy_integral (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    Integrable (energyPart ν t) dx ∧
    (∫ k, energyPart ν t k ∂dx) = 15 * ∫ k, part false ν t k ∂dx := by
  rw [energy_rep ν ht]
  exact angular_integral (Box.part_int false ν ht)

end
end SpinGap.Shear.Point
#print axioms SpinGap.Shear.Point.turn_volume
#print axioms SpinGap.Shear.Point.angular_integral
#print axioms SpinGap.Shear.Point.quartic
#print axioms SpinGap.Shear.Point.angular_kernel
#print axioms SpinGap.Shear.Point.energy_integral
