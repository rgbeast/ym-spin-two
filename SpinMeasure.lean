import Diagonal

/-! A concrete representative of the spin-two mass measure class.
The polynomial TT projector and a strictly positive heat weight avoid
division by p². The Euclidean sum of squares is only a choice of norm. -/
open MeasureTheory Filter Set
namespace SpinGap
open Polarization Flux Diagonal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Diagonal.Resolution
variable (A : Resolution E)

def mass (x : A.X) : ℝ := Real.sqrt (mass2 (A.p x))

def dampedTT (i j : Ix) (x : A.X) : ℂ :=
  Real.exp (-(2 * A.p x 0)) • TT (A.p x) (A.t x) i j

def weight (x : A.X) : ℝ := ∑ i, ∑ j, ‖A.dampedTT i j x‖^2

def spinDensity (x : A.X) :=
  if 0 < mass2 (A.p x) then ENNReal.ofReal (A.weight x) else 0

def σ₂ : Measure ℝ := (A.μ.withDensity A.spinDensity).map A.mass

lemma mass2_meas : Measurable (fun x => mass2 (A.p x)) := by
  simp_rw [mass2_eq]
  exact ((((A.momentum_meas 0).pow_const 2).sub ((A.momentum_meas 1).pow_const 2)).sub
    ((A.momentum_meas 2).pow_const 2)).sub ((A.momentum_meas 3).pow_const 2)

lemma mass_meas : Measurable A.mass := Real.continuous_sqrt.measurable.comp A.mass2_meas

lemma trace_meas : Measurable (fun x => trace (A.t x)) := by
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (A.tensor_meas i i)

lemma damped_meas (i j : Ix) : Measurable (A.dampedTT i j) := by
  have hp (a : Ix) := Complex.continuous_ofReal.measurable.comp (A.momentum_meas a)
  have hu := Complex.continuous_ofReal.measurable.comp A.mass2_meas
  exact (measurable_const.mul (A.momentum_meas 0)).neg.exp.smul
    (((measurable_const.mul hu).mul (A.tensor_meas i j)).add
      (A.trace_meas.mul (((hp i).mul (hp j)).sub (hu.mul measurable_const))))

lemma weight_meas : Measurable A.weight :=
  Finset.measurable_sum Finset.univ fun i _ =>
    Finset.measurable_sum Finset.univ fun j _ => (A.damped_meas i j).norm.pow_const 2

lemma density_meas : Measurable A.spinDensity :=
  Measurable.ite (measurableSet_lt measurable_const A.mass2_meas)
    A.weight_meas.ennreal_ofReal measurable_const

lemma weight_nonneg (x : A.X) : 0 ≤ A.weight x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma weight_zero (x : A.X) : A.weight x = 0 ↔ TT (A.p x) (A.t x) = 0 := by
  constructor
  · intro he
    funext i j
    have h : ‖A.dampedTT i j x‖^2 ≤ A.weight x := by
      apply le_trans (Finset.single_le_sum (f := fun b => ‖A.dampedTT i b x‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun a => ∑ b, ‖A.dampedTT a b x‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [he] at h
    have hz := le_antisymm h (sq_nonneg _)
    simpa [dampedTT,smul_eq_zero,(Real.exp_pos _).ne'] using hz
  · intro he
    simp [weight,dampedTT,he]

lemma density_zero (x : A.X) :
    A.spinDensity x = 0 ↔ ¬ SpinTwo (A.p x) (A.t x) := by
  by_cases h : 0 < mass2 (A.p x)
  · simp only [spinDensity,ite_true,if_pos h,ENNReal.ofReal_eq_zero,SpinTwo,h,true_and,not_not]
    exact ⟨fun he => (A.weight_zero x).mp (le_antisymm he (A.weight_nonneg _)),
      fun he => ((A.weight_zero x).mpr he).le⟩
  · simp [spinDensity,SpinTwo,h]

/-- Equality of null sets is enough for arbitrary Borel mass laws. -/
theorem spin_null {B : Set ℝ} (hB : MeasurableSet B) :
    A.σ₂ B = 0 ↔ ∀ᵐ x ∂A.μ, SpinTwo (A.p x) (A.t x) → A.mass x ∉ B := by
  rw [σ₂,Measure.map_apply A.mass_meas hB,withDensity_apply _ (A.mass_meas hB),
    setLIntegral_eq_zero_iff (A.mass_meas hB) A.density_meas]
  simp only [A.density_zero,mem_preimage]
  exact ⟨fun h => h.mono fun _ he hs hx => he hx hs,fun h => h.mono fun _ he hx hs => he hs hx⟩

theorem spin_threshold {d : ℝ} (hd : 0 ≤ d) :
    A.σ₂ (Ioo 0 d) = 0 ↔ A.Threshold d := by
  rw [A.spin_null measurableSet_Ioo]
  constructor
  · intro h
    filter_upwards [h] with x hx hs
    have he : d ≤ A.mass x := le_of_not_gt fun hl => hx hs ⟨Real.sqrt_pos.mpr hs.1,hl⟩
    exact (Real.le_sqrt hd hs.1.le).mp he
  · intro h
    filter_upwards [h] with x hx hs he
    exact (not_lt.mpr (Real.le_sqrt_of_sq_le (hx hs))) he.2

theorem spin_positive : A.σ₂ (Iic 0) = 0 := by
  apply (A.spin_null measurableSet_Iic).mpr
  exact Eventually.of_forall fun _ h => not_le.mpr (Real.sqrt_pos.mpr h.1)

end Diagonal.Resolution
end
end SpinGap

#print axioms SpinGap.Diagonal.Resolution.weight_zero
#print axioms SpinGap.Diagonal.Resolution.spin_null
#print axioms SpinGap.Diagonal.Resolution.spin_threshold
#print axioms SpinGap.Diagonal.Resolution.spin_positive

/-! Finiteness of the positive mass law follows from the existence
of the damped stress components, at one unit of Euclidean time. -/
open MeasureTheory Set Filter
namespace SpinGap
open Flux Polarization Diagonal
noncomputable section

namespace Polarization
variable {p : Momentum} {t : Tensor}

lemma Physical.mass_bound (_h : Physical p t) : mass2 p ≤ p 0 ^ 2 := by
  rw [mass2_eq]
  linarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]

lemma Physical.coord_bound (h : Physical p t) (i : Ix) : ‖(↑(p i) : ℂ)‖ ≤ p 0 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hc := h.cone
  rw [mass2_eq] at hc
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ h.future)
  fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]

lemma metric_bound (i j : Ix) : ‖(↑(metric i j) : ℂ)‖ ≤ 1 := by
  unfold metric sign
  split_ifs <;> simp

lemma Physical.scalar_bound (h : Physical p t) (i j : Ix) :
    ‖(↑(p i) : ℂ) * ↑(p j) - ↑(mass2 p) * ↑(metric i j)‖ ≤ 2 * p 0 ^ 2 := by
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul]
  have hm : ‖(↑(mass2 p) : ℂ)‖ ≤ p 0 ^ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg h.cone]
    exact h.mass_bound
  exact (add_le_add (mul_le_mul (h.coord_bound i) (h.coord_bound j) (norm_nonneg _) h.future)
    (mul_le_mul hm (metric_bound i j) (norm_nonneg _) (sq_nonneg _))).trans (by nlinarith)

lemma exp_quadratic (e : ℝ) (h : 0 ≤ e) : Real.exp (-e) * e^2 ≤ 4 := by
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have he : Real.exp e = Real.exp (e/2)^2 := by
    rw [pow_two,← Real.exp_add]; congr 1; ring
  rw [he]
  nlinarith [Real.add_one_le_exp (e/2)]

lemma damped_bound (hp : Physical p t) {V : ℝ}
    (h : ∀ i j, Real.exp (-(p 0)) * ‖t i j‖ ≤ V) (i j : Ix) :
    ‖Real.exp (-(2 * p 0)) • TT p t i j‖ ≤ 44 * V := by
  let a := Real.exp (-(p 0))
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have ht : a * ‖trace t‖ ≤ 4 * V := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans
    rw [Finset.mul_sum]
    have hs (k : Ix) : ‖(↑(sign k) : ℂ)‖ = 1 := by
      unfold sign; split_ifs <;> simp
    simp only [norm_mul,hs,one_mul]
    simp only [Fin.sum_univ_four]
    linarith [show a * ‖t 0 0‖ ≤ V from h 0 0,show a * ‖t 1 1‖ ≤ V from h 1 1,
      show a * ‖t 2 2‖ ≤ V from h 2 2,show a * ‖t 3 3‖ ≤ V from h 3 3]
  have he : Real.exp (-(2 * p 0)) = a * a := by
    dsimp [a]; rw [← Real.exp_add]; congr 1; ring
  have hu : ‖(↑(mass2 p) : ℂ)‖ ≤ p 0 ^ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg hp.cone]
    exact hp.mass_bound
  have hb : a * p 0 ^ 2 ≤ 4 := exp_quadratic _ hp.future
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,he,TT,scalar]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg ha ha)).trans
  rw [norm_mul,norm_mul,norm_mul]
  have h3 : ‖(3:ℂ)‖ = 3 := by norm_num
  rw [h3]
  have hq := hp.scalar_bound i j
  have hm := mul_le_mul ((mul_le_mul_of_nonneg_left hu ha).trans hb) (h i j)
    (mul_nonneg ha (norm_nonneg _)) (by norm_num)
  have hn := mul_le_mul ((mul_le_mul_of_nonneg_left hq ha).trans
    (show a * (2 * p 0^2) ≤ 8 by linarith)) ht (mul_nonneg ha (norm_nonneg _)) (by norm_num)
  change a * _ * (a * _) ≤ _ at hm
  linarith

end Polarization

namespace Diagonal.Resolution
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Resolution E)

def baseWeight (x : A.X) :=
  ∑ i, ∑ j, ‖Real.exp (-(A.p x 0)) • A.t x i j‖^2

lemma base_integrable : Integrable A.baseWeight A.μ := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  obtain ⟨u,hu⟩ := A.point i j
  exact (A.square u).congr (hu.mono (fun _ hx => by simp [hx]))

lemma weight_integrable : Integrable A.weight A.μ := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  apply (A.base_integrable.const_mul ((44:ℝ)^2)).mono'
    ((A.damped_meas i j).norm.pow_const 2).aestronglyMeasurable
  filter_upwards [A.physical] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hw : 0 ≤ A.baseWeight x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (a b : Ix) :
      Real.exp (-(A.p x 0)) * ‖A.t x a b‖ ≤ Real.sqrt (A.baseWeight x) := by
    have he : ‖Real.exp (-(A.p x 0)) • A.t x a b‖^2 ≤ A.baseWeight x := by
      apply le_trans (Finset.single_le_sum
        (f := fun k => ‖Real.exp (-(A.p x 0)) • A.t x a k‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
      exact Finset.single_le_sum (f := fun d => ∑ k, ‖Real.exp (-(A.p x 0)) • A.t x d k‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at he
    exact Real.le_sqrt_of_sq_le he
  have h := pow_le_pow_left (norm_nonneg _) (damped_bound hx hb i j) 2
  rw [mul_pow,Real.sq_sqrt hw] at h
  exact h

lemma spin_finite : IsFiniteMeasure A.σ₂ := by
  constructor
  rw [σ₂,Measure.map_apply A.mass_meas MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (f := A.spinDensity)
    (g := fun x => ENNReal.ofReal (A.weight x)) ?_) ?_
  · intro x
    unfold spinDensity
    split_ifs <;> simp
  · rw [← ofReal_integral_eq_lintegral_ofReal A.weight_integrable
      (ae_of_all _ A.weight_nonneg)]
    exact ENNReal.ofReal_lt_top

end Diagonal.Resolution
end
end SpinGap

#print axioms SpinGap.Polarization.damped_bound
#print axioms SpinGap.Diagonal.Resolution.spin_finite
