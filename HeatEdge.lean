import Resolvent

/-! The centered heat operator in Mathlib's complex Banach algebra.
This provides an operator-norm and ordinary spectrum formulation of
the gap test, also at a non-atomic lower edge. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace SpinGap
open Diagonal Operator
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma Vacuum.State.contraction (o : Vacuum.State E) (u : E) : ‖o.Q u‖ ≤ ‖u‖ := by
  by_cases hz : o.Q u = 0
  · simp [hz]
  have hm := norm_inner_le_norm (𝕜 := ℂ) u (o.Q u)
  rw [← o.q_idempotent u] at hm
  rw [← o.q_symmetric,o.q_idempotent,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),pow_two] at hm
  exact le_of_mul_le_mul_right hm (norm_pos_iff.mpr hz)

namespace Diagonal.Resolution
variable {A : Resolution E} {o : Vacuum.State E} {t s δ : ℝ}

def centered (A : Resolution E) (o : Vacuum.State E) (t : ℝ) : Op E := A.U 0 t - o.P

lemma heat_project (hv : A.UniqueVacuum o) (t : ℝ) :
    A.U 0 t * o.P = o.P := by
  ext u
  apply A.unique
  filter_upwards [A.eval _ (heat_ok le_rfl t) (o.P u),hv u] with x h hp
  rw [ContinuousLinearMap.mul_apply,U,h,hp]
  by_cases he : A.energy x = 0
  · change A.p x 0 = 0 at he
    simp [heat,he]
  · simp [he]

lemma project_heat (hv : A.UniqueVacuum o) (t : ℝ) :
    o.P * A.U 0 t = o.P := by
  ext u
  apply A.unique
  filter_upwards [hv (A.U 0 t u),A.eval _ (heat_ok le_rfl t) u,hv u] with x h ht hp
  rw [ContinuousLinearMap.mul_apply,h,hp,U,ht]
  by_cases he : A.energy x = 0
  · rw [if_pos he,if_pos he]
    change A.p x 0 = 0 at he
    simp [heat,he]
  · simp [he]

lemma centered_apply (hv : A.UniqueVacuum o) (t : ℝ) (u : E) :
    A.centered o t u = A.U 0 t (o.Q u) := by
  have h : A.U 0 t (o.P u) = o.P u :=
    congrArg (fun B : Op E => B u) (heat_project hv t)
  change A.U 0 t u - o.P u = A.U 0 t (u - o.P u)
  rw [map_sub,h]

lemma centered_norm_le (hv : A.UniqueVacuum o) (h : ∀ p ∈ A.states, δ ≤ p.1)
    (ht : 0 ≤ t) : ‖A.centered o t‖ ≤ Real.exp (-(δ*t)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro u
  rw [centered_apply hv]
  exact (estimate hv h (o.orthogonal u) ht).trans
    (mul_le_mul_of_nonneg_left (o.contraction _) (Real.exp_pos _).le)

variable [CompleteSpace E]

lemma centered_sa (A : Resolution E) (o : Vacuum.State E) (t : ℝ) :
    IsSelfAdjoint (A.centered o t) := by
  have hp : IsSelfAdjoint o.P := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr o.symmetric
  exact (A.sa (heat_ok le_rfl t)).sub hp

omit [CompleteSpace E] in
lemma centered_mul (hv : A.UniqueVacuum o) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    A.centered o (s+t) = A.centered o s * A.centered o t := by
  have hi : o.P * o.P = o.P := ContinuousLinearMap.ext o.idempotent
  rw [centered,centered,centered,A.semigroup hs ht,sub_mul,mul_sub,mul_sub,
    heat_project hv,project_heat hv,hi,sub_self,sub_zero]

omit [CompleteSpace E] in
lemma centered_sq (hv : A.UniqueVacuum o) (ht : 0 ≤ t) :
    A.centered o t = A.centered o (t/2) ^ 2 := by
  rw [pow_two,← centered_mul hv (div_nonneg ht (by norm_num)) (div_nonneg ht (by norm_num)),add_halves]

/-- Any nonempty open low-energy interval supplies a norm lower bound.
May be applied with b tending to the edge from above. -/
lemma centered_lower (hv : A.UniqueVacuum o) (hne : A.states.Nonempty)
    {b : ℝ} (hb : A.gap < b) (ht : 0 ≤ t) :
    Real.exp (-(b*t)) ≤ ‖A.centered o t‖ := by
  let P := A.projections
  have hw : ∃ w : E, P.cut b w ≠ 0 := by
    by_contra! h
    exact (not_le.mpr hb) ((P.empty hne b).mp (ContinuousLinearMap.ext h))
  obtain ⟨w,hw⟩ := hw
  let u := P.cut b w
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr hw
  have ho : ⟪o.Ω,u⟫_ℂ = 0 := by
    apply (zero_fiber hv).mpr
    filter_upwards [P.apply b w] with x hx he
    exact hx.trans (if_neg fun h => h.1.ne he.symm)
  have he : A.centered o t u = A.U 0 t u := by
    rw [centered,ContinuousLinearMap.sub_apply,o.project,ho,zero_smul,sub_zero]
  let c := Real.exp (-(b*t))
  apply le_of_mul_le_mul_right _ hu
  apply le_trans _ ((A.centered o t).le_opNorm u)
  rw [he]
  apply (abs_le_of_sq_le_sq' _ (norm_nonneg _)).2
  rw [mul_pow,← A.norm u,← A.norm (A.U 0 t u)]
  have hi := integral_smul (μ := A.μ) (c^2) (fun x => ‖A.ψ u x‖^2)
  simp only [smul_eq_mul] at hi
  rw [← hi]
  apply integral_mono_ae ((A.square u).const_mul _) (A.square _)
  filter_upwards [P.apply b w,A.eval _ (heat_ok le_rfl t) u] with x hx h
  rw [U,h,norm_smul,Real.norm_eq_abs,mul_pow]
  by_cases he' : A.energy x ∈ Ioo 0 b
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left (Real.exp_pos _).le _ 2
    have hz : 0 ≤ A.p x 0 := he'.1.le
    rw [heat,max_eq_left ht,max_eq_right hz,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    rw [mul_comm b]
    exact neg_le_neg (mul_le_mul_of_nonneg_left he'.2.le ht)
  · have hz : A.ψ u x = 0 := hx.trans (if_neg he')
    simp [hz]

theorem centered_norm (hv : A.UniqueVacuum o) (hne : A.states.Nonempty) (ht : 0 ≤ t) :
    ‖A.centered o t‖ = Real.exp (-(A.gap*t)) := by
  refine le_antisymm (centered_norm_le hv (fun _ h => A.gap_le h) ht) ?_
  have hc : Continuous (fun b => Real.exp (-(b*t))) := by fun_prop
  exact le_of_tendsto (hc.continuousWithinAt (x := A.gap) (s := Ioi A.gap))
    (eventually_mem_nhdsWithin.mono fun _ h => centered_lower hv hne h ht)

variable [Nontrivial E]

theorem centered_positive (hv : A.UniqueVacuum o) (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.centered o t)) :
    z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ ‖A.centered o t‖ := by
  have hs := A.centered_sa o t
  refine ⟨hs.im_eq_zero_of_mem_spectrum hz,?_,
    (Complex.re_le_abs z).trans (spectrum.norm_le_norm_of_mem hz)⟩
  rw [centered_sq hv ht,spectrum.map_pow] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  change 0 ≤ (w ^ 2).re
  rw [(A.centered_sa o _).mem_spectrum_eq_re hw,← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

set_option maxHeartbeats 600000 in
/-- The operator norm belongs to the ordinary Mathlib spectrum even at
a continuous spectral edge. -/
theorem centered_endpoint (hv : A.UniqueVacuum o) (ht : 0 ≤ t) :
    (↑‖A.centered o t‖ : ℂ) ∈ spectrum ℂ (A.centered o t) := by
  obtain ⟨z,hz,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius (A.centered o t)
  have hs := A.centered_sa o t
  obtain ⟨hi,hp,_⟩ := centered_positive hv ht hz
  rw [hs.spectralRadius_eq_nnnorm] at he
  have hn : ‖z‖ = ‖A.centered o t‖ :=
    congrArg NNReal.toReal (ENNReal.coe_injective he)
  have he' : z = (z.re : ℂ) := Complex.ext rfl hi
  have hl : ‖z‖ = z.re := by
    calc
      _ = ‖(z.re : ℂ)‖ := congrArg (fun w : ℂ => ‖w‖) he'
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  have ha : (↑‖A.centered o t‖ : ℂ) = z := by rw [← hn,hl]; exact he'.symm
  rw [ha]
  exact hz

omit [CompleteSpace E] [Nontrivial E] in
lemma projection_factor (o : Vacuum.State E) (a b : ℂ) :
    (1 + (a-1) • o.P) * (1 + (b-1) • o.P) = 1 + (a*b-1) • o.P := by
  have hi : o.P * o.P = o.P := ContinuousLinearMap.ext o.idempotent
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,hi,smul_smul,
    add_assoc,← add_smul,← add_smul]
  ring_nf

omit [CompleteSpace E] [Nontrivial E] in
lemma projection_unit (o : Vacuum.State E) {a : ℂ} (ha : a ≠ 0) :
    IsUnit (1 + (a-1) • o.P) := by
  rw [isUnit_iff_exists]
  refine ⟨1+(a⁻¹-1) • o.P,?_,?_⟩
  · rw [projection_factor,mul_inv_cancel₀ ha,sub_self,zero_smul,add_zero]
  · rw [projection_factor,inv_mul_cancel₀ ha,sub_self,zero_smul,add_zero]

omit [CompleteSpace E] [Nontrivial E] in
lemma heat_factor (hv : A.UniqueVacuum o) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    algebraMap ℂ (Op E) z - A.U 0 t =
      (algebraMap ℂ (Op E) z - A.centered o t) * (1+((1-z⁻¹)-1) • o.P) := by
  have hi : o.P * o.P = o.P := ContinuousLinearMap.ext o.idempotent
  have he : A.centered o t * o.P = 0 := by rw [centered,sub_mul,heat_project hv,hi,sub_self]
  rw [mul_add,mul_one,sub_mul,mul_smul_comm _ (A.centered o t) o.P,he,smul_zero,sub_zero,
    Algebra.algebraMap_eq_smul_one,mul_smul_comm,smul_mul_assoc,one_mul,smul_smul,
    show ((1-z⁻¹)-1) * z = -1 by rw [sub_right_comm,sub_self,zero_sub,neg_mul,inv_mul_cancel₀ hz],
    neg_smul,one_smul,centered]
  abel

omit [CompleteSpace E] [Nontrivial E] in
lemma heat_spectrum_except (hv : A.UniqueVacuum o) (t : ℝ) {z : ℂ}
    (hz : z ≠ 0) (hu : z ≠ 1) :
    z ∈ spectrum ℂ (A.U 0 t) ↔ z ∈ spectrum ℂ (A.centered o t) := by
  have ha : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp hu))
  have hb := projection_unit o ha
  rw [spectrum.mem_iff,spectrum.mem_iff,heat_factor hv t hz]
  apply not_congr
  refine ⟨fun h => ?_,fun h => h.mul hb⟩
  obtain ⟨y,hy,hy'⟩ := isUnit_iff_exists.mp hb
  have hi := h.mul (show IsUnit y from isUnit_iff_exists.mpr ⟨_,hy',hy⟩)
  rwa [mul_assoc,hy,mul_one] at hi

omit [CompleteSpace E] [Nontrivial E] in
theorem vacuum_mem (hv : A.UniqueVacuum o) (t : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ (A.U 0 t) := by
  have h : A.U 0 t (o.P o.Ω) = o.P o.Ω :=
    congrArg (fun B : Op E => B o.Ω) (heat_project hv t)
  rw [o.fix] at h
  rw [spectrum.mem_iff,map_one,isUnit_iff_exists]
  rintro ⟨R,_,hr⟩
  have he := congrArg (fun B : Op E => B o.Ω) hr
  simp [ContinuousLinearMap.mul_apply,h] at he
  have hne : o.Ω ≠ 0 := norm_ne_zero_iff.mp (by rw [o.unit]; norm_num)
  exact hne he.symm

theorem heat_spectrum_le (hv : A.UniqueVacuum o) (ht : 0 ≤ t)
    (h : ∀ p ∈ A.states, δ ≤ p.1) {z : ℂ} (hz : z ∈ spectrum ℂ (A.U 0 t)) :
    z = 1 ∨ (z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(δ*t))) := by
  by_cases h₁ : z = 1
  · exact Or.inl h₁
  right
  by_cases h₀ : z = 0
  · subst z
    simpa using (Real.exp_pos (-(δ*t))).le
  obtain ⟨ha,hb,hc⟩ := centered_positive hv ht ((heat_spectrum_except hv t h₀ h₁).mp hz)
  exact ⟨ha,hb,hc.trans (centered_norm_le hv h ht)⟩

end Diagonal.Resolution
end
end SpinGap

#print axioms SpinGap.Diagonal.Resolution.centered_norm_le
#print axioms SpinGap.Diagonal.Resolution.centered_norm
#print axioms SpinGap.Diagonal.Resolution.centered_positive
#print axioms SpinGap.Diagonal.Resolution.centered_endpoint
#print axioms SpinGap.Diagonal.Resolution.heat_spectrum_except
#print axioms SpinGap.Diagonal.Resolution.vacuum_mem
#print axioms SpinGap.Diagonal.Resolution.heat_spectrum_le
