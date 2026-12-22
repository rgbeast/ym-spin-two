import Hamiltonian

/-! The spectrum on the vacuum complement is defined by the usual
bounded inverse criterion for a partially defined linear operator.
The last section identifies the generator of the heat semigroup. -/
open Filter Set MeasureTheory Topology
open scoped InnerProductSpace
namespace SpinGap
open Diagonal Operator
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The restriction of R to the vacuum complement is the two-sided
inverse of H - z on that subspace. An extension to the full space
is immaterial, as every reduced inverse extends by zero on the vacuum. -/
def ReducedInverse (H : E →ₗ.[ℂ] E) (o : Vacuum.State E) (z : ℂ) (R : Op E) : Prop :=
  ∀ v : E, ⟪o.Ω,v⟫_ℂ = 0 → ∀ u : E,
    (⟪o.Ω,u⟫_ℂ = 0 ∧ (u,v + z • u) ∈ H.graph) ↔ u = R v

def reducedSpectrum (H : E →ₗ.[ℂ] E) (o : Vacuum.State E) : Set ℂ :=
  {z | ¬ ∃ R : Op E, ReducedInverse H o z R}

namespace Diagonal.Resolution
variable {A : Resolution E} {o : Vacuum.State E} {δ c : ℝ} {z : ℂ}

def recip (δ : ℝ) (z : ℂ) (e : ℝ) := (↑(max δ e) - z)⁻¹

def separated (δ : ℝ) (z : ℂ) (c : ℝ) : Prop := ∀ e : ℝ, δ ≤ e → c ≤ ‖(e : ℂ) - z‖

lemma sep_left (δ : ℝ) (z : ℂ) : separated δ z (δ-z.re) := by
  intro e he
  apply le_trans _ (Complex.re_le_abs ((e:ℂ) - z))
  simp only [Complex.sub_re,Complex.ofReal_re]
  linarith

lemma sep_axis (δ : ℝ) (z : ℂ) : separated δ z |z.im| := by
  intro e _
  apply le_trans _ (Complex.abs_im_le_abs ((e:ℂ) - z))
  simp

lemma sep_nonzero (hc : 0 < c) (hs : separated δ z c) {e : ℝ} (he : δ ≤ e) :
    (e:ℂ)-z ≠ 0 := norm_pos_iff.mp (hc.trans_le (hs e he))

lemma recip_cont (hc : 0 < c) (hs : separated δ z c) : Continuous (recip δ z) :=
  Continuous.inv₀ (by fun_prop) fun e => sep_nonzero hc hs (le_max_left δ e)

lemma recip_cap (hc : 0 < c) (hs : separated δ z c) (e : ℝ) : ‖recip δ z e‖ ≤ c⁻¹ := by
  rw [recip,norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hc (hs _ (le_max_left δ e))

lemma high_orth (hv : A.UniqueVacuum o) (hd : ∀ p ∈ A.states, δ ≤ p.1)
    {u : E} (hu : ⟪o.Ω,u⟫_ℂ = 0) :
    ∀ᵐ x ∂A.μ, A.ψ u x ≠ 0 → δ ≤ A.energy x := by
  filter_upwards [vacuum_orthogonal hv hu,A.supported u] with x hx hy hn
  exact hd _ (hy (hx hn) hn)

/-- Complex reduced resolvent, with a quantitative norm bound. -/
theorem inverse_of_separated (hv : A.UniqueVacuum o) (hd : ∀ p ∈ A.states, δ ≤ p.1)
    (hc : 0 < c) (hs : separated δ z c) :
    ∃ R : Op E, ReducedInverse A.H o z R ∧ ‖R‖ ≤ c⁻¹ := by
  let f := recip δ z
  have hcont := recip_cont hc hs
  have hcap := recip_cap hc hs
  refine ⟨A.multC f,?_,A.multC_norm hcont (inv_nonneg.mpr hc.le) hcap⟩
  intro v hvo u
  have he := A.multC_eval hcont hcap v
  rw [A.equation]
  constructor
  · rintro ⟨hu,h⟩
    apply A.unique
    filter_upwards [he,h,high_orth hv hd hu] with x hx hy hz
    rw [hx,← hy]
    by_cases hn : A.ψ u x = 0
    · simp [hn]
    rw [recip,max_eq_right (hz hn),inv_mul_cancel_left₀ (sep_nonzero hc hs (hz hn))]
  · rintro rfl
    constructor
    · apply (zero_fiber hv).mpr
      filter_upwards [he,(zero_fiber hv).mp hvo] with x hx hy hz
      rw [hx,hy hz,mul_zero]
    filter_upwards [he,high_orth hv hd hvo] with x hx hz
    rw [hx]
    by_cases hn : A.ψ v x = 0
    · simp [hn]
    rw [recip,max_eq_right (hz hn),mul_inv_cancel_left₀ (sep_nonzero hc hs (hz hn))]

theorem real_spectrum (hv : A.UniqueVacuum o) (hd : ∀ p ∈ A.states, δ ≤ p.1)
    {z : ℂ} (hz : z ∈ reducedSpectrum A.H o) : z.im = 0 ∧ δ ≤ z.re := by
  constructor
  · by_contra h
    obtain ⟨R,hR,_⟩ := inverse_of_separated hv hd (abs_pos.mpr h) (sep_axis _ z)
    exact hz ⟨R,hR⟩
  · by_contra! h
    obtain ⟨R,hR,_⟩ := inverse_of_separated hv hd (sub_pos.mpr h) (sep_left _ z)
    exact hz ⟨R,hR⟩

variable [CompleteSpace E]

/-- Nonzero vectors in arbitrarily thin energy windows are approximate
eigenvectors. The residual estimate is relative to the vector norm. -/
theorem approximate (hv : A.UniqueVacuum o) (hne : A.states.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : E, u ≠ 0 ∧ ⟪o.Ω,u⟫_ℂ = 0 ∧ ⟪o.Ω,v⟫_ℂ = 0 ∧
      (u,v + (A.gap : ℂ) • u) ∈ A.H.graph ∧ ‖v‖ ≤ ε * ‖u‖ := by
  let P := A.projections
  let b := A.gap + ε
  have hw : ∃ w : E, P.cut b w ≠ 0 := by
    by_contra! h
    have hc : P.cut b = 0 := ContinuousLinearMap.ext h
    have he := (P.empty hne b).mp hc
    dsimp only [b] at he
    linarith
  obtain ⟨w,hw⟩ := hw
  let u := P.cut b w
  have hu : ∀ᵐ x ∂A.μ, A.ψ u x ≠ 0 → A.gap ≤ A.energy x ∧ A.energy x < b := by
    filter_upwards [P.apply b w,A.supported u] with x hx hs hn
    have hi : A.energy x ∈ Ioo 0 b := by
      by_contra he
      exact hn (hx.trans (if_neg he))
    exact ⟨A.gap_le (hs hi.1 hn),hi.2⟩
  have ho : ∀ᵐ x ∂A.μ, A.energy x = 0 → A.ψ u x = 0 := by
    filter_upwards [P.apply b w] with x hx he
    exact hx.trans (if_neg fun h => h.1.ne he.symm)
  let f := fun e => min ε (max 0 (e - A.gap))
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have hb (e) : |f e| ≤ ε := by
    rw [abs_of_nonneg (show 0 ≤ f e from le_min hε.le (le_max_left _ _))]
    exact min_le_left _ _
  have he := A.eval f ⟨hc,ε,hb⟩ u
  refine ⟨u,A.mult f u,hw,(zero_fiber hv).mpr ho,(zero_fiber hv).mpr ?_,(A.equation _ _ _).mpr ?_,?_⟩
  · filter_upwards [he,ho] with x hx hz h
    rw [hx,hz h,smul_zero]
  · filter_upwards [he,hu] with x hx hy
    change (↑(A.energy x) - (A.gap : ℂ)) * _ = _
    rw [hx,Complex.real_smul]
    by_cases hn : A.ψ u x = 0
    · simp [hn]
    obtain ⟨h₁,h₂⟩ := hy hn
    have hi : f (A.p x 0) = A.energy x - A.gap := by
      change min ε (max 0 (A.energy x - A.gap)) = _
      rw [max_eq_right (sub_nonneg.mpr h₁),min_eq_right]
      dsimp only [b] at h₂
      linarith
    rw [hi,Complex.ofReal_sub]
  · exact ((A.mult f).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (A.op_bound hc hε.le hb) (norm_nonneg _))

theorem bottom_mem (hv : A.UniqueVacuum o) (hne : A.states.Nonempty) :
    (A.gap : ℂ) ∈ reducedSpectrum A.H o := by
  rintro ⟨R,hR⟩
  let ε := (‖R‖+1)⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨u,v,hu,huo,hvo,hg,hb⟩ := approximate hv hne hε
  have ht : ‖R‖ * ε < 1 := by
    rw [show ε = (‖R‖+1)⁻¹ from rfl,← div_eq_mul_inv]
    exact (div_lt_one (by positivity : 0 < ‖R‖+1)).mpr (by linarith)
  have hl : ‖u‖ ≤ ‖R‖ * ε * ‖u‖ := by
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (norm_nonneg R))
    rw [(hR v hvo u).mp ⟨huo,hg⟩]
    exact R.le_opNorm v
  exact (not_lt.mpr hl) (by simpa using mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hu))

theorem spectrum_bottom (hv : A.UniqueVacuum o) (hne : A.states.Nonempty) :
    IsLeast (Complex.re '' reducedSpectrum A.H o) A.gap := by
  refine ⟨⟨(A.gap:ℂ),bottom_mem hv hne,Complex.ofReal_re _⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (real_spectrum hv (fun _ => A.gap_le) hz).2

end Diagonal.Resolution
end
end SpinGap

#print axioms SpinGap.Diagonal.Resolution.inverse_of_separated
#print axioms SpinGap.Diagonal.Resolution.real_spectrum
#print axioms SpinGap.Diagonal.Resolution.approximate
#print axioms SpinGap.Diagonal.Resolution.bottom_mem
#print axioms SpinGap.Diagonal.Resolution.spectrum_bottom

namespace SpinGap.Diagonal.Resolution
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Resolution E)

lemma semigroup {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    A.U 0 (s+t) = A.U 0 s * A.U 0 t := by
  ext u
  apply A.unique
  filter_upwards [A.eval _ (heat_ok le_rfl (s+t)) u,A.eval _ (heat_ok le_rfl s) (A.U 0 t u),
    A.eval _ (heat_ok le_rfl t) u] with x hx hy hz
  rw [ContinuousLinearMap.mul_apply]
  change A.ψ (A.mult _ u) _ = A.ψ (A.mult _ (A.U 0 t u)) _
  rw [hx,hy,U,hz,smul_smul,heat,heat,heat,max_eq_left hs,max_eq_left ht,
    max_eq_left (add_nonneg hs ht),add_mul,neg_add,Real.exp_add]

lemma commute_B (u : E) (t : ℝ) : A.B (A.U 0 t u) = A.U 0 t (A.B u) := by
  apply A.unique
  filter_upwards [A.shift (A.U 0 t u),A.shift u,A.eval _ (heat_ok le_rfl t) u,
    A.eval _ (heat_ok le_rfl t) (A.B u)] with x hx hy hz ht
  rw [hx,U,hz,ht,hy,smul_comm]

def diffquot (r e : ℝ) :=
  if 0 < e then slope (fun t => Real.exp (-(t*e))) 0 r / e + 1 else 0

lemma quotient_zero (e : ℝ) : Tendsto (fun r => diffquot r e) (𝓝[>] 0) (𝓝 0) := by
  by_cases he : 0 < e
  · have h := (((hasDerivAt_id' (0:ℝ)).mul_const e).neg.exp).hasDerivWithinAt
      (s := Ici 0)
    rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left] at h
    have h' := (h.div_const e).add_const 1
    simpa [diffquot,he,neg_div,div_self he.ne'] using h'
  simp [diffquot,he]

lemma quotient_bound {r : ℝ} (hr : 0 < r) (e : ℝ) : |diffquot r e| ≤ 2 := by
  by_cases he : 0 < e
  · rw [diffquot,if_pos he,slope_def_field]
    simp only [sub_zero,zero_mul,neg_zero,Real.exp_zero]
    rw [div_div]
    have h₁ := Real.add_one_le_exp (-(r * e))
    have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hr he).le)
    have hl : -1 ≤ (Real.exp (-(r*e)) - 1)/(r*e) :=
      (le_div_iff₀ (mul_pos hr he)).mpr (by linarith)
    have hu : (Real.exp (-(r*e)) - 1)/(r*e) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hr he).le
    rw [abs_le]
    constructor <;> linarith
  simp [diffquot,he]

lemma quotient_eq {r e : ℝ} (hr : 0 < r) (he : 0 ≤ e) :
    r⁻¹ * (heat 0 r e - 1) - (-1) * e = diffquot r e * e := by
  rcases he.eq_or_lt with rfl|he
  · simp [heat]
  rw [heat,max_eq_left hr.le,max_eq_right he.le,diffquot,if_pos he,slope_def_field]
  simp only [zero_mul,neg_zero,Real.exp_zero,sub_zero]
  field_simp
  ring

theorem generator_forward {u v : E} (h : (u,v) ∈ A.H.graph) :
    HasDerivWithinAt (fun t => A.U 0 t u) (-v) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply A.strong_zero v _ diffquot _ quotient_zero
  · filter_upwards [self_mem_nhdsWithin] with r hr e using quotient_bound hr e
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [slope_def_module,sub_zero,A.init le_rfl,ContinuousLinearMap.one_apply,
      ← neg_one_smul ℝ v]
    filter_upwards [A.sub (r⁻¹ • (A.U 0 r u - u)) ((-1:ℝ) • v),A.scale r⁻¹ (A.U 0 r u - u),
      A.sub (A.U 0 r u) u,A.eval _ (heat_ok le_rfl r) u,A.scale (-1) v,
      (A.acts _ _).mp h,A.physical] with x hx h₁ h₂ h₃ h₄ hv hp
    rw [hx,h₁,h₂,U,h₃,h₄,hv]
    have he := quotient_eq (r := r) hr hp.future
    simp only [energy,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one]
    have h' := congrArg (fun a : ℝ => (↑a:ℂ) * A.ψ u x) he
    push_cast at h' ⊢
    linear_combination h'

/-- The self-adjoint operator above is exactly the negative right
generator of the original heat semigroup, including equality of domains. -/
theorem generator_iff (u v : E) : (u,v) ∈ A.H.graph ↔
    HasDerivWithinAt (fun t => A.U 0 t u) (-v) (Ici 0) 0 := by
  refine ⟨A.generator_forward,?_⟩
  intro h
  have h₁ := A.generator_forward (A.B_mem u)
  have h₂ : HasDerivWithinAt (fun t => A.U 0 t (A.B u)) (-(A.B v)) (Ici 0) 0 := by
    have he := (A.B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h
    change HasDerivWithinAt (fun t => A.B (A.U 0 t u)) (A.B (-v)) (Ici 0) 0 at he
    simpa only [map_neg,A.commute_B] using he
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left] at h₁ h₂
  have ht := neg_injective (tendsto_nhds_unique h₁ h₂)
  rw [A.graph_iff,map_add,← ht,add_sub_cancel]

end
end SpinGap.Diagonal.Resolution

#print axioms SpinGap.Diagonal.Resolution.semigroup
#print axioms SpinGap.Diagonal.Resolution.generator_iff
