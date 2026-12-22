import HeatEdge

/-! Lorentz covariance fills the energy half-line above its lower end.
In particular, no continuity in the invariant mass law is needed. -/
open Filter Set MeasureTheory Topology
open scoped InnerProductSpace
namespace SpinGap.Diagonal.Resolution
open Operator
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {o : Vacuum.State E} {a b t : ℝ}

lemma positive_state (hne : A.states.Nonempty) (hb : A.gap < b) :
    ∃ p ∈ A.states, 0 < p.1 ∧ p.1 < b := by
  by_contra! h
  have ha : A.Absent {z | z.1 < b} := by
    intro u
    filter_upwards [A.supported u] with x hx hp hl
    by_contra hn
    exact (not_lt.mpr (h _ (hx hp hn) hp)) hl
  apply (not_le.mpr hb)
  apply le_csInf (hne.image _)
  rintro _ ⟨p,hp,rfl⟩
  exact le_of_not_gt (A.outside (isOpen_lt continuous_fst continuous_const) ha hp)

/-- The two signs of one boost direction suffice for motion up in energy. -/
theorem all_energies (hboost : A.Boosts) (hne : A.states.Nonempty) (hb : A.gap < b) :
    ∃ q ∈ A.states, q.1 = b := by
  obtain ⟨p,hp,hp',hp''⟩ := positive_state hne hb
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, a^2 = 1 ∧ a*p.2.1 ≤ 0 := by
    rcases le_total p.2.1 0 with h|h
    · exact ⟨1,by norm_num,by simpa⟩
    · exact ⟨-1,by norm_num,by simpa⟩
  let R := b/p.1
  have hr : 0 < R := div_pos (hp'.trans hp'') hp'
  let f := fun x : ℝ => Real.sqrt (1+x^2)*p.1 - x*(a*p.2.1)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h₀ : f 0 ≤ b := by simpa [f] using hp''.le
  have h₁ : b ≤ f R := by
    have he : R ≤ Real.sqrt (1+R^2) := Real.le_sqrt_of_sq_le (by linarith)
    have hf := mul_le_mul_of_nonneg_right he hp'.le
    have hg : R*p.1 = b := div_mul_cancel₀ b hp'.ne'
    dsimp only [f]
    linarith [mul_nonpos_of_nonneg_of_nonpos hr.le ha']
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hr.le hc.continuousOn (show b ∈ Icc (f 0) (f R) from ⟨h₀,h₁⟩)
  obtain ⟨q,hq,he⟩ := hboost p hp 1 zero_lt_one (x*a,0,0)
  refine ⟨q,hq,he.trans (Eq.trans ?_ hx)⟩
  simp [f,Spectrum.sq,Pairing.dot,mul_pow,ha,mul_assoc]
  left
  rw [show x*(a*(x*a)) = x^2 by rw [show x*(a*(x*a)) = x^2 * a^2 by ring,ha,mul_one]]

variable [CompleteSpace E]

/-- A nonzero vector with amplitudes confined to [a,b) and no vacuum term. -/
theorem band (hboost : A.Boosts) (hne : A.states.Nonempty) (ha : A.gap ≤ a) (hb : a < b) :
    ∃ u : E, u ≠ 0 ∧ ∀ᵐ x ∂A.μ, A.ψ u x ≠ 0 →
        0 < A.energy x ∧ a ≤ A.energy x ∧ A.energy x < b := by
  let P := A.projections
  have hw : ∃ w : E, P.cut b w - P.cut a w ≠ 0 := by
    by_contra! h
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    obtain ⟨p,hp,he⟩ := all_energies hboost hne (ha.trans_lt hc)
    have hu : IsOpen {p : Profile.Four | a < p.1 ∧ p.1 < b} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    apply A.outside hu _ hp (by simpa [he] using And.intro hc hc')
    intro w
    filter_upwards [P.apply b w,P.apply a w] with x hx hy hz hs
    have hi : A.energy x ∈ Ioo 0 b := ⟨hz,hs.2⟩
    have hn : A.energy x ∉ Ioo 0 a := fun hh => (not_lt.mpr hs.1.le) hh.2
    rw [sub_eq_zero.mp (h w),hy,if_neg hn,if_pos hi] at hx
    exact hx.symm
  obtain ⟨w,hw⟩ := hw
  refine ⟨_,hw,?_⟩
  filter_upwards [A.sub (P.cut b w) (P.cut a w),P.apply b w,P.apply a w] with x hs hx hy hn
  rw [hs,hx,hy] at hn
  by_cases hl : A.energy x ∈ Ioo 0 a
  · have hu : A.energy x ∈ Ioo 0 b := ⟨hl.1,hl.2.trans hb⟩
    exact (hn (by rw [if_pos hl,if_pos hu,sub_self])).elim
  by_cases hu : A.energy x ∈ Ioo 0 b
  · exact ⟨hu.1,le_of_not_gt fun h => hl ⟨hu.1,h⟩,hu.2⟩
  exact (hn (by rw [if_neg hu,if_neg hl,sub_self])).elim


/-- A continuous scalar multiplier vanishing at any energy above the
edge cannot have a bounded right inverse, even on the vacuum complement. -/
theorem no_inverse (hv : A.UniqueVacuum o) (hboost : A.Boosts)
    (hne : A.states.Nonempty) (ha : A.gap ≤ a) {g : ℝ → ℂ}
    (hc : ContinuousAt g a) (hg : g a = 0) (R : Op E)
    (h : ∀ u : E, ⟪o.Ω,u⟫_ℂ = 0 → ∀ᵐ x ∂A.μ, 0 < A.energy x →
        g (A.energy x) * A.ψ (R u) x = A.ψ u x) : False := by
  let ε := (‖R‖+1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r,hr,hg'⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨u,hu,hs⟩ := band hboost hne ha (show a < a+r by linarith)
  have ho : ⟪o.Ω,u⟫_ℂ = 0 := by
    apply (zero_fiber hv).mpr
    filter_upwards [hs] with x hx he
    by_contra hn
    exact (hx hn).1.ne he.symm
  have hb : ‖u‖ ≤ ε * ‖R u‖ := by
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    rw [mul_pow,← A.norm (R u),← A.norm u]
    have hi := integral_smul (μ := A.μ) (ε^2) (fun x => ‖A.ψ (R u) x‖^2)
    simp only [smul_eq_mul] at hi
    rw [← hi]
    apply integral_mono_ae (A.square u) ((A.square _).const_mul _)
    filter_upwards [hs,h u ho] with x hx he
    by_cases hz : A.ψ u x = 0
    · rw [hz,norm_zero]
      simp
      positivity
    obtain ⟨he₀,he₁,he₂⟩ := hx hz
    have hb' : dist (A.energy x) a < r := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he₁)]
      linarith
    have hl := hg' hb'
    rw [hg,dist_zero_right] at hl
    rw [← he he₀,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left (norm_nonneg _) hl.le _) (sq_nonneg _)
  have hl : ε * ‖R‖ < 1 := by
    rw [mul_comm,show ε = (‖R‖+1)⁻¹ from rfl,← div_eq_mul_inv]
    exact (div_lt_one (by positivity : 0 < ‖R‖+1)).mpr (by linarith)
  have hh := hb.trans (mul_le_mul_of_nonneg_left (R.le_opNorm u) hε.le)
  rw [← mul_assoc] at hh
  exact (not_lt.mpr hh) (by simpa using mul_lt_mul_of_pos_right hl (norm_pos_iff.mpr hu))

/-- The full unbounded Hamiltonian energy spectrum off the vacuum. -/
theorem reduced_ray (hv : A.UniqueVacuum o) (hboost : A.Boosts)
    (hne : A.states.Nonempty) :
    reducedSpectrum A.H o = {z : ℂ | z.im = 0 ∧ A.gap ≤ z.re} := by
  ext z
  refine ⟨real_spectrum hv (fun _ h => A.gap_le h),?_⟩
  rintro ⟨hi,hg⟩ ⟨R,hR⟩
  have he : (z.re : ℂ) = z := Complex.ext rfl hi.symm
  apply no_inverse hv hboost hne hg (g := fun e => (e : ℂ) - z)
    ((Complex.continuous_ofReal.sub continuous_const).continuousAt) (sub_eq_zero.mpr he) R
  intro u hu
  have hh := ((hR u hu (R u)).mpr rfl).2
  exact ((A.equation _ _ _).mp hh).mono fun _ h _ => h

theorem heat_value_mem (hv : A.UniqueVacuum o) (hboost : A.Boosts)
    (hne : A.states.Nonempty) (ha : A.gap ≤ a) (ht : 0 ≤ t) :
    (Real.exp (-(a*t)) : ℂ) ∈ spectrum ℂ (A.U 0 t) := by
  let z : ℂ := Real.exp (-(a*t))
  rw [spectrum.mem_iff,isUnit_iff_exists]
  rintro ⟨R,hr,_⟩
  let g : ℝ → ℂ := fun e => z - (Real.exp (-(e*t)) : ℂ)
  have hc : Continuous g := by dsimp [g]; fun_prop
  apply no_inverse hv hboost hne ha hc.continuousAt (show g a = 0 from sub_self _) R
  intro u _
  have he : z • R u - A.U 0 t (R u) = u := by
    have hh := congrArg (fun B : Op E => B u) hr
    simpa only [Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply] using hh
  filter_upwards [A.sub (z • R u) (A.U 0 t (R u)),A.complex_scale z (R u),
    A.eval _ (heat_ok le_rfl t) (R u)] with x hx hy hz hp
  rw [he,hy,smul_eq_mul,U,hz,Complex.real_smul,heat,max_eq_left ht,
      max_eq_right (show 0 ≤ A.p x 0 from hp.le),mul_comm t] at hx
  dsimp only [g]
  rw [sub_mul]
  exact hx.symm


/-- Positive exponential images exhaust the whole interval up to closure. -/
lemma heat_interval {S : Set ℂ} (hc : IsClosed S) (ht : 0 < t)
    (h : ∀ b : ℝ, a < b → (Real.exp (-(b*t)) : ℂ) ∈ S)
    {z : ℂ} (hz : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(a*t))) : z ∈ S := by
  have he : (z.re : ℂ) = z := Complex.ext rfl hz.1.symm
  rcases hz.2.1.eq_or_lt with h₀|h₀
  · have hf : Tendsto (fun b => Real.exp (-(b*t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ht)
    rw [← he,← h₀]
    exact hc.mem_of_tendsto hf.ofReal ((eventually_gt_atTop a).mono h)
  let b := -Real.log z.re / t
  have hb : a ≤ b := by
    apply (le_div_iff₀ ht).mpr
    linarith [(Real.log_le_iff_le_exp h₀).mpr hz.2.2]
  have hh : Real.exp (-(b*t)) = z.re := by
    dsimp only [b]
    rw [div_mul_cancel₀ _ ht.ne',neg_neg,Real.exp_log h₀]
  have hf : Continuous (fun u : ℝ => Real.exp (-(u*t))) := by fun_prop
  rw [← he,← hh]
  exact hc.mem_of_tendsto (hf.continuousWithinAt (x := b) (s := Ioi b)).ofReal
    (eventually_mem_nhdsWithin.mono fun c h' => h c (hb.trans_lt h'))

variable [Nontrivial E]

/-- Exact Mathlib spectrum of the heat operator with its vacuum removed. -/
theorem centered_interval (hv : A.UniqueVacuum o) (hboost : A.Boosts)
    (hne : A.states.Nonempty) (ht : 0 < t) :
    spectrum ℂ (A.centered o t) =
      {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(A.gap*t))} := by
  ext z
  constructor
  · intro hz
    exact (centered_norm hv hne ht.le) ▸ centered_positive hv ht.le hz
  · apply heat_interval (spectrum.isClosed _) ht
    intro b hb
    have hp := (A.gap_nonneg hne).trans_lt hb
    have h₀ : (Real.exp (-(b*t)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have h₁ : (Real.exp (-(b*t)) : ℂ) ≠ 1 :=
      mt Complex.ofReal_eq_one.mp (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hp ht))).ne
    exact (heat_spectrum_except hv t h₀ h₁).mp (heat_value_mem hv hboost hne hb.le ht.le)

/-- Exact Mathlib spectrum of the full heat operator, including the vacuum. -/
theorem heat_interval_full (hv : A.UniqueVacuum o) (hboost : A.Boosts)
    (hne : A.states.Nonempty) (ht : 0 < t) :
    spectrum ℂ (A.U 0 t) =
      insert 1 {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ Real.exp (-(A.gap*t))} := by
  ext z
  refine ⟨heat_spectrum_le hv ht.le (fun _ h => A.gap_le h),?_⟩
  rintro (rfl | h)
  · exact vacuum_mem hv t
  · exact heat_interval (spectrum.isClosed _) ht
      (fun _ hb => heat_value_mem hv hboost hne hb.le ht.le) h

end
end SpinGap.Diagonal.Resolution

#print axioms SpinGap.Diagonal.Resolution.all_energies
#print axioms SpinGap.Diagonal.Resolution.band
#print axioms SpinGap.Diagonal.Resolution.no_inverse
#print axioms SpinGap.Diagonal.Resolution.reduced_ray
#print axioms SpinGap.Diagonal.Resolution.heat_value_mem
#print axioms SpinGap.Diagonal.Resolution.centered_interval
#print axioms SpinGap.Diagonal.Resolution.heat_interval_full
