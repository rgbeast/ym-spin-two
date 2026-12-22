import Windows

/-! From covariance of vector laws and uniqueness of the translation
invariant vector to covariance of the reduced joint support and the
zero-energy projection. There is no assumption about an isolated zero. -/
namespace SpinGap.Diagonal.Resolution
open MeasureTheory Set Topology Filter Profile Polarization
open scoped Classical InnerProductSpace ENNReal
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A : Resolution E)

/-- Vector law with the invariant point deleted. -/
def positiveLaw (u : E) (V : Set Four) : ℝ≥0∞ :=
  A.weighted u ({x | 0 < A.energy x} ∩ A.momentum ⁻¹' V)

lemma absent_iff_law {V : Set Four} (hV : MeasurableSet V) :
    A.Absent V ↔ ∀ u : E, A.positiveLaw u V = 0 := by
  have hm : Measurable A.momentum :=
    (A.momentum_meas 0).prod_mk ((A.momentum_meas 1).neg.prod_mk
      ((A.momentum_meas 2).neg.prod_mk (A.momentum_meas 3).neg))
  have hs : MeasurableSet ({x | 0 < A.energy x} ∩ A.momentum ⁻¹' V) :=
    (measurableSet_lt measurable_const (A.momentum_meas 0)).inter (hm hV)
  have iff_zero {a : ℝ} (ha : 0 ≤ a) : a ≤ 0 ↔ a = 0 :=
    ⟨fun h => le_antisymm h ha,fun h => h.le⟩
  apply forall_congr'
  intro u
  have hd : AEMeasurable (A.density u) A.μ := (A.square u).aemeasurable.ennreal_ofReal
  rw [positiveLaw,weighted,withDensity_apply _ hs,setLIntegral_eq_zero_iff' hs hd.restrict]
  simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,and_imp,density,ENNReal.ofReal_eq_zero,
    iff_zero (sq_nonneg _),sq_eq_zero_iff,norm_eq_zero]

/-- The scalar-valued spectral covariance relation on open momentum sets.
We only use the time component of the boost explicitly. -/
def LawCovariance : Prop := ∀ r : ℝ, 0 < r → ∀ b : Space3, ∃ L : Four → Four,
    Continuous L ∧
    (∀ p, (L p).1 = (Real.sqrt (r^2 + Spectrum.sq b) * p.1 - Pairing.dot b p.2) / r) ∧
    ∀ u : E, ∃ v : E, ∀ V : Set Four, IsOpen V → A.positiveLaw u (L ⁻¹' V) = A.positiveLaw v V

variable {A}
theorem LawCovariance.boosts (h : A.LawCovariance) : A.Boosts := by
  intro p hp r hr b
  obtain ⟨L,hl,he,hc⟩ := h r hr b
  refine ⟨L p,?_,he p⟩
  intro hn
  obtain ⟨⟨V,hV,ha⟩,hmem⟩ := mem_iUnion.mp hn
  have ho := hV.preimage hl
  apply A.outside ho _ hp hmem
  apply (A.absent_iff_law ho.measurableSet).mpr
  intro u
  obtain ⟨v,hv⟩ := hc u
  rw [hv V hV]
  exact (A.absent_iff_law hV.measurableSet).mp ha v

variable (A)
/-- Translation invariance in the diagonal representation. -/
def Invariant (u : E) : Prop := ∀ q : Four, ∀ᵐ x ∂A.μ,
    Complex.exp (↑(q.1 * A.energy x - Pairing.dot q.2 (A.momentum x).2) * Complex.I) *
      A.ψ u x = A.ψ u x

def SimpleVacuum (o : Vacuum.State E) : Prop :=
  A.Invariant o.Ω ∧ ∀ v : E, A.Invariant v → o.P v = v

lemma origin_of_zero {p : Momentum} {t : Tensor} (hp : Physical p t) (hz : p 0 = 0) :
    p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 := by
  have h := hp.cone
  rw [mass2_eq,hz] at h
  refine ⟨?_,?_,?_⟩
  all_goals apply sq_eq_zero_iff.mp
  all_goals nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]

/-- Countably many real time translations detect every nonzero energy. -/
theorem invariant_iff (u : E) :
    A.Invariant u ↔ ∀ᵐ x ∂A.μ, A.energy x ≠ 0 → A.ψ u x = 0 := by
  constructor
  · intro h
    have ht := ae_all_iff.mpr (fun n : ℕ => h ((n : ℝ)⁻¹,0))
    filter_upwards [ht,A.physical] with x hx hp he
    have he' : 0 < A.energy x := lt_of_le_of_ne hp.future (Ne.symm he)
    obtain ⟨n,hn⟩ := exists_nat_gt (A.energy x)
    have hn' : 0 < (n:ℝ) := he'.trans hn
    have hi := hx n
    simp only [Pairing.dot,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,sub_zero,inv_mul_eq_div] at hi
    by_contra hv
    have hc : Complex.exp (↑(A.energy x / n) * Complex.I) = 1 :=
      mul_right_cancel₀ hv (hi.trans (one_mul _).symm)
    have hp' := Real.sin_pos_of_pos_of_lt_pi (div_pos he' hn')
      (((div_lt_one hn').mpr hn).trans_le (by linarith [Real.two_le_pi]))
    apply hp'.ne'
    simpa only [Complex.exp_ofReal_mul_I_im,Complex.one_im] using congrArg Complex.im hc
  · intro h q
    filter_upwards [h,A.physical] with x hx hp
    by_cases he : A.energy x = 0
    · obtain ⟨h₁,h₂,h₃⟩ := origin_of_zero hp he
      simp [momentum,Pairing.dot,h₁,h₂,h₃,he]
    · simp [hx he]

variable [CompleteSpace E]
/-- The spectral atom at zero as a strong limit of triangular multipliers. -/
theorem zero_cut :
    ∃ L : Operator.Op E, ∀ u, ∀ᵐ x ∂A.μ,
      A.ψ (L u) x = if A.energy x = 0 then A.ψ u x else 0 := by
  let f := fun (n : ℕ) (e : ℝ) => max 0 (1-(n:ℝ)*|e|)
  let g := fun e : ℝ => if e = 0 then (1:ℝ) else 0
  have hc (n) : Continuous (f n) := by dsimp [f]; fun_prop
  have hb (n e) : |f n e| ≤ 1 := by
    dsimp only [f]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have hl (e) : Tendsto (fun n => f n e) atTop (𝓝 (g e)) := by
    by_cases he : e = 0
    · simp [f,g,he]
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/|e|))] with n hn
    simp only [f,g,if_neg he]
    exact (max_eq_left (sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr he)).mp hn))).symm
  obtain ⟨L,hL⟩ := A.realize_limit hc hb hl
  refine ⟨L,fun u => ?_⟩
  filter_upwards [hL u] with x hx
  rw [hx]
  dsimp only [g]
  split_ifs <;> simp

variable {A} {o : Vacuum.State E}
theorem SimpleVacuum.unique (h : A.SimpleVacuum o) : A.UniqueVacuum o := by
  obtain ⟨L,hL⟩ := A.zero_cut
  intro u
  have hi : A.Invariant (L u) := by
    apply (A.invariant_iff _).mpr
    filter_upwards [hL u] with x hx he
    rw [hx,if_neg he]
  have hP : o.P (L u) = o.P u := by
    rw [o.project,o.project,A.pair,A.pair o.Ω u]
    congr 1
    apply integral_congr_ae
    filter_upwards [hL u,(A.invariant_iff _).mp h.1] with x hx hv
    rw [hx]
    split_ifs with he
    · rfl
    · simp [hv he]
  rw [← hP,h.2 _ hi]
  exact hL u

end
end SpinGap.Diagonal.Resolution
#print axioms SpinGap.Diagonal.Resolution.absent_iff_law
#print axioms SpinGap.Diagonal.Resolution.LawCovariance.boosts
#print axioms SpinGap.Diagonal.Resolution.invariant_iff
#print axioms SpinGap.Diagonal.Resolution.zero_cut
#print axioms SpinGap.Diagonal.Resolution.SimpleVacuum.unique
