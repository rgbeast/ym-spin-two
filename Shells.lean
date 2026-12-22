import Energy
import Total

/-! The joint spectrum on the positive-energy subspace is the closed support
after the zero-energy fiber is deleted. Its closure can still contain zero. -/
namespace SpinGap.Diagonal.Resolution
open MeasureTheory Set Topology Filter Profile Operator
open scoped Classical InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Resolution E)

/-- A Borel energy window, as supplied by the spectral theorem. -/
structure Projections (A : Resolution E) where
  cut : ℝ → Op E
  apply : ∀ b u, ∀ᵐ x ∂A.μ,
    A.ψ (cut b u) x = if A.energy x ∈ Ioo 0 b then A.ψ u x else 0

/-- The polarization labels are covariant, so the physical spatial momentum has the opposite sign. -/
def momentum (x : A.X) : Four := (A.energy x,-A.p x 1,-A.p x 2,-A.p x 3)

def Absent (V : Set Four) : Prop :=
  ∀ u, ∀ᵐ x ∂A.μ, 0 < A.energy x → A.momentum x ∈ V → A.ψ u x = 0

def states : Set Four :=
  (⋃ V : {V : Set Four // IsOpen V ∧ A.Absent V}, V.val)ᶜ

def gap : ℝ := sInf (Prod.fst '' A.states)

lemma closed : IsClosed A.states := (isOpen_iUnion fun V => V.property.1).isClosed_compl

lemma supported (u : E) :
    ∀ᵐ x ∂A.μ, 0 < A.energy x → A.ψ u x ≠ 0 → A.momentum x ∈ A.states := by
  let I := {V : Set Four // IsOpen V ∧ A.Absent V}
  obtain ⟨B,hB,h⟩ := TopologicalSpace.isOpen_iUnion_countable (fun V : I => V.val)
    (fun V => V.property.1)
  have he : ∀ᵐ x ∂A.μ, ∀ V ∈ B, 0 < A.energy x →
      A.momentum x ∈ V.val → A.ψ u x = 0 := (ae_ball_iff hB).mpr fun V _ => V.property.2 u
  filter_upwards [he] with x hx hp hn
  rw [states,← h]
  intro hmem
  obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.mp hmem
  exact hn (hx V hV hp hxV)

lemma outside {V : Set Four} (ho : IsOpen V) (ha : A.Absent V) {p : Four}
    (hp : p ∈ A.states) : p ∉ V :=
  fun h => hp (mem_iUnion.mpr ⟨⟨V,ho,ha⟩,h⟩)

lemma lower {p : Four} (hp : p ∈ A.states) : 0 ≤ p.1 := by
  by_contra! h
  apply A.outside (V := {z | z.1 < 0}) (isOpen_lt continuous_fst continuous_const) _ hp h
  intro u
  filter_upwards with x hx hh
  exact ((not_lt.mpr hx.le) (show A.energy x < 0 from hh)).elim

lemma gap_nonneg (hne : A.states.Nonempty) : 0 ≤ A.gap :=
  le_csInf (hne.image _) (forall_mem_image.mpr fun _ h => A.lower h)

lemma gap_le {p : Four} (hp : p ∈ A.states) : A.gap ≤ p.1 :=
  csInf_le ⟨0,forall_mem_image.mpr fun _ h => A.lower h⟩ (mem_image_of_mem _ hp)

/-- Covariance only needs to supply the energy component of each boost. -/
def Boosts : Prop := ∀ p ∈ A.states, ∀ r : ℝ, 0 < r → ∀ u : Space3,
    ∃ q ∈ A.states, q.1 = (Real.sqrt (r^2 + Spectrum.sq u) * p.1 - Pairing.dot u p.2) / r

def sector (h : A.Boosts) : Spectrum.Sector A.gap :=
  ⟨A.states,fun _ => A.gap_le,h⟩

lemma zero_ae : ∀ᵐ x ∂A.μ, A.ψ (0:E) x = 0 := by
  filter_upwards [A.sub 0 0] with x hx
  simpa using hx

variable {A}

lemma Projections.zero_iff (P : Projections A) (b : ℝ) :
    P.cut b = 0 ↔ A.Absent {z | z.1 < b} := by
  constructor
  · intro hz u
    filter_upwards [P.apply b u,A.zero_ae] with x hx he hi hb
    have h : A.energy x ∈ Ioo 0 b := ⟨hi,hb⟩
    rw [hz,ContinuousLinearMap.zero_apply,he,if_pos h] at hx
    exact hx.symm
  · intro h
    ext u
    apply A.unique
    filter_upwards [P.apply b u,A.zero_ae,h u] with x hx he hh
    rw [ContinuousLinearMap.zero_apply,he,hx]
    split_ifs with hmem
    · exact hh hmem.1 hmem.2
    · rfl

lemma Projections.empty (P : Projections A) (hne : A.states.Nonempty) (b : ℝ) :
    P.cut b = 0 ↔ b ≤ A.gap := by
  rw [P.zero_iff]
  constructor
  · intro h
    apply le_csInf (hne.image _)
    rintro _ ⟨p,hp,rfl⟩
    exact le_of_not_gt (A.outside (isOpen_lt continuous_fst continuous_const) h hp)
  · intro hb u
    filter_upwards [A.supported u] with x hx hi hlt
    by_contra hn
    exact (not_lt_of_ge (hb.trans (A.gap_le (hx hi hn)))) hlt

def Projections.windows (P : Projections A) (hne : A.states.Nonempty) {ι : Type} (F : ι → E) :
    Windows A.gap F where
  proj := P.cut
  floor := fun b => (P.empty hne b).mp
  energy := fun i => A.law (F i)
  finite := fun _ => law_finite (A.momentum_meas 0) _
  positive := fun _ => law_positive (A.momentum_meas 0) _
  measure := by
    intro i b
    apply law_window (A.momentum_meas 0) _ _ _ measurableSet_Ioo
    filter_upwards [P.apply b (F i)] with x hx
    by_cases h : A.energy x ∈ Ioo 0 b <;> simp [h,hx]

/-- The zero-energy spectral projection is the vacuum projection. -/
def UniqueVacuum (A : Resolution E) (o : Vacuum.State E) : Prop :=
  ∀ u, ∀ᵐ x ∂A.μ, A.ψ (o.P u) x = if A.energy x = 0 then A.ψ u x else 0

lemma vacuum_orthogonal {o : Vacuum.State E} (hv : A.UniqueVacuum o)
    {u : E} (hu : ⟪o.Ω,u⟫_ℂ = 0) :
    ∀ᵐ x ∂A.μ, A.ψ u x ≠ 0 → 0 < A.energy x := by
  filter_upwards [hv u,A.zero_ae,A.physical] with x h hz hp hn
  apply lt_of_le_of_ne hp.future
  intro he
  rw [o.project,hu,zero_smul,hz,if_pos (show A.energy x = 0 from he.symm)] at h
  exact hn h.symm

lemma excited {o : Vacuum.State E} (hv : A.UniqueVacuum o)
    {u : E} (hu : ⟪o.Ω,u⟫_ℂ = 0) (hn : u ≠ 0) : A.states.Nonempty := by
  by_contra h
  apply hn
  apply A.unique
  filter_upwards [vacuum_orthogonal hv hu,A.supported u,A.zero_ae] with x hx hs hz
  rw [hz]
  exact Classical.byContradiction fun hn' => h ⟨_,hs (hx hn') hn'⟩

/-- The spectral statement on the physical vacuum complement, with the
endpoint included and unit prefactor. -/
theorem estimate {o : Vacuum.State E} (hv : A.UniqueVacuum o)
    {δ : ℝ} (h : ∀ p ∈ A.states, δ ≤ p.1) {u : E} (hu : ⟪o.Ω,u⟫_ℂ = 0)
    {t : ℝ} (ht : 0 ≤ t) : ‖A.U 0 t u‖ ≤ Real.exp (-(δ*t)) * ‖u‖ := by
  let C := Real.exp (-(δ*t))
  have hC : 0 ≤ C := (Real.exp_pos _).le
  apply (abs_le_of_sq_le_sq' _ (mul_nonneg hC (norm_nonneg _))).2
  rw [← A.norm (A.U 0 t u),mul_pow,← A.norm u]
  have he := integral_smul (μ := A.μ) (C^2) (fun x => ‖A.ψ u x‖^2)
  simp only [smul_eq_mul] at he
  rw [← he]
  apply integral_mono_ae (A.square _) ((A.square u).const_mul _)
  filter_upwards [vacuum_orthogonal hv hu,A.supported u,A.eval _ (heat_ok le_rfl t) u]
    with x hx hs hμ
  rw [U,hμ]
  by_cases hz : A.ψ u x = 0
  · simp [hz]
  have hlow : δ ≤ A.p x 0 := h _ (hs (hx hz) hz)
  have he' : 0 ≤ A.p x 0 := (hx hz).le
  rw [norm_smul,Real.norm_eq_abs,mul_pow,heat,max_eq_left ht,max_eq_right he',
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left (Real.exp_pos _).le _ 2
  change Real.exp _ ≤ Real.exp _
  apply Real.exp_le_exp.mpr
  rw [mul_comm δ]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hlow ht)

end
end SpinGap.Diagonal.Resolution

#print axioms SpinGap.Diagonal.Resolution.supported
#print axioms SpinGap.Diagonal.Resolution.Projections.empty
#print axioms SpinGap.Diagonal.Resolution.Projections.windows
#print axioms SpinGap.Diagonal.Resolution.excited
#print axioms SpinGap.Diagonal.Resolution.estimate
