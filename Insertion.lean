import Windows

/-! The one-gap spectral argument on a dense family of product tests.
A translated block between two sets of smeared fields gives matrix
elements of the same multipliers on the Hilbert space. Vacuum subtraction
changes the vector in one such matrix element to its vacuum complement. -/
open Set MeasureTheory Filter Topology Metric
open scoped InnerProductSpace
namespace SpinGap.Insertion
open Profile Intervals Vacuum Diagonal Carriers
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {o : State E}
abbrev Gap (n : ℕ) := Bundle n →L[ℝ] Four

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth real frequency cutoff. The support fits into a bounded
neighborhood of a compact subset of the four-dimensional gap momentum. -/
structure Bump where
  K : Set Four
  compact : IsCompact K
  δ : ℝ
  pos : 0 < δ

namespace Bump
variable (h : Bump) (π : P →L[ℝ] Four)

def val := Residual.cutoff h.K h.pos

lemma support : HasCompactSupport h.val :=
  isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,
    h.compact.isBounded.thickening.subset (Residual.cutoff_support h.K h.pos)⟩

lemma one (p : Four) (hp : p ∈ h.K) : h.val p = 1 :=
  Residual.cutoff_one h.pos (mem_thickening_iff.mpr ⟨p,hp,by
    rw [dist_self]; exact div_pos h.pos (by norm_num)⟩)

lemma growth : Function.HasTemperateGrowth (h.val ∘ π) := by
  have hs : ContDiff ℝ ⊤ h.val := Residual.cutoff_smooth h.K h.pos
  refine ⟨hs.comp π.contDiff,fun i => ?_⟩
  choose C hC using Residual.cutoff_bounds Four h.pos
  let B := ∑ j ∈ Finset.range (i+1), C j
  refine ⟨0,i.factorial * B * ‖π‖^i,fun x => ?_⟩
  rw [pow_zero,mul_one]
  apply norm_iteratedFDeriv_comp_le hs π.contDiff le_top
  · intro j hj
    exact (hC j _ _).trans (Finset.single_le_sum (f := C)
      (fun k _ => (norm_nonneg _).trans (hC k h.K 0))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · intro j hj _
    cases j with
    | zero => omega
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ π = fun _ => π from funext fun x => π.fderiv]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero,pow_one]
      | succ j => rw [iteratedFDeriv_succ_const]; simp

def apply : SchwartzMap P ℂ →L[ℝ] SchwartzMap P ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip (h.growth π)

lemma apply_eq (f : SchwartzMap P ℂ) (p : P) : h.apply π f p = h.val (π p) • f p := rfl

end Bump

/-- A compact test missing the inverse image of B can be reproduced
by one smooth multiplier vanishing identically on B. -/
lemma isolate (π : P →L[ℝ] Four) {B : Set Four} (hB : IsClosed B)
    (f : SchwartzMap P ℂ) (hc : HasCompactSupport ⇑f)
    (hf : ∀ x ∈ π ⁻¹' B, ⇑f =ᶠ[𝓝 x] (fun _ => 0)) :
    ∃ h : Bump, h.apply π f = f ∧ ∀ p ∈ B, h.val p = 0 := by
  let K := π '' tsupport ⇑f
  have hk : IsCompact K := IsCompact.image hc π.continuous
  have hd : K ⊆ Bᶜ := by
    rintro p ⟨x,hx,rfl⟩ h
    exact not_mem_tsupport_iff_eventuallyEq.mpr (hf x h) hx
  obtain ⟨δ,hδ,ht⟩ := hk.exists_thickening_subset_open hB.isOpen_compl hd
  let h : Bump := ⟨K,hk,δ,hδ⟩
  refine ⟨h,SchwartzMap.ext fun x => ?_,?_⟩
  · rw [Bump.apply_eq]
    by_cases hx : f x = 0
    · simp [hx]
    rw [h.one _ (mem_image_of_mem _ (subset_tsupport _ hx)),one_smul]
  · intro p hp
    by_contra hn
    obtain ⟨x,hx,hd⟩ := mem_thickening_iff.mp
      (Residual.cutoff_support K hδ (subset_tsupport h.val hn))
    exact ht (mem_thickening_iff.mpr ⟨x,hx,by linarith⟩) hp

lemma extend_zero {D : Set (SchwartzMap P ℂ)} (hd : Dense D) (W : SchwartzMap P ℂ →L[ℂ] ℂ) (π : P →L[ℝ] Four)
    {B : Set Four} (hB : IsClosed B)
    (he : ∀ h : Bump, (∀ p ∈ B, h.val p = 0) → ∀ f ∈ D, W (h.apply π f) = 0) :
    OnCompact (π ⁻¹' B) W := by
  intro f hc hf
  obtain ⟨h,hf,hh⟩ := isolate π hB f hc hf
  rw [← hf]
  have ht : IsClosed {g | W (h.apply π g) = 0} :=
    isClosed_eq (W.continuous.comp (h.apply π).continuous) continuous_const
  exact closure_minimal (fun g hg => he h hh g hg) ht (hd f)

def matrix (A : Resolution E) (u v : E) (h : Bump) : ℂ :=
  ∫ x, ⟪A.ψ u x, h.val (A.momentum x) • A.ψ v x⟫_ℂ ∂A.μ

/-- A sum of product tests has a finite sum of Hilbert matrix elements
for every multiplier in this gap. The same pairs work for both flags. -/
def Products (A : Resolution E) (π : P →L[ℝ] Four) (W : Bool → SchwartzMap P ℂ →L[ℂ] ℂ)
    (slot : Bool → E → E) : Set (SchwartzMap P ℂ) :=
  {f | ∃ (r : ℕ) (u v : Fin r → E), ∀ h : Bump, ∀ b,
    W b (h.apply π f) = ∑ i, matrix A (u i) (slot b (v i)) h}

lemma forward_ae (A : Resolution E) : ∀ᵐ x ∂A.μ, forward (A.momentum x) := by
  filter_upwards [A.physical] with x hx
  have he := hx.future
  have hm := hx.cone
  rw [Polarization.mass2_eq] at hm
  simp only [forward,Resolution.momentum,Resolution.energy,Prod.norm_def,max_le_iff,
    norm_neg,Real.norm_eq_abs,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [sq_nonneg (A.p x 1),sq_nonneg (A.p x 2),sq_nonneg (A.p x 3)]

lemma internal_carrier {π : P →L[ℝ] Four} {W : SchwartzMap P ℂ →L[ℂ] ℂ}
    (d : Dense (Products A π (fun _ => W) (fun _ v => v))) :
    OnCompact (π ⁻¹' {p | forward p}) W := by
  apply extend_zero d W π (show IsClosed {p | forward p} from
    isClosed_le continuous_snd.norm continuous_fst)
  rintro h hh f ⟨r,u,v,ht⟩
  rw [ht h false]
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  filter_upwards [forward_ae A] with x hx
  rw [hh _ hx,zero_smul,inner_zero_right]
  rfl

lemma adjacent_carrier (hv : A.UniqueVacuum o) {π : P →L[ℝ] Four} {W : Bool → SchwartzMap P ℂ →L[ℂ] ℂ}
    (d : Dense (Products A π W o.slot)) :
    OnCompact (π ⁻¹' A.states) (W false - W true) := by
  apply extend_zero d _ π A.closed
  rintro h hh f ⟨r,u,v,ht⟩
  rw [ContinuousLinearMap.sub_apply,ht,ht,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [hv (v i),A.supported (v i),A.physical] with x hx hs hp
  change ⟪A.ψ (u i) x,h.val (A.momentum x) • A.ψ (v i) x⟫_ℂ =
    ⟪A.ψ (u i) x,h.val (A.momentum x) • A.ψ (o.P (v i)) x⟫_ℂ
  rw [hx]
  have he : 0 ≤ A.energy x := hp.future
  rcases he.eq_or_lt with hz|he
  · rw [if_pos hz.symm]
  rw [if_neg he.ne']
  by_cases h₀ : A.ψ (v i) x = 0
  · rw [h₀]
  rw [hh _ (hs he h₀),zero_smul,zero_smul]

/-- Finite intersection of compact-test carriers. -/
lemma all_inter [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    {ι : Type} (s : Finset ι) {B : ι → Set P} {W : SchwartzMap P ℂ →L[ℂ] ℂ}
    (hc : ∀ i, IsClosed (B i)) (hw : ∀ i, OnCompact (B i) W) :
    OnCompact {p | ∀ i ∈ s, p ∈ B i} W := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro f _ hf
    have h : f = 0 := SchwartzMap.ext fun p => (hf p (by simp)).eq_of_nhds
    rw [h,map_zero]
  | @insert i s _ ih =>
    rw [show {p | ∀ j ∈ insert i s, p ∈ B j} =
        B i ∩ {p | ∀ j ∈ s, p ∈ B j} by ext p; simp]
    apply compact_inter (hw i) ih (hc _)
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hc i

def left (n : ℕ) : Gap n :=
  (ContinuousLinearMap.snd ℝ Four Four).comp (ContinuousLinearMap.fst ℝ _ _)
def right (n : ℕ) : Gap n :=
  (ContinuousLinearMap.fst ℝ Four Four).comp (ContinuousLinearMap.fst ℝ _ _)
def inside (i : Fin n) : Gap n :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Individual matrix-element identities before any centering or
spectral restriction on the adjacent or internal gaps. -/
structure Translated (A : Resolution E) (o : State E) (n : ℕ) where
  W : Bool → Bool → Dist n
  left_matrix : ∀ b, Dense (Products A (left n) (fun i => W i b) o.slot)
  right_matrix : ∀ b, Dense (Products A (right n) (W b) o.slot)
  internal_matrix : ∀ a b i, Dense (Products A (inside i) (fun _ => W a b) (fun _ v => v))

namespace Translated
variable (t : Translated A o n)

lemma internal (a b) : OnCompact {p : Bundle n | ∀ i, forward (p.2 i)} (t.W a b) := by
  let B := fun i : Fin n => (inside i) ⁻¹' {p | forward p}
  have hb (i) : IsClosed (B i) :=
    (show IsClosed {p | forward p} from
      isClosed_le continuous_snd.norm continuous_fst).preimage (inside i).continuous
  have h := all_inter Finset.univ hb (fun i => internal_carrier (t.internal_matrix a b i))
  simpa only [Finset.mem_univ,forall_true_left] using h

lemma diff (a b c d) :
    OnCompact {p : Bundle n | ∀ i, forward (p.2 i)} (t.W a b - t.W c d) := by
  intro f hc hf
  rw [ContinuousLinearMap.sub_apply,t.internal a b f hc hf,t.internal c d f hc hf,sub_zero]

def blocks (hu : A.UniqueVacuum o) (hb : A.Boosts) : Blocks (A.sector hb) n where
  W := t.W
  left b := compact_inter (adjacent_carrier hu (t.left_matrix b)) (t.diff false b true b)
    (A.closed.preimage (left n).continuous) (internal_closed n)
  right b := compact_inter (adjacent_carrier hu (t.right_matrix b)) (t.diff b false b true)
    (A.closed.preimage (right n).continuous) (internal_closed n)

end Translated
end
end SpinGap.Insertion

#print axioms SpinGap.Insertion.Bump.support
#print axioms SpinGap.Insertion.Bump.growth
#print axioms SpinGap.Insertion.isolate
#print axioms SpinGap.Insertion.extend_zero
#print axioms SpinGap.Insertion.internal_carrier
#print axioms SpinGap.Insertion.adjacent_carrier
#print axioms SpinGap.Insertion.Translated.internal
#print axioms SpinGap.Insertion.Translated.blocks
