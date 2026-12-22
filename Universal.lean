import Insertion
import Regular

/-! Universal spin-two gap criterion in the Schwinger and spectral representation.
This file does not import a Yang--Mills construction. See THEOREM.md for
the dictionary and the boundary between the paper and the Lean proof. -/
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace SpinGap
noncomputable section
namespace Vacuum
open Intervals Spectrum Reduction
variable {m : ℝ} {S : Sector m} {v : ℝ → Space3 → ℂ}

/-- Four flag values before vacuum subtraction. No insertion acting on the
entire physical space is required, even as an algebraic linear map. -/
inductive Readings (S : Sector m) (v : ℝ → Space3 → ℂ) : Prop where
  | mk {n : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
      [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
      (G : Geometry Y n) (T : Blocks S n)
      (raw : ∀ᶠ s in atTop, ∀ x, ∃ w : Bool → Bool → ℂ,
        v s x = (w false false - w true false) - (w false true - w true true) ∧
        ∀ g : C(Y,SchwartzMap (Bundle n) ℂ), Matches G (allMomenta n) s x g →
        ∀ i j, w i j = ∫ y, T.W i j (g y) ∂μ) : Readings S v

lemma Input.readings {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {o : State E} (h : Input S o v) : Readings S v := by
  cases h with
  | @mk n Y _ _ _ _ μ _ G T raw =>
    apply Readings.mk μ G T
    filter_upwards [raw] with s hs x
    obtain ⟨l,r,M,hv,h⟩ := hs x
    refine ⟨fun i j => ⟪o.slot i l,M (o.slot j r)⟫_ℂ,?_,h⟩
    simpa [State.slot] using hv.trans (o.expand l r M)

lemma Readings.ordered (h : Readings S v) (hm : 0 ≤ m) (hc : IsClosed S.states) :
    Ordered S v := by
  cases h with
  | @mk n Y _ _ _ _ μ _ G T raw =>
    apply Ordered.of_pointwise G μ T.centered (T.joint hc) spectral
    filter_upwards [raw,eventually_ge_atTop (5 : ℝ)] with s hs h5 x
    obtain ⟨w,hv,hw⟩ := hs x
    obtain ⟨g,hg⟩ := uncentered_test G h5 x
    have hi := fun i j => integrate μ g (T.W i j)
    refine ⟨fun y => T.centered (g y),?_,?_⟩
    · rw [hv]
      simp only [Blocks.centered,ContinuousLinearMap.sub_apply]
      have he := integral_sub ((hi false false).sub (hi true false))
        ((hi false true).sub (hi true true))
      simp only [Pi.sub_apply, integral_sub (hi false false) (hi true false),
        integral_sub (hi false true) (hi true true)] at he
      simp only [hw g hg]
      exact he.symm
    · intro y
      exact ⟨g y,rfl,fun z hz => hg y z ((spectral_cone hm spectral).1 z hz)⟩

open Diagonal

/-- The original one-gap inputs contain only matrix elements of translations
on dense sets of product tests. These inputs refer to no spectral bottom. -/
inductive FourierData {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Resolution E) (o : State E) (v : ℝ → Space3 → ℂ) : Prop where
  | mk {n : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
      [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
      (G : Geometry Y n) (T : Insertion.Translated A o n)
      (raw : ∀ᶠ s in atTop, ∀ x, ∃ w : Bool → Bool → ℂ,
        v s x = (w false false - w true false) - (w false true - w true true) ∧
        ∀ g : C(Y,SchwartzMap (Bundle n) ℂ), Matches G (allMomenta n) s x g →
        ∀ i j, w i j = ∫ y, T.W i j (g y) ∂μ) : FourierData A o v

lemma FourierData.readings {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Resolution E} {o : State E} (h : FourierData A o v)
    (hu : A.UniqueVacuum o) (hb : A.Boosts) : Readings (A.sector hb) v := by
  cases h with
  | @mk n Y _ _ _ _ μ _ G T raw => exact Readings.mk μ G (T.blocks hu hb) raw

end Vacuum

open Diagonal Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Resolution E} {κ : ℂ} {D : ℝ}

/-- Independent of D. A word is supplied with both Euclidean readings
of the same insertion. A lower bound on the compact flux is required
only at arbitrarily large separations, separately for each word. -/
structure Word (A : Resolution E) (o : Vacuum.State E) (κ : ℂ) (u : E) where
  v : Fin 3 → ℝ → Space3 → ℂ
  spatial : Operator.Spatial A v
  fourier : ∀ j, Vacuum.FourierData A o (v j)
  regular : ∀ᶠ s in atTop, ∀ j, Continuous (v j s)
  response : ∀ ε : ℝ, 0 < ε → ∃ᶠ s in atTop, ∃ Q J : ℂ,
    HasDerivAt (fun t => ⟪u,A.U 0 t u⟫_ℂ) (-Q) s ∧
    Nonempty (Flux.ClassicalWard A (fun j => v j s) κ J) ∧
    Real.exp (-(s*ε)) * ‖Q‖ ≤ ‖J‖

namespace Word
variable {o : Vacuum.State E} {u : E} (w : Word A o κ u)

/-- The usual compact identity is sufficient. Its off-diagonal regularity
also supplies continuity of the middle profiles. -/
def of_exact (v : Fin 3 → ℝ → Space3 → ℂ) (spatial : Operator.Spatial A v)
    (fourier : ∀ j, Vacuum.FourierData A o (v j))
    (ward : ∀ᶠ s in atTop, ∃ Q : ℂ, HasDerivAt (fun t => ⟪u,A.U 0 t u⟫_ℂ) (-Q) s ∧
      Nonempty (Flux.ClassicalWard A (fun j => v j s) κ Q)) : Word A o κ u where
  v := v
  spatial := spatial
  fourier := fourier
  regular := by
    filter_upwards [ward] with s h j
    obtain ⟨_,_,⟨w⟩⟩ := h
    exact w.localWard.continuous j
  response := by
    intro ε hε
    apply Eventually.frequently
    filter_upwards [ward,eventually_ge_atTop (0 : ℝ)] with s h hs
    obtain ⟨Q,hq,hf⟩ := h
    exact ⟨Q,Q,hq,hf,mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hε.le)))⟩

/-- A fixed positive fraction on any diverging sequence suffices. -/
def of_sequence (v : Fin 3 → ℝ → Space3 → ℂ) (spatial : Operator.Spatial A v)
    (fourier : ∀ j, Vacuum.FourierData A o (v j))
    (regular : ∀ᶠ s in atTop, ∀ j, Continuous (v j s))
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) {c : ℝ} (hc : 0 < c)
    (ward : ∀ᶠ n in atTop, ∃ Q J : ℂ, HasDerivAt (fun t => ⟪u,A.U 0 t u⟫_ℂ) (-Q) (s n) ∧
      Nonempty (Flux.ClassicalWard A (fun j => v j (s n)) κ J) ∧
      c * ‖Q‖ ≤ ‖J‖) : Word A o κ u where
  v := v
  spatial := spatial
  fourier := fourier
  regular := regular
  response := by
    intro ε hε hn
    obtain ⟨n,⟨Q,J,hq,hj,hl⟩,ht,h⟩ :=
      (ward.and (hs.eventually ((eventually_ge_atTop (-Real.log c / ε)).and hn))).exists
    apply h
    refine ⟨Q,J,hq,hj,le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hl⟩
    exact (Real.le_log_iff_exp_le hc).mp (by linarith [(div_le_iff₀ hε).mp ht])

def firstMoment (s : ℝ) (x : Space3) : ℂ :=
  -Complex.I * ∑ j, ↑(Pairing.vec x j) * w.v j s x

open scoped Classical in
def profile (s : ℝ) : C(Space3,ℂ) :=
  if h : Continuous (w.firstMoment s) then ⟨_,h⟩ else 0

omit [CompleteSpace E] in
lemma moment : ∀ᶠ s in atTop, ∀ x, w.profile s x =
    -Complex.I * ∑ j, ↑(Pairing.vec x j) * w.v j s x := by
  filter_upwards [w.regular] with s hw x
  have hc : Continuous (w.firstMoment s) := by
    apply continuous_const.mul
    apply continuous_finset_sum
    intro j _
    apply Continuous.mul _ (hw j)
    apply Complex.continuous_ofReal.comp
    fin_cases j <;> simp [Pairing.vec] <;> fun_prop
  rw [profile,dif_pos hc]
  rfl

end Word

def Word.reading {o : Vacuum.State E} {u : E} (w : Word A o κ u)
    (hu : A.UniqueVacuum o) (boost : A.Boosts) (h : Measurable A.energy) (hne : A.states.Nonempty) :
    Reading A (A.sector boost) κ (A.law u) where
  a := w.profile
  v := w.v
  rotation := w.spatial.rotation w.moment
  source := fun j => ((w.fourier j).readings hu boost).ordered (A.gap_nonneg hne) A.closed
  moment := w.moment
  finiteWard := by
    intro ε hε
    refine ((w.response ε hε).and_eventually (eventually_ge_atTop (2 : ℝ))).mono ?_
    rintro s ⟨⟨Q,J,hq,⟨hf⟩,hl⟩,hs⟩
    have he := neg_injective (hq.unique (Resolution.time_derivative h u hs))
    rw [he] at hl
    exact ⟨J,⟨hf.localWard.tests⟩,hl⟩

/-- A single theory, independent of the proposed threshold. -/
structure Theory (A : Resolution E) where
  vacuum : Vacuum.State E
  unique : A.UniqueVacuum vacuum
  boost : A.Boosts
  κ : ℂ
  nonzero : κ ≠ 0
  ι : Type
  F : ι → E
  total : Dense (Submodule.span ℂ (range F) : Set E)
  words : ∀ i, Nonempty (Word A vacuum κ (F i))

namespace Theory
variable [Nontrivial E] (T : Theory A)

include T in
/-- A direct energy criterion, before identifying the invariant spin edge. -/
theorem curl_gap (hd : 0 < D) (hs : A.CurlFloor D) (hne : A.states.Nonempty) :
    D/2 ≤ A.gap := by
  apply compact_gap (A := A) (S := A.sector T.boost) (A.projections.windows hne T.F)
    (A.gap_nonneg hne) hd hs T.nonzero T.total
  intro i
  obtain ⟨w⟩ := T.words i
  exact ⟨w.reading T.unique T.boost (A.momentum_meas 0) hne⟩

include T in
/-- The spin-two bound, without an assumed mass gap or edge eigenvector. -/
theorem gap (hd : 0 < D) (hs : A.Threshold D) (hne : A.states.Nonempty) :
    D/2 ≤ A.gap :=
  T.curl_gap hd (A.curl_floor hd hs) hne

include T in
/-- The joint spectrum, with the vacuum removed, is above the edge.
The assertion also holds in the theory with no excitations. -/
theorem joint_gap (hd : 0 < D) (hs : A.Threshold D) :
    ∀ p ∈ A.states, D/2 ≤ p.1 :=
  fun p hp => (T.gap hd hs ⟨p,hp⟩).trans (A.gap_le hp)

include T in
theorem no_low_energy (hd : 0 < D) (hs : A.Threshold D) : A.projections.cut (D/2) = 0 := by
  apply (A.projections.zero_iff _).mpr
  intro u
  filter_upwards [A.supported u] with x hx hp he
  by_contra hn
  exact (not_lt_of_ge (T.joint_gap hd hs _ (hx hp hn))) he

theorem decay (hd : 0 < D) (hs : A.Threshold D)
    {u : E} (hu : ⟪T.vacuum.Ω,u⟫_ℂ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖A.U 0 t u‖ ≤ Real.exp (-(D/2*t)) * ‖u‖ :=
  Resolution.estimate T.unique (T.joint_gap hd hs) hu ht

end Theory
end
end SpinGap

#print axioms SpinGap.Vacuum.Input.readings
#print axioms SpinGap.Vacuum.Readings.ordered
#print axioms SpinGap.Vacuum.FourierData.readings
#print axioms SpinGap.Word.of_exact
#print axioms SpinGap.Word.of_sequence
#print axioms SpinGap.Word.moment
#print axioms SpinGap.Word.reading
#print axioms SpinGap.Theory.curl_gap
#print axioms SpinGap.Theory.gap
#print axioms SpinGap.Theory.joint_gap
#print axioms SpinGap.Theory.no_low_energy
#print axioms SpinGap.Theory.decay
