import Universal
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Real-time cyclicity implies totality of positive Euclidean words.
Resolve the continuation one complex line at a time. We take ordinary
analyticity inside the ordered tube and the distributional boundary
values as input. No Euclidean totality is required. -/
open Set Filter Topology MeasureTheory Metric
open scoped InnerProductSpace
namespace SpinGap.Tube
open Profile Residual
noncomputable section

abbrev Points (n : ℕ) := Fin n → Four
abbrev RawTest (n : ℕ) := SchwartzMap (Points n) ℂ
abbrev volumeN (n : ℕ) := haarP (Points n)
abbrev Times (n : ℕ) := Fin n → ℂ
abbrev Positions (n : ℕ) := Fin n → Space3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {n : ℕ}

/-- Euclidean time variables are successive gaps, including the gap
from the plane to the first field. Spatial variables are differences. -/
def positive (n : ℕ) := {y : Points n | ∀ i, 0 < (y i).1}

def spatial (y : Points n) : Positions n := fun i => (y i).2
def euclidean (y : Points n) : Times n := fun i => ((y i).1 : ℂ)
def line (s : ℝ) (y : Points n) (z : ℂ) : Times n :=
  fun i => (s : ℂ) - z * ((y i).1 : ℂ)
def strip (s : ℝ) (y : Points n) := {z : ℂ | ∀ i, z.re * (y i).1 < s}

lemma positive_open (n : ℕ) : IsOpen (positive n) := by
  rw [positive,setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_fst.comp (continuous_apply i))

lemma strip_open (s : ℝ) (y : Points n) : IsOpen (strip s y) := by
  rw [strip,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (Complex.continuous_re.mul continuous_const)
    continuous_const

lemma strip_connected (s : ℝ) (y : Points n) : IsPreconnected (strip s y) := by
  apply Convex.isPreconnected
  intro z hz w hw a b ha hb he i
  rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h : a*(s-z.re*(y i).1)+b*(s-w.re*(y i).1) > 0 := by
    rcases ha.eq_or_lt with rfl|hp
    · simp only [zero_add] at he
      rw [he]
      simpa using hw i
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr (hz i)))
        (mul_nonneg hb (sub_nonneg.mpr (hw i).le))
  linarith [congrArg (fun r => r*s) he]

/-- Nonnegative real tests, of integral one, with compact support
strictly inside the time-ordered region. -/
structure Smear (n : ℕ) where
  f : Points n → ℝ
  smooth : ContDiff ℝ ⊤ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ positive n
  nonneg : ∀ y, 0 ≤ f y
  mass : (∫ y, f y ∂volumeN n) = 1


/-- A single ordered list of field components. The Hilbert-valued real
distribution is paired with a Schwartz test in the difference variables.
Its boundary value is weak, at one common imaginary time separation s. -/
structure Product (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) where
  field : RawTest n → E
  F : Times n → Positions n → E
  euclid : ContinuousOn (fun y => F (euclidean y) (spatial y)) (positive n)
  hol : ∀ (y : Points n) (s : ℝ), 0 < s → ∀ v : E,
    DifferentiableOn ℂ (fun z => ⟪v,F (line s y z) (spatial y)⟫_ℂ) (strip s y)
  boundary : ∀ (φ : RawTest n) (v : E),
    Tendsto (fun s => ∫ y, φ y * ⟪v,F (line s y Complex.I) (spatial y)⟫_ℂ ∂volumeN n)
      (𝓝[>] 0) (𝓝 ⟪v,field φ⟫_ℂ)

namespace Smear

lemma small {x : Points n} {U : Set (Points n)} (hx : x ∈ positive n) (h : U ∈ 𝓝 x) :
    ∃ φ : Smear n, tsupport φ.f ⊆ U := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem ((positive_open n).mem_nhds hx) h)
  let p : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have hi : tsupport (p.normed (volumeN n)) ⊆ positive n ∩ U := by
    rw [p.tsupport_normed_eq]
    exact (closedBall_subset_ball (half_lt_self hr)).trans hr'
  exact ⟨⟨p.normed (volumeN n),p.contDiff_normed,p.hasCompactSupport_normed,
    hi.trans inter_subset_left,p.nonneg_normed,p.integral_normed⟩,hi.trans inter_subset_right⟩

omit [CompleteSpace E] in
lemma integrable (φ : Smear n) {g : Points n → E} (hg : ContinuousOn g (positive n)) :
    Integrable (fun y => φ.f y • g y) (volumeN n) := by
  have hc : Continuous (fun y => φ.f y • g y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ tsupport φ.f
    · exact φ.smooth.continuous.continuousAt.smul
        (hg.continuousAt ((positive_open n).mem_nhds (φ.inside h)))
    apply (continuousAt_const (y := (0:E))).congr
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [hz]
  exact hc.integrable_of_hasCompactSupport (φ.compact.smul_right (f' := g))

theorem approximates_family {I : Type} (F : I → Smear n) {g : Points n → E} (hg : ContinuousOn g (positive n))
    {x : Points n} (hx : x ∈ positive n)
    (hf : ∀ U ∈ 𝓝 x, ∃ i, tsupport (F i).f ⊆ U) :
    g x ∈ closure (range (fun i => ∫ y, (F i).f y • g y ∂volumeN n)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hc := hg.continuousAt ((positive_open n).mem_nhds hx)
  obtain ⟨i,hφ⟩ := hf _ (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε)))
  let φ := F i
  have hi : Integrable φ.f (volumeN n) :=
    φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact
  have hj : Integrable (fun y => φ.f y • g x) (volumeN n) := hi.smul_const _
  refine ⟨_,⟨i,rfl⟩,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_comm,dist_eq_norm]
  have he : (∫ y, φ.f y • g x ∂volumeN n) = g x := by rw [integral_smul_const,φ.mass,one_smul]
  have he' : (∫ y, φ.f y * (ε/2) ∂volumeN n) = ε/2 := by rw [integral_mul_right,φ.mass,one_mul]
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub (φ.integrable hg) hj,← he']
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards with y
  by_cases hy : φ.f y = 0
  · simp [hy]
  have hd : dist (g y) (g x) < ε/2 := hφ (subset_tsupport _ hy)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hd.le (φ.nonneg _)

theorem approximates {g : Points n → E} (hg : ContinuousOn g (positive n))
    {x : Points n} (hx : x ∈ positive n) :
    g x ∈ closure (range (fun φ : Smear n => ∫ y, φ.f y • g y ∂volumeN n)) :=
  approximates_family id hg hx (fun _ => small hx)

end Smear


namespace Product
variable (P : Product E n) {v : E}

def smeared (φ : Smear n) :=
  ∫ y, φ.f y • P.F (euclidean y) (spatial y) ∂volumeN n

theorem ordered_zero (h : ∀ φ, ⟪v,P.smeared φ⟫_ℂ = 0)
    {y : Points n} (hy : y ∈ positive n) : ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0 := by
  have hs : IsClosed {u : E | ⟪v,u⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (show range P.smeared ⊆ _ by rintro _ ⟨φ,rfl⟩; exact h φ)
    hs (Smear.approximates P.euclid hy)

omit [CompleteSpace E] in
lemma real_zero (h : ∀ y ∈ positive n, ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0)
    (s : ℝ) (y : Points n) {r : ℝ} (hr : (r:ℂ) ∈ strip s y) :
    ⟪v,P.F (line s y r) (spatial y)⟫_ℂ = 0 := by
  let x : Points n := fun i => (s-r*(y i).1,(y i).2)
  have hx : x ∈ positive n := fun i => sub_pos.mpr (hr i)
  have he : euclidean x = line s y r := by ext i; simp [x,euclidean,line]
  rw [← he]
  exact h x hx

omit [CompleteSpace E] in
/-- One complex variable suffices. The line starts in the Euclidean
section and reaches arbitrary real time differences at z = i. -/
theorem line_zero (h : ∀ y ∈ positive n, ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0)
    {s : ℝ} (hs : 0 < s) (y : Points n) :
    ⟪v,P.F (line s y Complex.I) (spatial y)⟫_ℂ = 0 := by
  let g := fun z => ⟪v,P.F (line s y z) (spatial y)⟫_ℂ
  have h0 : 0 ∈ strip s y := by intro i; simpa
  have hi : Complex.I ∈ strip s y := by intro i; simpa
  have hc : (0 : ℂ) ∈ closure ({z | g z = 0} \ {0}) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((strip_open s y).mem_nhds h0)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr hε)
    have he : ‖(b:ℂ)‖ = b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    have hm : (b:ℂ) ∈ strip s y := hr' (by
      rw [Metric.mem_ball,dist_zero_right,he]; exact (lt_min_iff.mp hb').1)
    refine ⟨(b:ℂ),⟨P.real_zero h s y hm,
      Complex.ofReal_ne_zero.mpr hb.ne'⟩,?_⟩
    rw [dist_zero_left,he]
    exact (lt_min_iff.mp hb').2
  have hg : AnalyticOnNhd ℂ g (strip s y) :=
    (P.hol y s hs v).analyticOnNhd (strip_open s y)
  exact hg.eqOn_of_preconnected_of_mem_closure (analyticOnNhd_const (v := 0))
    (strip_connected s y) h0 hc hi

omit [CompleteSpace E] in
theorem boundary_zero (h : ∀ y ∈ positive n, ⟪v,P.F (euclidean y) (spatial y)⟫_ℂ = 0)
    (φ : RawTest n) :
    ⟪v,P.field φ⟫_ℂ = 0 := by
  apply tendsto_nhds_unique (P.boundary φ v)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  simp only [P.line_zero h hp,mul_zero,integral_zero]

theorem field_zero (h : ∀ φ, ⟪v,P.smeared φ⟫_ℂ = 0) (φ : RawTest n) :
    ⟪v,P.field φ⟫_ℂ = 0 :=
  P.boundary_zero (fun _ hy => P.ordered_zero h hy) φ

end Product

/-- The ordered lists may have different lengths, including zero. The
only cyclicity is on the real spacetime boundary. -/
structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  I : Type
  length : I → ℕ
  fields : ∀ i, Product E (length i)
  cyclic : Dense (Submodule.span ℂ (range
    (fun j : Σ i, RawTest (length i) => (fields j.1).field j.2)) : Set E)

namespace Family
variable (P : Family E)

abbrev Index := Σ i, Smear (P.length i)
def word (j : P.Index) := (P.fields j.1).smeared j.2

theorem total : Dense (Submodule.span ℂ (range P.word) : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro v hv
  have h := (Submodule.mem_orthogonal' _ _).mp hv
  have he : innerSL ℂ v = 0 := by
    apply ContinuousLinearMap.ext_on P.cyclic
    rintro _ ⟨⟨i,φ⟩,rfl⟩
    exact (P.fields i).field_zero (v := v)
      (fun ψ => h _ (Submodule.subset_span (mem_range_self (f := P.word) ⟨i,ψ⟩))) φ
  change v = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact congrArg (fun L : E →L[ℂ] ℂ => L v) he
end Family

end
end SpinGap.Tube

#print axioms SpinGap.Tube.Smear.small
#print axioms SpinGap.Tube.Smear.integrable
#print axioms SpinGap.Tube.Smear.approximates
#print axioms SpinGap.Tube.Product.ordered_zero
#print axioms SpinGap.Tube.Product.line_zero
#print axioms SpinGap.Tube.Product.field_zero
#print axioms SpinGap.Tube.Family.total

namespace SpinGap.Tube
open TopologicalSpace
noncomputable section

/-- Any open patch inside the ordered region, permitted to vary
with the number and components of the external fields. -/
structure Patch (n : ℕ) where
  U : Set (Points n)
  isOpen : IsOpen U
  inside : U ⊆ positive n
  nonempty : U.Nonempty

structure Samples {n : ℕ} (B : Patch n) where
  test : ℕ → Smear n
  inside : ∀ i, tsupport (test i).f ⊆ B.U
  fine : ∀ y ∈ B.U, ∀ V ∈ 𝓝 y, ∃ i, tsupport (test i).f ⊆ V

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Patch.samples (B : Patch n) : Nonempty (Samples B) := by
  obtain ⟨D,hd,hne,hbase⟩ := exists_countable_basis (Points n)
  let C := {V ∈ D | V ⊆ B.U}
  have hC : C.Countable := hd.mono (fun _ h => h.1)
  have hm : C.Nonempty := by
    obtain ⟨y,hy⟩ := B.nonempty
    obtain ⟨V,hV,_,hs⟩ := hbase.mem_nhds_iff.mp (B.isOpen.mem_nhds hy)
    exact ⟨V,hV,hs⟩
  letI := hC.to_subtype
  letI := hm.to_subtype
  obtain ⟨W,hW⟩ := exists_surjective_nat C
  have hh (i : ℕ) : ∃ φ : Smear n, tsupport φ.f ⊆ (W i).val := by
    have hv : (W i).val.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro he
      exact hne (he ▸ (W i).property.1))
    obtain ⟨y,hy⟩ := hv
    exact Smear.small (B.inside ((W i).property.2 hy))
      ((hbase.isOpen (W i).property.1).mem_nhds hy)
  choose f hf using hh
  refine ⟨f,fun i => (hf i).trans (W i).property.2,?_⟩
  intro y hy V hV
  obtain ⟨U,hu,_,hs⟩ := hbase.mem_nhds_iff.mp (inter_mem (B.isOpen.mem_nhds hy) hV)
  obtain ⟨i,hi⟩ := hW ⟨U,hu,hs.trans inter_subset_left⟩
  refine ⟨i,(hf i).trans ?_⟩
  rw [hi]
  exact hs.trans inter_subset_right

lemma positive_connected (n : ℕ) : IsPreconnected (positive n) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb he i
  change 0 < a * (x i).1 + b * (y i).1
  rcases ha.eq_or_lt with rfl|hp
  · rw [zero_add] at he
    rw [he,zero_mul,one_mul,zero_add]
    exact hy _
  exact add_pos_of_pos_of_nonneg (mul_pos hp (hx i)) (mul_nonneg hb (hy i).le)

/-- Real analyticity on the Euclidean section is only used for
localization to an arbitrarily small open set of configurations. -/
def Product.SectionAnalytic (P : Product E n) := ∀ v : E,
  AnalyticOnNhd ℝ (fun x => ⟪v,P.F (euclidean x) (spatial x)⟫_ℂ) (positive n)

theorem Product.samples_zero (P : Product E n) (ha : P.SectionAnalytic) {B : Patch n}
    (S : Samples B) {v : E} (h : ∀ j, ⟪v,P.smeared (S.test j)⟫_ℂ = 0) (φ : RawTest n) :
    ⟪v,P.field φ⟫_ℂ = 0 := by
  have hs : IsClosed {u : E | ⟪v,u⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hu : ∀ x ∈ B.U, ⟪v,P.F (euclidean x) (spatial x)⟫_ℂ = 0 := by
    intro x hx
    have he := Smear.approximates_family S.test P.euclid (B.inside hx) (S.fine x hx)
    exact closure_minimal (show range (fun i => P.smeared (S.test i)) ⊆ _ by
      rintro _ ⟨i,rfl⟩; exact h i) hs he
  obtain ⟨x,hx⟩ := B.nonempty
  apply P.boundary_zero _ φ
  exact (ha v).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0))
    (positive_connected n) (B.inside hx) (Filter.eventually_of_mem (B.isOpen.mem_nhds hx) hu)

namespace Family

variable (P : Family E) {U : ∀ i, Patch (P.length i)} (S : ∀ i, Samples (U i))

def sample (j : P.I × ℕ) := (P.fields j.1).smeared ((S j.1).test j.2)

/-- A countable family in each patch is total. The patch and test
functions can be chosen before knowing the Hamiltonian spectrum. -/
theorem sample_total (ha : ∀ i, (P.fields i).SectionAnalytic) :
    Dense (Submodule.span ℂ (range (P.sample S)) : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro v hv
  have h := (Submodule.mem_orthogonal' _ _).mp hv
  have he : innerSL ℂ v = 0 := by
    apply ContinuousLinearMap.ext_on P.cyclic
    rintro _ ⟨⟨i,φ⟩,rfl⟩
    exact (P.fields i).samples_zero (ha i) (S i) (v := v)
      (fun k => h _ (Submodule.subset_span (mem_range_self (f := P.sample S) (i,k)))) φ
  change v = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact congrArg (fun L : E →L[ℂ] ℂ => L v) he

end Family
end
end SpinGap.Tube

#print axioms SpinGap.Tube.Smear.approximates_family
#print axioms SpinGap.Tube.Patch.samples
#print axioms SpinGap.Tube.Product.samples_zero
#print axioms SpinGap.Tube.Family.sample_total
