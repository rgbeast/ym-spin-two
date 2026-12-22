import Intervals
open Filter Topology Set Metric
namespace SpinGap.Carriers
noncomputable section
open Reduction
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {A B : Set P} {W : SchwartzMap P ℂ →L[ℂ] ℂ} {τ : ℝ}

def bound (f : SchwartzMap P ℂ) (k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), SchwartzMap.seminorm ℂ k i f

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma bound_nonneg (f : SchwartzMap P ℂ) (k j : ℕ) : 0 ≤ bound f k j :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] in
lemma bounded (f : SchwartzMap P ℂ) (k j i : ℕ) (hi : i ≤ j) (x : P) :
    ‖x‖^k * ‖iteratedFDeriv ℝ i f x‖ ≤ bound f k j :=
  (SchwartzMap.le_seminorm ℂ k i f x).trans
    (Finset.single_le_sum (f := fun n => SchwartzMap.seminorm ℂ k n f)
      (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

def cut (A : Set P) (ht : 0 < τ) (f : SchwartzMap P ℂ) : SchwartzMap P ℂ where
  toFun x := Residual.cutoff A ht x • f x
  smooth' := (Residual.cutoff_smooth A ht).smul f.smooth'
  decay' := by
    intro k j
    obtain ⟨C,_,h⟩ := Residual.cutoff_product (P := P) ht j
    exact ⟨_,h A _ f.smooth' k _ (bound_nonneg f k j)
      (fun i hi x _ => bounded f k j i hi x)⟩

lemma near (ht : 0 < τ) (f : SchwartzMap P ℂ) {x : P} (hx : x ∈ A) :
    ⇑(cut A ht f) =ᶠ[𝓝 x] ⇑f := by
  have h : x ∈ thickening (τ/8) A :=
    mem_thickening_iff.mpr ⟨x,hx,by rw [dist_self]; positivity⟩
  filter_upwards [isOpen_thickening.mem_nhds h] with y hy
  change Residual.cutoff A ht y • f y = _
  rw [Residual.cutoff_one ht hy,one_smul]

def tail (f : SchwartzMap P ℂ) (r : ℝ) :=
  cut {x : P | r ≤ ‖x‖} zero_lt_one f

lemma compact (f : SchwartzMap P ℂ) (r : ℝ) : HasCompactSupport ⇑(f - tail f r) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) r)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra h
  have he := near (A := {x : P | r ≤ ‖x‖}) zero_lt_one f (x := x) (le_of_not_ge h)
  exact hx (sub_eq_zero.mpr he.eq_of_nhds.symm)

/-- The extra weight k+1 pays for removing the tail in seminorm (k,j). -/
lemma tail_small (f : SchwartzMap P ℂ) :
    Tendsto (tail f) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨C,hC,h⟩ := Residual.cutoff_product (P := P) zero_lt_one j
  let b := ε / (C+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have he : C*b < ε := by
    have ht : (C+1)*b = ε := mul_div_cancel₀ ε (by positivity : C+1 ≠ 0)
    linarith
  filter_upwards [eventually_ge_atTop (bound f (k+1) j / b + 1)] with r hr
  rw [sub_zero]
  apply lt_of_le_of_lt _ he
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (mul_nonneg hC hb.le)
  apply h {x : P | r ≤ ‖x‖} _ f.smooth' k b hb.le
  intro i hi x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  change r ≤ ‖y‖ at hy
  rw [dist_comm,dist_eq_norm] at hxy
  have hx' : bound f (k+1) j / b < ‖x‖ := by linarith [norm_sub_norm_le y x]
  have hp := lt_of_le_of_lt (div_nonneg (bound_nonneg f (k+1) j) hb.le) hx'
  apply le_of_mul_le_mul_left _ hp
  have ht := (bounded f (k+1) j i hi x).trans (div_le_iff₀ hb |>.mp hx'.le)
  rw [← mul_assoc,← pow_succ']
  exact ht

def OnCompact (A : Set P) (W : SchwartzMap P ℂ →L[ℂ] ℂ) :=
  ∀ f : SchwartzMap P ℂ, HasCompactSupport ⇑f →
    (∀ z ∈ A, ⇑f =ᶠ[𝓝 z] (fun _ => 0)) → W f = 0

set_option maxHeartbeats 900000 in
lemma compact_inter (wa : OnCompact A W) (wb : OnCompact B W)
    (ha : IsClosed A) (hb : IsClosed B) (f : SchwartzMap P ℂ)
    (hf : HasCompactSupport ⇑f)
    (hz : ∀ x ∈ A ∩ B, ⇑f =ᶠ[𝓝 x] (fun _ => 0)) : W f = 0 := by
  let K := tsupport ⇑f ∩ A
  have hk : IsCompact K := IsCompact.inter_right hf ha
  have hd : K ⊆ Bᶜ := by
    intro x hx h
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (hz x ⟨hx.2,h⟩)) hx.1
  obtain ⟨δ,hδ,hs⟩ := hk.exists_thickening_subset_open hb.isOpen_compl hd
  have hcut : HasCompactSupport ⇑(cut K hδ f) :=
    hf.smul_left (f := Residual.cutoff K hδ)
  have he : W (f - cut K hδ f) = 0 := by
    have hdiff : HasCompactSupport (⇑f - ⇑(cut K hδ f)) := by
      rw [sub_eq_add_neg]
      exact hf.add hcut.neg'
    refine wa (f - cut K hδ f) hdiff ?_
    intro x hx
    by_cases ht : x ∈ tsupport ⇑f
    · filter_upwards [near (A := K) hδ f (x := x) ⟨ht,hx⟩] with y hy
      exact sub_eq_zero.mpr hy.symm
    · filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp ht] with y hy
      change f y - Residual.cutoff K hδ y • f y = 0
      change f y = 0 at hy
      rw [hy,smul_zero,sub_zero]
  have hw : W (cut K hδ f) = 0 := by
    refine wb (cut K hδ f) hcut ?_
    intro x hx
    have hn : x ∉ tsupport (Residual.cutoff K hδ) := by
      intro ht
      obtain ⟨z,hz,hdz⟩ := mem_thickening_iff.mp (Residual.cutoff_support K hδ ht)
      exact hs (mem_thickening_iff.mpr ⟨z,hz,by linarith⟩) hx
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change Residual.cutoff K hδ y • f y = 0
    change Residual.cutoff K hδ y = 0 at hy
    rw [hy,zero_smul]
  rwa [map_sub,hw,sub_zero] at he

theorem inter (wa : OnCompact A W) (wb : OnCompact B W)
    (ha : IsClosed A) (hb : IsClosed B) : Carried (A ∩ B) W := by
  intro f hf
  have he (r : ℝ) : W (tail f r) = W f := by
    symm
    rw [← sub_eq_zero,← map_sub]
    apply compact_inter wa wb ha hb _ (compact f r)
    intro x hx
    filter_upwards [hf x hx] with y hy
    change f y - Residual.cutoff {x : P | r ≤ ‖x‖} zero_lt_one y • f y = 0
    rw [hy,smul_zero,sub_zero]
  have ht := (W.continuous.tendsto 0).comp (tail_small f)
  rw [map_zero] at ht
  exact tendsto_nhds_unique (show Tendsto (W ∘ tail f) atTop (𝓝 (W f)) by
    simpa only [Function.comp_def,he] using
      (tendsto_const_nhds (x := W f) (f := (atTop : Filter ℝ)))) ht

end
end SpinGap.Carriers
#print axioms SpinGap.Carriers.compact
#print axioms SpinGap.Carriers.tail_small
#print axioms SpinGap.Carriers.compact_inter
#print axioms SpinGap.Carriers.inter


open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace SpinGap.Vacuum
noncomputable section
open Intervals Reduction Spectrum Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure State (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  Ω : E
  unit : ‖Ω‖ = 1

namespace State
variable (o : State E)

def P : Op E := (innerSL ℂ o.Ω).smulRight o.Ω
def Q : Op E := 1 - o.P

lemma project (u : E) : o.P u = ⟪o.Ω,u⟫_ℂ • o.Ω := rfl

lemma normalized : ⟪o.Ω,o.Ω⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,o.unit]
  simp

lemma fix : o.P o.Ω = o.Ω := by rw [project,normalized,one_smul]

lemma symmetric (u v : E) : ⟪o.P u,v⟫_ℂ = ⟪u,o.P v⟫_ℂ := by
  rw [project,project,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

lemma idempotent (u : E) : o.P (o.P u) = o.P u := by
  rw [project o u,_root_.map_smul,fix]

lemma annihilate : o.Q o.Ω = 0 := by
  change o.Ω - o.P o.Ω = 0
  rw [fix,sub_self]

lemma orthogonal (u : E) : ⟪o.Ω,o.Q u⟫_ℂ = 0 := by
  change ⟪o.Ω,u - o.P u⟫_ℂ = 0
  rw [inner_sub_right,← symmetric,fix,sub_self]

lemma q_idempotent (u : E) : o.Q (o.Q u) = o.Q u := by
  change o.Q u - o.P (o.Q u) = o.Q u
  rw [project,orthogonal,zero_smul,sub_zero]

lemma q_symmetric (u v : E) : ⟪o.Q u,v⟫_ℂ = ⟪u,o.Q v⟫_ℂ := by
  change ⟪u - o.P u,v⟫_ℂ = ⟪u,v - o.P v⟫_ℂ
  rw [inner_sub_left,inner_sub_right,symmetric]

lemma commute (U : Op E) (h : U o.Ω = o.Ω)
    (hu : ∀ v, ⟪U o.Ω,U v⟫_ℂ = ⟪o.Ω,v⟫_ℂ) (v : E) : U (o.Q v) = o.Q (U v) := by
  change U (v - o.P v) = U v - o.P (U v)
  rw [map_sub,project,project,_root_.map_smul,h]
  simpa only [h] using congrArg (fun c : ℂ => U v - c • o.Ω) (hu v).symm

def slot (b : Bool) (u : E) := if b then o.P u else u

/-- The left word is represented by the bra vector, so its vacuum
coefficient is conjugated by the inner product. -/
lemma expand (u v : E) (T : E →ₗ[ℂ] E) :
    ⟪o.Q u,T (o.Q v)⟫_ℂ =
    (⟪u,T v⟫_ℂ - ⟪o.P u,T v⟫_ℂ) - (⟪u,T (o.P v)⟫_ℂ - ⟪o.P u,T (o.P v)⟫_ℂ) := by
  change ⟪u - o.P u,T (v - o.P v)⟫_ℂ = _
  rw [map_sub,inner_sub_right,inner_sub_left,inner_sub_left]

end State

variable {n : ℕ} {m : ℝ} {S : Sector m}
abbrev Dist (n : ℕ) := SchwartzMap (Bundle n) ℂ →L[ℂ] ℂ

/-- The left momentum is the second coordinate in the ordered phase. -/
def leftSet (S : Sector m) (n : ℕ) : Set (Bundle n) :=
  {p | p.1.2 ∈ S.states ∧ ∀ i, forward (p.2 i)}

def rightSet (S : Sector m) (n : ℕ) : Set (Bundle n) :=
  {p | p.1.1 ∈ S.states ∧ ∀ i, forward (p.2 i)}

def both (S : Sector m) (n : ℕ) := leftSet S n ∩ rightSet S n

lemma internal_closed (n : ℕ) : IsClosed {p : Bundle n | ∀ i, forward (p.2 i)} := by
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  unfold forward
  exact isClosed_le (by fun_prop) (by fun_prop)

lemma spectral : Spectral S (both S n) :=
  fun _ hz => ⟨hz.2.1,hz.1.1,hz.1.2⟩

/-- A true flag inserts the vacuum projector in that slot. Each
single-gap support condition is required before centering the other gap. -/
structure Blocks (S : Sector m) (n : ℕ) where
  W : Bool → Bool → Dist n
  left : ∀ b, Carriers.OnCompact (leftSet S n) (W false b - W true b)
  right : ∀ b, Carriers.OnCompact (rightSet S n) (W b false - W b true)

namespace Blocks
variable (T : Blocks S n)

def centered : Dist n :=
  (T.W false false - T.W true false) - (T.W false true - T.W true true)

lemma joint (hc : IsClosed S.states) : Carried (both S n) T.centered := by
  have hl : IsClosed (leftSet S n) :=
    (hc.preimage (show Continuous (fun p : Bundle n => p.1.2) by fun_prop)).inter
      (internal_closed n)
  have hr : IsClosed (rightSet S n) :=
    (hc.preimage (show Continuous (fun p : Bundle n => p.1.1) by fun_prop)).inter
      (internal_closed n)
  apply Carriers.inter _ _ hl hr
  · intro f hcomp hf
    rw [centered,ContinuousLinearMap.sub_apply,T.left false f hcomp hf,T.left true f hcomp hf,sub_zero]
  · have he : T.centered = (T.W false false - T.W false true) -
        (T.W true false - T.W true true) := by unfold centered; abel
    rw [he]
    intro f hcomp hf
    rw [ContinuousLinearMap.sub_apply,T.right false f hcomp hf,T.right true f hcomp hf,sub_zero]

end Blocks

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

lemma integrate (g : C(Y,SchwartzMap (Bundle n) ℂ)) (W : Dist n) :
    Integrable (fun y => W (g y)) μ :=
  (W.continuous.comp g.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma four_terms (o : State E) (u v : E) (M : E →ₗ[ℂ] E)
    (T : Blocks S n) (g : C(Y,SchwartzMap (Bundle n) ℂ))
    (h : ∀ i j, ⟪o.slot i u,M (o.slot j v)⟫_ℂ = ∫ y, T.W i j (g y) ∂μ) :
    ⟪o.Q u,M (o.Q v)⟫_ℂ = ∫ y, T.centered (g y) ∂μ := by
  have hi := fun i j => integrate μ g (T.W i j)
  have hd (b : Bool) : ⟪u,M (o.slot b v)⟫_ℂ - ⟪o.P u,M (o.slot b v)⟫_ℂ =
      ∫ y, (T.W false b - T.W true b) (g y) ∂μ := by
    simp only [ContinuousLinearMap.sub_apply,integral_sub (hi false b) (hi true b),
      ← h,State.slot,Bool.false_eq_true,if_false,if_true]
  rw [o.expand]
  exact (congrArg₂ (· - ·) (hd false) (hd true)).trans
    (integral_sub (integrate μ g (T.W false false - T.W true false))
      (integrate μ g (T.W false true - T.W true true))).symm

def allMomenta (n : ℕ) : Set (Bundle n) := {p | cone p}

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma uncentered_test (G : Geometry Y n) {s : ℝ} (h5 : 5 ≤ s) (x : Space3) :
    ∃ g : C(Y,SchwartzMap (Bundle n) ℂ), Matches G (allMomenta n) s x g := by
  apply full_test (m := 0) G (fun _ h => h) _ h5 x
  intro p hp
  have h (z : Profile.Four) (hz : forward z) : (0:ℝ)^2 + z.2.1^2 ≤ z.1^2 := by
    have he := (norm_fst_le z.2).trans hz
    rw [Real.norm_eq_abs] at he
    simpa using pow_le_pow_left (abs_nonneg _) he 2
  exact ⟨hp.1,hp.2.1,h _ hp.1,h _ hp.2.1⟩

/-- The four uncentered matrix elements use a common test on the whole
forward cone. No test supported away from zero is required. -/
inductive Input (S : Sector m) (o : State E) (f : ℝ → Space3 → ℂ) : Prop where
  | mk {n : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
      [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
      (G : Geometry Y n) (T : Blocks S n)
      (raw : ∀ᶠ s in atTop, ∀ x, ∃ (u v : E) (M : E →ₗ[ℂ] E),
        f s x = ⟪o.Q u,M (o.Q v)⟫_ℂ ∧
        ∀ g : C(Y,SchwartzMap (Bundle n) ℂ), Matches G (allMomenta n) s x g →
        ∀ i j, ⟪o.slot i u,M (o.slot j v)⟫_ℂ = ∫ y, T.W i j (g y) ∂μ) : Input S o f

lemma Input.ordered {o : State E} {f : ℝ → Space3 → ℂ} (U : Input S o f)
    (hm : 0 ≤ m) (hc : IsClosed S.states) : Ordered S f := by
  cases U with
  | @mk n Y _ _ _ _ μ _ G T raw =>
    apply Ordered.of_pointwise G μ T.centered (T.joint hc) spectral
    filter_upwards [raw,eventually_ge_atTop (5 : ℝ)] with s hr h5 x
    obtain ⟨u,v,M,hf,h⟩ := hr x
    obtain ⟨g,hg⟩ := uncentered_test G h5 x
    refine ⟨fun y => T.centered (g y),hf.trans (four_terms μ o u v M T g (h g hg)),?_⟩
    intro y
    exact ⟨g y,rfl,fun z hz => hg y z ((spectral_cone hm spectral).1 z hz)⟩

structure Data (S : Sector m) (o : State E) (a : ℝ → C(Space3,ℂ)) extends Kernel where
  v : Fin 3 → ℝ → Space3 → ℂ
  source : ∀ j, Input S o (v j)
  identity : ∀ᶠ s in atTop, ∀ x, a s x = -Complex.I * ∑ j, ↑(Pairing.vec x j) * v j s x

def Data.toIntervals {o : State E} {a : ℝ → C(Space3,ℂ)} (T : Data S o a)
    (hm : 0 ≤ m) (hc : IsClosed S.states) :
    Intervals.Data S a := ⟨T.toKernel,T.v,fun j => (T.source j).ordered hm hc,T.identity⟩

end
end SpinGap.Vacuum

namespace SpinGap.Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem vacuum_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (S : Spectrum.Sector m) (hc : IsClosed S.states) (o : Vacuum.State H)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Vacuum.Data S o a)) :
    D/2 ≤ m := by
  apply interval_gap (E := E) hm hd S
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toIntervals hm hc⟩⟩
end SpinGap.Operator

#print axioms SpinGap.Vacuum.State.symmetric
#print axioms SpinGap.Vacuum.State.idempotent
#print axioms SpinGap.Vacuum.State.annihilate
#print axioms SpinGap.Vacuum.State.orthogonal
#print axioms SpinGap.Vacuum.State.q_idempotent
#print axioms SpinGap.Vacuum.State.q_symmetric
#print axioms SpinGap.Vacuum.State.commute
#print axioms SpinGap.Vacuum.State.expand
#print axioms SpinGap.Vacuum.Blocks.joint
#print axioms SpinGap.Vacuum.four_terms
#print axioms SpinGap.Vacuum.uncentered_test
#print axioms SpinGap.Vacuum.Input.ordered
#print axioms SpinGap.Vacuum.Data.toIntervals
#print axioms SpinGap.Operator.vacuum_gap
