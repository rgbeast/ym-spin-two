import Operator

open Complex Set Filter Topology
open MeasureTheory hiding map_smul
namespace SpinGap.Operator
open Modes
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D L σ ω : ℝ} {K : Type} [TopologicalSpace K] [CompactSpace K] {M : Modes D K}

abbrev Interval (L : ℝ) := ↥(Icc (-L) L)

def lengthMeasure (L : ℝ) : Measure (Interval L) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

instance (R : ℝ) : IsFiniteMeasure (lengthMeasure R) where
  measure_univ_lt_top := by
    rw [lengthMeasure,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top

lemma slab_int (f : C(Interval L, ℂ)) : Integrable f (lengthMeasure L) :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)

def slabIntegral (L : ℝ) : C(Interval L, ℂ) →L[ℂ] ℂ :=
  let F : C(Interval L, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ t, f t ∂lengthMeasure L
      map_add' := fun f g => integral_add (slab_int f) (slab_int g)
      map_smul' := fun c f => integral_smul c f }
  F.mkContinuous ((lengthMeasure L) univ).toReal (by
    intro f
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm))

def restrictPhase (j : C(Interval L,K)) : C(K,ℂ) →L[ℂ] C(Interval L,ℂ) where
  toFun g := g.comp j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := j.continuous_comp_left

def slabFunctional (j : C(Interval L,K)) :
    C(Interval L,ℂ) →L[ℂ] (C(K,ℂ) →L[ℂ] ℂ) :=
  let F := LinearMap.mk₂ ℂ
    (fun (f : C(Interval L,ℂ)) (g : C(K,ℂ)) => slabIntegral L (f * restrictPhase j g))
    (by intros; dsimp only; rw [add_mul,map_add])
    (by
      intro c f g
      rw [← map_smul]
      apply congrArg (slabIntegral L)
      exact ContinuousMap.ext fun t => mul_assoc _ _ _)
    (by intros; dsimp only; rw [map_add,mul_add,map_add])
    (by
      intro c f g
      dsimp only
      rw [map_smul,← map_smul (slabIntegral L)]
      apply congrArg (slabIntegral L)
      exact ContinuousMap.ext fun t => mul_left_comm _ _ _)
  F.mkContinuous₂ ‖slabIntegral L‖ (by
    intro f g
    change ‖slabIntegral L (f * restrictPhase j g)‖ ≤ _
    rw [mul_assoc]
    apply ((slabIntegral L).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_mul_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact ((restrictPhase j g).norm_le (norm_nonneg _)).mpr
      fun t => g.norm_coe_le_norm (j t))

def slabValues (L : ℝ) (a : C(Space3,ℂ)) : C(Plane, C(Interval L,ℂ)) :=
  (show C(Plane × Interval L,ℂ) from
    ⟨fun p => a (p.2.val,p.1),a.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prod_mk continuous_fst)⟩).curry

def slabCore (j : C(Interval L,K)) (a : C(Space3,ℂ)) (y : Plane) :=
  slabFunctional j (slabValues L a y)

lemma slab_cont (j : C(Interval L,K)) (a : C(Space3,ℂ)) : Continuous (slabCore j a) :=
  (slabFunctional j).continuous.comp (slabValues L a).continuous

lemma slab_norm (j : C(Interval L,K)) (a : C(Space3,ℂ)) (y : Plane) {B : ℝ}
    (hb : 0 ≤ B) (ha : ∀ t ∈ Icc (-L) L, ‖a (t,y)‖ ≤ B) :
    ‖slabCore j a y‖ ≤ ‖slabFunctional j‖ * B := by
  apply ((slabFunctional j).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((slabValues L a y).norm_le hb).mpr fun t => ha t t.property

lemma slab_eval (j : C(Interval L,K)) (hj : ∀ t, M.freq (j t) = t.val)
    (a : C(Space3,ℂ)) (y : Plane) (q : ℝ) :
    slabCore j a y (M.wave q) = ∫ t in Icc (-L) L, oscillate a q (t,y) := by
  rw [← integral_subtype_comap measurableSet_Icc (fun t : ℝ => oscillate a q (t,y))]
  change (∫ t : Interval L, a (t.val,y) * M.wave q (j t) ∂lengthMeasure L) = _
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [Modes.wave_eval, hj]
  unfold oscillate
  dsimp only
  congr 2
  ring

def centerNode (hL : 0 < L) : C(Interval L,Box) where
  toFun t := (⟨t.val/L, (le_div_iff₀ hL).mpr (by simpa using t.property.1),
    (div_le_iff₀ hL).mpr (by simpa using t.property.2)⟩, ⟨0,by norm_num⟩)
  continuous_toFun := ((continuous_subtype_val.div_const L).subtype_mk _).prod_mk
    continuous_const

lemma center_freq (hd : 0 < D) (hL : 0 < L) (t : Interval L) :
    (rectangular hd L).freq (centerNode hL t) = t.val := by
  change L * (t.val/L) = _
  exact mul_div_cancel₀ _ hL.ne'

lemma shift_right (f : ℝ → ℂ) (L : ℝ) :
    (∫ t in Ioi (0:ℝ), f (L+t)) = ∫ t in Ioi L, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi L).indicator f) L]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp [indicator_apply]

lemma split_three (f : ℝ → ℂ) (h : Integrable f) (hl : 0 < L) :
    (∫ t in Icc (-L) L, f t) + (∫ t in Ioi (0:ℝ), f (L+t)) +
    (∫ t in Ioi (0:ℝ), f (-(L+t))) = ∫ t, f t := by
  rw [shift_right,shift_right (fun t => f (-t)),integral_comp_neg_Ioi,
    integral_Icc_eq_integral_Ioc]
  have hd : Disjoint (Ioc (-L) L) (Ioi L) := by
    exact disjoint_left.mpr (fun _ h1 h2 => (not_lt.mpr h1.2) h2)
  have he : Ioc (-L) L ∪ Ioi L = Ioi (-L) := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h1,_⟩|h1) <;> linarith
    · intro h1
      exact (le_or_gt t L).imp_left (fun h2 => ⟨h1,h2⟩)
  rw [← integral_union hd measurableSet_Ioi h.integrableOn h.integrableOn,he]
  simpa only [compl_Ioi] using integral_add_compl (s := Ioi (-L)) measurableSet_Ioi h

omit [CompleteSpace E] in
lemma ray_point {u v : ℝ → E} {A : E} (t q : ℝ) :
    (innerSL ℂ A (u t + t • v t)) * Complex.exp (-I * q * (↑(ω + σ*t) : ℂ)) =
    Chart.phase ω q * innerSL ℂ A (modulate (I * σ * q) u t +
      t • modulate (I * σ * q) v t) := by
  unfold modulate Chart.phase lap
  rw [smul_comm t (_ : ℂ), ← smul_add, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (innerSL ℂ A _),
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma ray_integral {a : Space3 → ℂ} {y : Plane} {A : E} {u v : ℝ → E} {T : Op E}
    (hu : Heat T u) (hv : Heat T v)
    (ha : ∀ t : ℝ, 0 < t → a (ω+σ*t,y) = innerSL ℂ A (u t + t • v t))
    (q : ℝ) :
    Chart.ray ω σ q A u v =
      ∫ t in Ioi (0:ℝ), oscillate a q (ω+σ*t,y) := by
  let c := I * σ * q
  have hc : c.re = 0 := by simp [c,mul_re,mul_im]
  have h1 := mod_int hc hu.cont hu.orbit.int0
  have h2 : IntegrableOn (fun t : ℝ => t • modulate c v t) (Ioi 0) := by
    have he : (fun t : ℝ => t • modulate c v t) =
        modulate c (fun t : ℝ => t • v t) :=
      funext fun t => smul_comm t (lap c t) (v t)
    rw [he]
    exact mod_int hc (continuous_id.smul hv.cont) hv.orbit.int1
  unfold Chart.ray
  have h3 : IntegrableOn (fun t : ℝ => modulate c u t + t • modulate c v t) (Ioi 0) := h1.add h2
  rw [← integral_add h1 h2, ← (innerSL ℂ A).integral_comp_comm h3,
    ← smul_eq_mul, ← integral_smul]
  apply integral_congr_ae
  dsimp only
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold oscillate
  rw [ha t ht, smul_eq_mul]
  exact (ray_point (σ := σ) (ω := ω) (A := A) (u := u) (v := v) t q).symm

/-- Integrability follows from the far-field bound and local continuity. -/
lemma spatial_integrable (hd : 0 < D) {C R : ℝ} (hc : 0 ≤ C)
    (a : C(Space3,ℂ))
    (h : ∀ x, R ≤ ‖x‖ → ‖a x‖ ≤ C * (‖x‖ * Real.exp (-(D*‖x‖)))) :
    Integrable a dx := by
  let n := FiniteDimensional.finrank ℝ Space3 + 1
  have hi : Integrable (weight n) dx := by
    apply integrable_one_add_norm
    dsimp [n]
    exact_mod_cast Nat.lt_succ_self _
  obtain ⟨r,hr⟩ := eventually_atTop.1 (tail_weight hd n)
  let U := Metric.closedBall (0 : Space3) (max R r)
  have hU : IntegrableOn a U dx :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) a.continuous.continuousOn
  have hV : IntegrableOn a Uᶜ dx := by
    apply ((hi.const_mul C).integrableOn (s := Uᶜ)).mono' a.continuous.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (s := Uᶜ) measurableSet_closedBall.compl]
      with x hx
    have hh : max R r < ‖x‖ := by
      simpa [U,Metric.mem_closedBall] using hx
    have h1 := (le_max_left R r).trans hh.le
    have h2 := (le_max_right R r).trans hh.le
    apply (h x h1).trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply (hr _ h2).trans
    apply mul_le_of_le_one_left (weight_pos n x).le
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact integrableOn_univ.mp (by simpa using hU.union hV)

/-- Pointwise data contain no longitudinal Fourier integral. -/
structure Pointwise (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : Modes D K) (a : ℝ → C(Space3,ℂ)) where
  radius : ℝ
  pos : 0 < radius
  node : C(Interval radius,K)
  freq : ∀ t, M.freq (node t) = t.val
  plus : Branch E M 1 radius
  minus : Branch E M (-1) (-radius)
  right : ∀ᶠ s in atTop, ∀ y ∈ square s, ∀ t : ℝ, 0 < t →
    a s (radius+t,y) = innerSL ℂ (plus.A s) (plus.u s y t + t • plus.v s y t)
  left : ∀ᶠ s in atTop, ∀ y ∈ square s, ∀ t : ℝ, 0 < t →
    a s (-(radius+t),y) = innerSL ℂ (minus.A s) (minus.u s y t + t • minus.v s y t)
  local_bound : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ s in atTop,
    ∀ x : Space3, ‖x‖ ≤ radius → ‖a s x‖ ≤ C*s^n
  far : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ x : Space3, radius ≤ ‖x‖ →
    ‖a s x‖ ≤ C * (‖x‖ * Real.exp (-(D*‖x‖)))

namespace Pointwise

variable {a : ℝ → C(Space3,ℂ)} (p : Pointwise E M a)

omit [CompactSpace K] in
include p in
lemma spatial (hd : 0 < D) : Spatial D (fun s => ⇑(a s)) := by
  obtain ⟨B,hb,h⟩ := p.far
  exact ⟨h.mono (fun s hs => spatial_integrable hd hb (a s) hs), B, p.radius, hb, h⟩

lemma core_bound (hd : 0 < D) :
    ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ y ∈ square s,
      ‖slabCore p.node (a s) y‖ ≤ B*s^n := by
  obtain ⟨C,n,hc,hnear⟩ := p.local_bound
  obtain ⟨F,hf,hfar⟩ := p.far
  let j := max n 2
  refine ⟨‖slabFunctional p.node‖*(C+F),j,by positivity,?_⟩
  filter_upwards [hnear,hfar,large_square p.radius,eventually_ge_atTop (1:ℝ)]
    with s h1 h2 h3 hs y hy
  rw [mul_assoc]
  apply slab_norm _ _ _ (by positivity)
  intro t ht
  by_cases h : ‖(t,y)‖ ≤ p.radius
  · exact (h1 _ h).trans (mul_le_mul (le_add_of_nonneg_right hf)
      (pow_le_pow_right hs (le_max_left n 2)) (by positivity) (by positivity))
  have hty : ‖(t,y)‖ ≤ s^2 := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact max_le ((abs_le.mpr ht).trans h3) (max_le (abs_le.mpr hy.1) (abs_le.mpr hy.2))
  apply (h2 _ (le_of_not_ge h)).trans
  apply mul_le_mul (le_add_of_nonneg_left hc) _ (by positivity) (by positivity)
  apply le_trans _ (hty.trans (pow_le_pow_right hs (le_max_right n 2)))
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))

lemma split_eq (hd : 0 < D) :
    ∀ᶠ s in atTop, ∀ q : ℝ, ∀ᵐ y ∂du.restrict (square s),
      slabCore p.node (a s) y (M.wave q) + p.plus.signal s y q + p.minus.signal s y q =
        ∫ t : ℝ, oscillate (a s) q (t,y) := by
  filter_upwards [(p.spatial hd).integrable,p.plus.heat,p.minus.heat,p.right,p.left]
    with s ha hp hm hr hl q
  have hi : Integrable (oscillate (a s) q) dx := by
    apply ha.norm.mono'
    · exact ((a s).continuous.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_fst)))).aestronglyMeasurable
    exact ae_of_all _ fun x => (phase_norm _ _ _).le
  filter_upwards [ae_restrict_mem (square_meas s),ae_restrict_of_ae hi.prod_left_ae]
    with y hy hiy
  have hright := ray_integral (σ := 1) (ω := p.radius) (a := a s) (y := y)
    (A := p.plus.A s) (hp y hy).1 (hp y hy).2
    (fun t ht => by simpa using hr y hy t ht) q
  have hleft := ray_integral (σ := -1) (ω := -p.radius) (a := a s) (y := y)
    (A := p.minus.A s) (hm y hy).1 (hm y hy).2
    (fun t ht => by simpa [neg_add,add_comm] using hl y hy t ht) q
  unfold Branch.signal
  rw [slab_eval _ p.freq,hright,hleft]
  simpa only [one_mul, neg_one_mul,neg_add,add_comm] using
    split_three (fun t => oscillate (a s) q (t,y)) hiy p.pos

def toSplit (hd : 0 < D) : Split E M (fun s => ⇑(a s)) where
  radius := p.radius
  pos := p.pos
  plus := p.plus
  minus := p.minus
  core s := slabCore p.node (a s)
  cont := Eventually.of_forall fun _ => slab_cont _ _
  bound := p.core_bound hd
  split := p.split_eq hd

end Pointwise

theorem pointwise_gap {m : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)) (M : Modes D K),
      b < m + δ ∧ Nonempty (Pointwise E M a) ∧ Rates m b (fun s => ⇑(a s))) :
    D/2 ≤ m := by
  apply operator_gap (E := E) (K := K) hm hd
  intro δ hδ
  obtain ⟨b,a,M,hb,⟨p⟩,hr⟩ := words δ hδ
  exact ⟨b,_,M,hb,p.spatial hd,⟨p.toSplit hd⟩,hr⟩

#print axioms slab_eval
#print axioms ray_integral
#print axioms Pointwise.spatial
#print axioms Pointwise.toSplit
#print axioms pointwise_gap

/- The projected squared norm is bounded by a matrix element
    of a contraction in the original quantization. -/
omit [CompleteSpace E] in
lemma reflection_norm {A W : E} {V : Op E} (hv : ‖V‖ ≤ 1)
    (h : ‖innerSL ℂ A A‖ ≤ ‖innerSL ℂ W (V W)‖) : ‖A‖ ≤ ‖W‖ := by
  have h1 : ‖innerSL ℂ A A‖ = ‖A‖^2 := by
    change ‖inner A A (𝕜 := ℂ)‖ = _
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  have h2 : ‖V W‖ ≤ ‖W‖ :=
    (V.le_opNorm W).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  rw [h1] at h
  have h3 : ‖innerSL ℂ W (V W)‖ ≤ ‖W‖ * ‖V W‖ := norm_inner_le_norm _ _
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg W), norm_nonneg W]

/-- Space-time input in a single orientation. The amplitude is already
    contracted with the position vector. No integrals occur here. -/
structure Face (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : ℝ) where
  T : Op E
  sa : IsSelfAdjoint T
  bound : ‖T‖ * D ≤ 1
  U : ℝ → Op E
  init : U 0 = 1
  cont : ∀ b, Continuous (fun t => U t b)
  deriv : ∀ b t, 0 < t → HasDerivAt (fun r => T (U r b)) (-(U t b)) t
  decay : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ Real.exp (-(D*t))
  A : ℝ → E
  W : E
  V : ℝ → Op E
  reflect : ∀ᶠ s in atTop, ‖V s‖ ≤ 1 ∧
    ‖innerSL ℂ (A s) (A s)‖ ≤ ‖innerSL ℂ W (V s W)‖
  B : C(Plane,E)
  C : C(Plane,E)
  coef : ∃ F : ℝ, 0 ≤ F ∧ ∀ y, ‖B y‖ ≤ F*(1+‖y‖) ∧ ‖C y‖ ≤ F

namespace Face

variable (f : Face E D)

def value (s : ℝ) (y : Plane) (t : ℝ) :=
  innerSL ℂ (f.A s) (f.U t (f.B y) + t • f.U t (f.C y))

lemma heat (hd : 0 < D) (b : E) : Heat f.T (fun t => f.U t b) := by
  refine ⟨f.cont b,fun t ht => f.deriv b t ht,‖b‖,D,hd,?_⟩
  intro t ht
  rw [mul_comm]
  exact ((f.U t).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (f.decay t ht.le) (norm_nonneg _))

def branch [Nontrivial E] (hd : 0 < D) (L σ ω : ℝ)
    (hs : |σ| = 1) (he : σ*L = ω) :
    Branch E (rectangular hd L) σ ω where
  T := f.T
  chart := he ▸ from_bound hd L hs f.sa f.bound
  A := f.A
  u _ y t := f.U t (f.B y)
  v _ y t := f.U t (f.C y)
  heat := Eventually.of_forall fun _ y _ => ⟨f.heat hd _,f.heat hd _⟩
  cont := Eventually.of_forall fun _ => by
    simp only [f.init,ContinuousLinearMap.one_apply]
    exact ⟨f.B.continuous,f.C.continuous⟩
  bound := by
    obtain ⟨F,hF,h⟩ := f.coef
    refine ⟨max F ‖f.W‖,hF.trans (le_max_left _ _),?_⟩
    filter_upwards [f.reflect] with s h1
    refine ⟨(reflection_norm h1.1 h1.2).trans (le_max_right _ _),?_⟩
    intro y _
    simp only [f.init, ContinuousLinearMap.one_apply]
    have hb := mul_le_mul_of_nonneg_right (le_max_left F ‖f.W‖)
      (by positivity : 0 ≤ 1+‖y‖)
    exact ⟨(h y).1.trans hb, (h y).2.trans
      ((le_mul_of_one_le_right hF (by simp : 1 ≤ 1+‖y‖)).trans hb)⟩

lemma far (hL : 0 < L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ (r : ℝ) (y : Plane),
      L ≤ r → ‖y‖ ≤ r →
      ‖f.value s y (r-L)‖ ≤ B * (r * Real.exp (-(D*r))) := by
  obtain ⟨F,hF,h⟩ := f.coef
  refine ⟨‖f.W‖ * Real.exp (D*L) * F * (L⁻¹ + 2),by positivity,?_⟩
  filter_upwards [f.reflect] with s hs r y hr hy
  have ht := sub_nonneg.mpr hr
  have hu (b : E) : ‖f.U (r-L) b‖ ≤ Real.exp (-(D*(r-L))) * ‖b‖ :=
    ((f.U _).le_opNorm b).trans (mul_le_mul_of_nonneg_right (f.decay _ ht) (norm_nonneg _))
  have hsum : ‖f.U (r-L) (f.B y) + (r-L) • f.U (r-L) (f.C y)‖ ≤
      Real.exp (-(D*(r-L))) * (F * ((1+‖y‖)+(r-L))) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,_root_.abs_of_nonneg ht]
    apply le_trans (add_le_add ((hu _).trans (mul_le_mul_of_nonneg_left
      (h y).1 (Real.exp_pos _).le)) (mul_le_mul_of_nonneg_left
      ((hu _).trans (mul_le_mul_of_nonneg_left (h y).2 (Real.exp_pos _).le)) ht))
    exact le_of_eq (by ring)
  have haux : (1+‖y‖)+(r-L) ≤ (L⁻¹+2)*r := by
    have h1 : 1 ≤ L⁻¹*r := by rw [← div_eq_inv_mul,le_div_iff₀ hL]; linarith
    linarith
  apply (norm_inner_le_norm (𝕜 := ℂ) (f.A s) _).trans
  apply le_trans (mul_le_mul (reflection_norm hs.1 hs.2) hsum (norm_nonneg _) (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left haux hF) (Real.exp_pos _).le) (norm_nonneg _))
  rw [show -(D*(r-L)) = D*L + -(D*r) by ring,Real.exp_add]
  exact le_of_eq (by ring)

end Face

abbrev Direction := Fin 3 × Bool

def position (d : Direction) (r : ℝ) (y : Plane) : Space3 :=
  let t := if d.2 then r else -r
  if d.1 = 0 then (t,y) else if d.1 = 1 then (y.1,t,y.2) else (y.1,y.2,t)

lemma face_cover (x : Space3) :
    ∃ (d : Direction) (y : Plane), ‖y‖ ≤ ‖x‖ ∧ position d ‖x‖ y = x := by
  obtain ⟨u,v,w⟩ := x
  simp only [Prod.norm_def,Real.norm_eq_abs]
  have sign (a : ℝ) : ∃ b : Bool, (if b then |a| else -|a|) = a := by
    rcases le_total 0 a with h|h
    · exact ⟨true,_root_.abs_of_nonneg h⟩
    · exact ⟨false,by simp [_root_.abs_of_nonpos h]⟩
  rcases le_total (max |v| |w|) |u| with h|h
  · obtain ⟨b,hb⟩ := sign u
    refine ⟨(0,b),(v,w),?_,?_⟩
    · simp [max_eq_left h,h]
    · simp [position,max_eq_left h,hb]
  rw [max_eq_right h]
  rcases le_total |w| |v| with g|g
  · obtain ⟨b,hb⟩ := sign v
    rw [max_eq_left g] at h ⊢
    refine ⟨(1,b),(u,w),max_le h g,?_⟩
    simp [position,hb]
  · obtain ⟨b,hb⟩ := sign w
    rw [max_eq_right g] at h ⊢
    refine ⟨(2,b),(u,v),max_le h g,?_⟩
    simp [position,hb]

structure Reflected (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (D : ℝ) (a : ℝ → C(Space3,ℂ)) where
  radius : ℝ
  pos : 0 < radius
  side : Direction → Face E D
  local_bound : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ s in atTop,
    ∀ x : Space3, ‖x‖ ≤ radius → ‖a s x‖ ≤ C*s^n
  insert : ∀ᶠ s in atTop, ∀ d : Direction, ∀ y : Plane, ∀ t : ℝ, 0 ≤ t →
    a s (position d (radius+t) y) = (side d).value s y t

namespace Reflected
variable {a : ℝ → C(Space3,ℂ)} (f : Reflected E D a)

lemma far :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ∀ x : Space3, f.radius ≤ ‖x‖ →
      ‖a s x‖ ≤ B * (‖x‖ * Real.exp (-(D*‖x‖))) := by
  choose C hc h using fun d => (f.side d).far f.pos
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B,(hc (0,true)).trans (hB (mem_range_self _)),?_⟩
  filter_upwards [f.insert,eventually_all.mpr h] with s hi hh x hx
  obtain ⟨d,y,hy,hy'⟩ := face_cover x
  have he := hi d y (‖x‖ - f.radius) (sub_nonneg.mpr hx)
  rw [add_sub_cancel,hy'] at he
  rw [he]
  exact (hh d _ y hx hy).trans (mul_le_mul_of_nonneg_right
    (hB (mem_range_self d)) (by positivity))

def pointwise [Nontrivial E] (hd : 0 < D) :
    Pointwise E (rectangular hd f.radius) a where
  radius := f.radius
  pos := f.pos
  node := centerNode f.pos
  freq := center_freq hd f.pos
  plus := (f.side (0,true)).branch hd f.radius 1 f.radius (by norm_num) (one_mul _)
  minus := (f.side (0,false)).branch hd f.radius (-1) (-f.radius)
    (by norm_num) (neg_one_mul _)
  right := by
    filter_upwards [f.insert] with s h y _ t ht
    exact h (0,true) y t ht.le
  left := by
    filter_upwards [f.insert] with s h y _ t ht
    exact h (0,false) y t ht.le
  local_bound := f.local_bound
  far := f.far

end Reflected

theorem reflected_gap [Nontrivial E] {m : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧ Rates m b (fun s => ⇑(a s))) :
    D/2 ≤ m := by
  apply pointwise_gap (E := E) (K := Box) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,⟨f⟩,hr⟩ := words δ hδ
  exact ⟨b,a,_,hb,⟨f.pointwise hd⟩,hr⟩

#print axioms reflection_norm
#print axioms Reflected.far
#print axioms reflected_gap
end
end SpinGap.Operator
