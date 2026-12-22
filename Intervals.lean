import Residual

open Set Filter Topology MeasureTheory
namespace SpinGap.Intervals
noncomputable section
open Profile Pairing Reduction Residual Spectrum ContinuousLinearMap

abbrev Bundle (n : ℕ) := Momenta × (Fin n → Four)

variable {n : ℕ} {Y : Type} [TopologicalSpace Y]

/-- Compactly parametrized geometry of a word. The two insertion gaps
are separate from the n internal positive time differences. -/
structure Geometry (Y : Type) [TopologicalSpace Y] (n : ℕ) where
  b : Y → Adjacent
  left : Continuous (fun y => (b y).leftTime)
  right : Continuous (fun y => (b y).rightTime)
  time : Continuous (fun y => (b y).time)
  xL : Continuous (fun y => (b y).leftPos)
  xR : Continuous (fun y => (b y).rightPos)
  ordered : ∀ y, 0 < (b y).leftTime ∧ 0 < (b y).rightTime ∧ |(b y).time| < 1
  gap : Fin n → C(Y,ℝ)
  positive : ∀ i y, 0 < gap i y
  shift : Fin n → C(Y,Space3)
  weight : C(Y,ℂ)

variable (G : Geometry Y n)

def exponent (t : ℝ) (x : Space3) : Form Four :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ↑(-(t*p.1)) + Complex.I * ↑(dot p.2 x)
      map_add' := by intro p q; simp [dot]; ring
      map_smul' := by intro r p; simp [dot,Complex.real_smul]; ring }

lemma exponent_re (t : ℝ) (x : Space3) (p : Four) :
    (exponent t x p).re = -(t*p.1) := by
  change ((↑(-(t*p.1)) : ℂ) + Complex.I * ↑(dot p.2 x)).re = _
  simp

def pair (b : Adjacent) : Form Momenta :=
  (exponent (2+b.leftTime+b.time) b.leftPos).comp (snd ℝ Four Four) +
  (exponent (2+b.rightTime-b.time) (-b.rightPos)).comp (fst ℝ Four Four)

lemma pair_exp (b : Adjacent) (p : Momenta) :
    Complex.exp (pair b p) = b.factor 4 0 p := by
  rw [Adjacent.factor,Complex.real_smul,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  change (↑(-((2+b.leftTime+b.time)*p.2.1)) + Complex.I * ↑(dot p.2.2 b.leftPos)) +
    (↑(-((2+b.rightTime-b.time)*p.1.1)) + Complex.I * ↑(dot p.1.2 (-b.rightPos))) = _
  simp [dot]
  ring

def inside (y : Y) : Form (Fin n → Four) :=
  ∑ i, (exponent (G.gap i y) (G.shift i y)).comp
    (ContinuousLinearMap.proj i : (Fin n → Four) →L[ℝ] Four)

def total (y : Y) : Form (Bundle n) :=
  (pair (G.b y)).comp (fst ℝ Momenta (Fin n → Four)) +
    (inside G y).comp (snd ℝ Momenta (Fin n → Four))

lemma total_eq (y : Y) (p : Bundle n) :
    total G y p = pair (G.b y) p.1 +
      ∑ i, exponent (G.gap i y) (G.shift i y) (p.2 i) := by
  simp [total,inside,ContinuousLinearMap.sum_apply]

lemma exp_cont {t : Y → ℝ} {x : Y → Space3} (ht : Continuous t) (hx : Continuous x)
    (p : Four) : Continuous fun y => exponent (t y) (x y) p := by
  change Continuous fun y => (↑(-(t y*p.1)) : ℂ) + Complex.I * ↑(dot p.2 (x y))
  unfold dot
  fun_prop

lemma continuous_total : Continuous (total G) := by
  apply continuous_clm_apply.mpr
  intro p
  simp_rw [total_eq]
  apply Continuous.add
  · change Continuous (fun y => exponent (2+(G.b y).leftTime+(G.b y).time)
        (G.b y).leftPos p.1.2 + exponent (2+(G.b y).rightTime-(G.b y).time)
        (-(G.b y).rightPos) p.1.1)
    exact (exp_cont ((continuous_const.add G.left).add G.time) G.xL _).add
      (exp_cont ((continuous_const.add G.right).sub G.time) G.xR.neg _)
  · exact continuous_finset_sum _ fun i _ =>
      exp_cont (G.gap i).continuous (G.shift i).continuous _

variable [CompactSpace Y]

lemma uniform_time : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i y, c ≤ G.gap i y := by
  let T := insert (1 : ℝ) (⋃ i, Set.range (G.gap i))
  have ht : IsCompact T :=
    (isCompact_iUnion (fun i => isCompact_range (G.gap i).continuous)).insert 1
  obtain ⟨c,hc,hmin⟩ := ht.exists_isMinOn ⟨1,Set.mem_insert _ _⟩ continuousOn_id
  refine ⟨c,?_,hmin (Set.mem_insert _ _),fun i y =>
    hmin (Set.mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,Set.mem_range_self y⟩))⟩
  rcases Set.mem_insert_iff.mp hc with rfl|h
  · exact zero_lt_one
  obtain ⟨i,y,rfl⟩ := mem_iUnion.mp h
  exact G.positive i y

def forward (p : Four) := ‖p.2‖ ≤ p.1
def cone (p : Bundle n) := forward p.1.1 ∧ forward p.1.2 ∧ ∀ i, forward (p.2 i)

lemma norm_energy {p : Four} (hp : forward p) : ‖p‖ = p.1 := by
  have h := (norm_nonneg p.2).trans hp
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg h,max_eq_left hp]

omit [CompactSpace Y] in
lemma total_re (y : Y) (p : Bundle n) :
    (total G y p).re = -((2+(G.b y).leftTime+(G.b y).time)*p.1.2.1 +
      (2+(G.b y).rightTime-(G.b y).time)*p.1.1.1 +
      ∑ i, G.gap i y * (p.2 i).1) := by
  rw [total_eq,Complex.add_re]
  simp only [pair,ContinuousLinearMap.add_apply,comp_apply,coe_snd',coe_fst',
    Complex.add_re,exponent_re]
  rw [← Complex.reCLM_apply,map_sum]
  simp only [Complex.reCLM_apply,exponent_re,Finset.sum_neg_distrib]
  ring

omit [CompactSpace Y] in
lemma damped {A : Set (Bundle n)} (ha : ∀ p ∈ A, cone p) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hg : ∀ i y, c ≤ G.gap i y)
    (y : Y) : Damped A c (total G y) := by
  intro p hp
  obtain ⟨hr,hl,hi⟩ := ha p hp
  obtain ⟨ht,hu,hv⟩ := G.ordered y
  obtain ⟨h₁,h₂⟩ := (G.b y).positive ht hu hv
  have hL := (norm_nonneg _).trans hl
  have hR := (norm_nonneg _).trans hr
  have hI (i : Fin n) : 0 ≤ (p.2 i).1 := (norm_nonneg _).trans (hi i)
  have hsum : ‖p‖ ≤ p.1.2.1 + p.1.1.1 + ∑ i, (p.2 i).1 := by
    have hn := Finset.sum_nonneg (s := Finset.univ) fun i _ => hI i
    rw [Prod.norm_def,Prod.norm_def,norm_energy hr,norm_energy hl,max_le_iff,max_le_iff]
    refine ⟨⟨by linarith,by linarith⟩,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
    intro i
    rw [norm_energy (hi i)]
    exact (Finset.single_le_sum (f := fun j => (p.2 j).1) (fun j _ => hI j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity))
  rw [total_re,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_left hsum hc.le).trans
  rw [mul_add,mul_add,Finset.mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hc1.trans h₁.le) hL)
    (mul_le_mul_of_nonneg_right (hc1.trans h₂.le) hR))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg i y) (hI i))

omit [CompactSpace Y] in
def internal (y : Y) (p : Bundle n) :=
  G.weight y * ∏ i, Complex.exp (exponent (G.gap i y) (G.shift i y) (p.2 i))

lemma residual {A : Set (Bundle n)} (ha : ∀ p ∈ A, cone p) :
    ∃ H : C(Y,SchwartzMap (Bundle n) ℂ), ∀ y, ∀ z ∈ A, ⇑(H y) =ᶠ[𝓝 z]
      (fun w => internal G y w * (G.b y).factor 4 0 w.1) := by
  obtain ⟨c,hc,hc1,hg⟩ := uniform_time G
  have hd := damped G ha hc hc1 hg
  let H : C(Y,SchwartzMap (Bundle n) ℂ) :=
    ⟨fun y => G.weight y • test hc (total G y) (hd y),
      G.weight.continuous.smul (continuous_test hc (continuous_total G) hd)⟩
  refine ⟨H,?_⟩
  intro y z hz
  filter_upwards [test_near hc (total G y) (hd y) hz] with w hw
  change G.weight y * test hc (total G y) (hd y) w = _
  rw [hw,total_eq,Complex.exp_add,pair_exp,Complex.exp_sum,internal]
  ring

variable {m : ℝ} {S : Sector m} {A : Set (Bundle n)}

def Matches (G : Geometry Y n) (A : Set (Bundle n)) (s : ℝ) (x : Space3)
    (g : C(Y,SchwartzMap (Bundle n) ℂ)) :=
  ∀ y, ∀ z ∈ A, ⇑(g y) =ᶠ[𝓝 z] (fun w => internal G y w * (G.b y).factor s x w.1)

/-- A full test exists, continuously in the smearing parameters, even with
zero internal intervals. -/
lemma full_test (ha : ∀ p ∈ A, cone p)
    (hs : ∀ z ∈ A, z.1 ∈ shell m) {s : ℝ} (h5 : 5 ≤ s) (x : Space3) :
    ∃ g : C(Y,SchwartzMap (Bundle n) ℂ), Matches G A s x g := by
  obtain ⟨H,hH⟩ := residual G ha
  let f := (Waves.family (Waves.base m h5)).F x
  let L := fst ℝ Momenta (Fin n → Four)
  refine ⟨⟨fun y => insertTest L f (H y),
    (insertTest L f).continuous.comp H.continuous⟩,?_⟩
  intro y z hz
  have hh := (L.continuous.tendsto z).eventually (Waves.family_near m h5 (hs z hz))
  filter_upwards [hH y z hz,hh] with w hw he
  change H y w * f w.1 = _
  have he' : f w.1 = Components.plane s x w.1 := he x
  rw [hw,he',(G.b y).split s x,mul_assoc]

def Spectral (S : Sector m) (A : Set (Bundle n)) :=
  ∀ z ∈ A, z.1.1 ∈ S.states ∧ z.1.2 ∈ S.states ∧ ∀ i, forward (z.2 i)

lemma spectral_cone (hm : 0 ≤ m) (hs : Spectral S A) :
    (∀ p ∈ A, cone p) ∧ (∀ p ∈ A, p.1 ∈ shell m) := by
  have h (p) (hp : p ∈ A) := in_shell S hm (hs p hp).1 (hs p hp).2.1
  exact ⟨fun p hp => ⟨(h p hp).1,(h p hp).2.1,(hs p hp).2.2⟩,h⟩

/-- The ordered Laplace identity on continuous test families agreeing
locally with the prescribed product of exponentials. -/
inductive Ordered (S : Sector m) (v : ℝ → Space3 → ℂ) : Prop where
  | mk {n : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
      [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
      (G : Geometry Y n) (W : SchwartzMap (Bundle n) ℂ →L[ℂ] ℂ) (A : Set (Bundle n))
      (hw : Carried A W) (hs : Spectral S A)
      (laplace : ∀ᶠ s in atTop, ∀ x, ∀ g : C(Y,SchwartzMap (Bundle n) ℂ),
        Matches G A s x g → v s x = ∫ y, W (g y) ∂μ) : Ordered S v


omit [CompactSpace Y] in
lemma choice_independent {s : ℝ} {x : Space3} {W : SchwartzMap (Bundle n) ℂ →L[ℂ] ℂ}
    (hw : Carried A W) {g : C(Y,SchwartzMap (Bundle n) ℂ)} (hg : Matches G A s x g)
    (y : Y) (f : SchwartzMap (Bundle n) ℂ)
    (hf : ∀ z ∈ A, ⇑f =ᶠ[𝓝 z]
      (fun w => internal G y w * (G.b y).factor s x w.1)) :
    W f = W (g y) := by
  rw [← sub_eq_zero,← map_sub]
  apply hw
  intro z hz
  filter_upwards [hf z hz,hg y z hz] with w h1 h2
  exact sub_eq_zero.mpr (h1.trans h2.symm)

/-- Pointwise Laplace representatives can be chosen independently at each y. -/
lemma Ordered.of_pointwise {v : ℝ → Space3 → ℂ}
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (W : SchwartzMap (Bundle n) ℂ →L[ℂ] ℂ) (hw : Carried A W) (hs : Spectral S A)
    (h : ∀ᶠ s in atTop, ∀ x, ∃ u : Y → ℂ, v s x = ∫ y, u y ∂μ ∧
      ∀ y, ∃ f : SchwartzMap (Bundle n) ℂ, W f = u y ∧
        ∀ z ∈ A, ⇑f =ᶠ[𝓝 z] (fun w => internal G y w * (G.b y).factor s x w.1)) :
    Ordered S v := by
  apply Ordered.mk μ G W A hw hs
  filter_upwards [h] with s h' x g hg
  obtain ⟨u,he,hu⟩ := h' x
  rw [he]
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨f,hf,hp⟩ := hu y
  exact hf.symm.trans (choice_independent G hw hg y f hp)

set_option maxHeartbeats 1200000 in
lemma Ordered.full {v : ℝ → Space3 → ℂ} (T : Ordered S v) (hm : 0 ≤ m) : Full S v := by
  cases T with
  | @mk n Y _ _ _ _ μ _ G W A hw hs laplace =>
    obtain ⟨ha,hp⟩ := spectral_cone hm hs
    obtain ⟨H,hH⟩ := residual G ha
    refine Full.of_ordered (S := S) (v := v) μ (fst ℝ Momenta (Fin n → Four)) H W A hw
      (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩) G.b (internal G) (by simpa only [coe_fst'] using hH) ?_
    filter_upwards [laplace,eventually_ge_atTop (5 : ℝ)] with s h h5 x
    obtain ⟨g,hg⟩ := full_test G ha hp h5 x
    refine ⟨⇑g,?_,h x g hg⟩
    simpa only [coe_fst'] using (show ∀ y, ∀ z ∈ A, ⇑(g y) =ᶠ[𝓝 z]
      (fun w => internal G y w * (G.b y).factor s x w.1) from hg)

structure Data (S : Sector m) (a : ℝ → C(Space3,ℂ)) extends Kernel where
  v : Fin 3 → ℝ → Space3 → ℂ
  source : ∀ j, Ordered S (v j)
  identity : ∀ᶠ s in atTop, ∀ x, a s x = -Complex.I * ∑ j, ↑(vec x j) * v j s x

def Data.toReduction {a : ℝ → C(Space3,ℂ)} (T : Data S a) (hm : 0 ≤ m) :
    Reduction.Data S a := ⟨T.toKernel,T.v,fun j => (T.source j).full hm,T.identity⟩

end
end SpinGap.Intervals
namespace SpinGap.Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem interval_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (S : Spectrum.Sector m)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Intervals.Data S a)) :
    D/2 ≤ m := by
  apply reduction_gap (E := E) hm hd S
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toReduction hm⟩⟩
end SpinGap.Operator

#print axioms SpinGap.Intervals.pair_exp
#print axioms SpinGap.Intervals.continuous_total
#print axioms SpinGap.Intervals.uniform_time
#print axioms SpinGap.Intervals.total_re
#print axioms SpinGap.Intervals.damped
#print axioms SpinGap.Intervals.residual
#print axioms SpinGap.Intervals.full_test
#print axioms SpinGap.Intervals.spectral_cone
#print axioms SpinGap.Intervals.choice_independent
#print axioms SpinGap.Intervals.Ordered.of_pointwise
#print axioms SpinGap.Intervals.Ordered.full
#print axioms SpinGap.Intervals.Data.toReduction
#print axioms SpinGap.Operator.interval_gap
