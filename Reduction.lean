import Spectrum

open Filter Topology MeasureTheory
namespace SpinGap.Reduction
noncomputable section
open Exchange Spectrum

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (L : P →L[ℝ] Momenta)

abbrev fam : SeminormFamily ℂ Tests (ℕ × ℕ) := SchwartzIntegral.fam

abbrev capN (N : ℕ) := (Finset.Iic (0,N)).sup fam

set_option maxHeartbeats 950000 in
lemma pull_bound (f : Tests) (N i : ℕ) (hi : i ≤ N) (z : P) :
    ‖iteratedFDeriv ℝ i (⇑f ∘ L) z‖ ≤ i.factorial * capN N f * ‖L‖^i := by
  apply norm_iteratedFDeriv_comp_le f.smooth' L.contDiff le_top
  · intro j hj
    apply (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j (L z)).trans
    have ht : (0,j) ∈ Finset.Iic (0,N) :=
      Finset.mem_Iic.mpr (show (0,j) ≤ (0,N) from ⟨le_rfl,hj.trans hi⟩)
    change fam (0,j) f ≤ _
    exact Seminorm.le_finset_sup_apply (p := fam) (x := f) ht
  · intro j hj _
    cases j with
    | zero => omega
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ L = fun _ => L from funext fun x => L.fderiv]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero,pow_one]
      | succ j => rw [iteratedFDeriv_succ_const]; simp

lemma pull_growth (f : Tests) : Function.HasTemperateGrowth (⇑f ∘ L) := by
  refine ⟨f.smooth'.comp L.contDiff,fun i => ⟨0,i.factorial * capN i f * ‖L‖^i,fun z => ?_⟩⟩
  simpa only [pow_zero,mul_one] using pull_bound L f i i le_rfl z

/-- Insert a two-momentum test, keeping the damping of all internal momenta. -/
def insertTest (f : Tests) : SchwartzMap P ℂ →L[ℝ] SchwartzMap P ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (pull_growth L f)

lemma insert_value (f : Tests) (h : SchwartzMap P ℂ) (z : P) :
    insertTest L f h z = h z * f (L z) := rfl

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  (H : C(Y,SchwartzMap P ℂ))

lemma uniform_weight (k i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y z, ‖z‖^k * ‖iteratedFDeriv ℝ i (H y) z‖ ≤ B := by
  have hc : Continuous (SchwartzMap.seminorm ℂ k i : SchwartzMap P ℂ → ℝ) :=
    (schwartz_withSeminorms ℂ P ℂ).continuous_seminorm (k,i)
  obtain ⟨b,hb⟩ := (isCompact_range (hc.comp H.continuous)).bddAbove
  exact ⟨max b 0,le_max_right _ _,fun y z =>
    (SchwartzMap.le_seminorm ℂ k i (H y) z).trans
      ((hb (Set.mem_range_self y)).trans (le_max_left _ _))⟩

lemma insert_bound (k j N : ℕ) (hj : j ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f y,
      SchwartzMap.seminorm ℂ k j (insertTest L f (H y)) ≤ C * capN N f := by
  choose B hB hb using uniform_weight H k
  let a := fun i : ℕ => (j.choose i : ℝ) * B i * ((j-i).factorial * ‖L‖^(j-i))
  have ha (i : ℕ) : 0 ≤ a i := by dsimp only [a]; have := hB i; positivity
  refine ⟨∑ i ∈ Finset.range (j+1), a i,Finset.sum_nonneg fun i _ => ha i,?_⟩
  intro f y
  have h0 : 0 ≤ capN N f := apply_nonneg _ _
  apply SchwartzMap.seminorm_le_bound ℂ k j _
    (mul_nonneg (Finset.sum_nonneg fun i _ => ha i) h0)
  intro z
  change ‖z‖^k * ‖iteratedFDeriv ℝ j (fun x => H y x * (⇑f ∘ L) x) z‖ ≤ _
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (H y).smooth'
    (f.smooth'.comp L.contDiff) z (n := j) le_top) (by positivity)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc,mul_left_comm (‖z‖^k)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hb i y z) (by positivity))
    (pull_bound L f N (j-i) ((Nat.sub_le _ _).trans hj) z)
    (norm_nonneg _) (mul_nonneg (by positivity) (hB i))).trans
  exact le_of_eq (by dsimp only [a]; ring)

variable (W : SchwartzMap P ℂ →L[ℂ] ℂ)

lemma uniform_action :
    ∃ (N : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ f y, ‖W (insertTest L f (H y))‖ ≤ B * capN N f := by
  let p := (normSeminorm ℂ ℂ).comp W.toLinearMap
  have hp : Continuous p := W.continuous.norm
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ P ℂ) p hp
  let N := s.sup Prod.snd
  have aux (i : ℕ × ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ f y,
      SchwartzMap.seminorm ℂ i.1 i.2 (insertTest L f (H y)) ≤ B * capN (max i.2 N) f :=
    insert_bound L H _ _ _ (le_max_left _ _)
  choose B hB hb using aux
  refine ⟨N,(C:ℝ) * ∑ i ∈ s, B i,mul_nonneg C.coe_nonneg
    (Finset.sum_nonneg fun i _ => hB i),?_⟩
  intro f y
  have h0 : 0 ≤ capN N f := apply_nonneg _ _
  have ht : ‖W (insertTest L f (H y))‖ ≤
      (C:ℝ) * s.sup (schwartzSeminormFamily ℂ P ℂ) (insertTest L f (H y)) := hc _
  apply ht.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  apply Seminorm.finset_sup_apply_le (mul_nonneg (Finset.sum_nonneg fun i _ => hB i) h0)
  intro i hi
  have hi' : i.2 ≤ N := Finset.le_sup (f := Prod.snd) hi
  have h := hb i f y
  rw [max_eq_right hi'] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := B) (fun k _ => hB k) hi) h0)

variable [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

lemma integrable (f : Tests) : Integrable (fun y => W (insertTest L f (H y))) μ := by
  have hc := W.continuous.comp ((insertTest L f).continuous.comp H.continuous)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def reduce : Tempered :=
  SchwartzMap.mkCLMtoNormedSpace (fun f => ∫ y, W (insertTest L f (H y)) ∂μ)
    (by
      intro f g
      rw [← integral_add (integrable L H W μ f) (integrable L H W μ g)]
      apply integral_congr_ae
      filter_upwards with y
      rw [← map_add]
      apply congrArg W
      ext z
      simp only [insert_value,SchwartzMap.add_apply,mul_add])
    (by
      intro c f
      rw [RingHom.id_apply,← integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      rw [← _root_.map_smul]
      apply congrArg W
      ext z
      simp only [insert_value,SchwartzMap.smul_apply,smul_eq_mul]
      ring)
    (by
      obtain ⟨N,B,hB,h⟩ := uniform_action L H W
      refine ⟨Finset.Iic (0,N),B * (μ Set.univ).toReal,by positivity,?_⟩
      intro f
      apply (norm_integral_le_of_norm_le_const (ae_of_all μ (h f))).trans
      change B * capN N f * _ ≤ B * _ * capN N f
      exact le_of_eq (by ring))

variable {m : ℝ} {A : Set P}

def Carried (A : Set P) (W : SchwartzMap P ℂ →L[ℂ] ℂ) :=
  ∀ g : SchwartzMap P ℂ, (∀ z ∈ A, ⇑g =ᶠ[𝓝 z] (fun _ => 0)) → W g = 0

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma local_action (hw : Carried A W) (f : Tests) (g : SchwartzMap P ℂ) (y : Y)
    (hg : ∀ z ∈ A, ⇑g =ᶠ[𝓝 z] (fun w => H y w * f (L w))) :
    W (insertTest L f (H y)) = W g := by
  rw [← sub_eq_zero,← map_sub]
  apply hw
  intro z hz
  filter_upwards [hg z hz] with w he
  exact sub_eq_zero.mpr he.symm

lemma support (S : Sector m) (hm : 0 ≤ m) (hw : Carried A W)
    (hs : ∀ z ∈ A, (L z).1 ∈ S.states ∧ (L z).2 ∈ S.states) :
    SupportedOn m (reduce L H W μ) := by
  intro f hf
  change (∫ y, W (insertTest L f (H y)) ∂μ) = 0
  apply integral_eq_zero_of_ae
  filter_upwards with y
  apply hw
  intro z hz
  obtain ⟨hl,hr⟩ := hs z hz
  filter_upwards [(hf _ (in_shell S hm hl hr)).comp_tendsto
    (L.continuous.tendsto z)] with w he
  change f (L w) = 0 at he
  rw [insert_value,he,mul_zero]

lemma evaluate (hw : Carried A W) (f : Tests) (g : Y → SchwartzMap P ℂ)
    (hg : ∀ y, ∀ z ∈ A, ⇑(g y) =ᶠ[𝓝 z] (fun w => H y w * f (L w))) :
    reduce L H W μ f = ∫ y, W (g y) ∂μ := by
  change (∫ y, W (insertTest L f (H y)) ∂μ) = _
  apply integral_congr_ae
  exact ae_of_all μ fun y => local_action L H W hw f (g y) y (hg y)

end
end SpinGap.Reduction

namespace SpinGap.Reduction
open Spectrum Pairing

variable {m : ℝ}

/-- Full momentum and smearing spaces can vary with the word and component.
Only the germ of the Laplace test on the centered support is required. -/
inductive Full (S : Sector m) (v : ℝ → Space3 → ℂ) : Prop where
  | of_laplace {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure Y) [IsFiniteMeasure μ]
      (L : P →L[ℝ] Momenta) (H : C(Y,SchwartzMap P ℂ))
      (W : SchwartzMap P ℂ →L[ℂ] ℂ) (A : Set P)
      (hw : Carried A W)
      (hs : ∀ z ∈ A, (L z).1 ∈ S.states ∧ (L z).2 ∈ S.states)
      (laplace : ∀ᶠ s in atTop, ∀ x, ∃ g : Y → SchwartzMap P ℂ,
        (∀ y, ∀ z ∈ A, ⇑(g y) =ᶠ[𝓝 z]
          (fun w => H y w * Components.plane s x (L w))) ∧
        v s x = ∫ y, W (g y) ∂μ) : Full S v

/-- The right gap comes first in the projection, so the insertion contributes
the positive phase with momentum difference first minus second. -/
structure Adjacent where
  leftTime : ℝ
  rightTime : ℝ
  time : ℝ
  leftPos : Space3
  rightPos : Space3

noncomputable def Adjacent.factor (b : Adjacent) (s : ℝ) (x : Space3) (p : Momenta) : ℂ :=
  Real.exp (-(s/2 + b.leftTime + b.time) * p.2.1 -
    (s/2 + b.rightTime - b.time) * p.1.1) •
  Complex.exp (Complex.I * ↑(dot p.2.2 (b.leftPos - x) + dot p.1.2 (x - b.rightPos)))

lemma Adjacent.positive (b : Adjacent) (hl : 0 < b.leftTime) (hr : 0 < b.rightTime)
    (ht : |b.time| < 1) :
    1 < 2 + b.leftTime + b.time ∧ 1 < 2 + b.rightTime - b.time := by
  rw [abs_lt] at ht
  constructor <;> linarith

lemma Adjacent.split (b : Adjacent) (s : ℝ) (x : Space3) (p : Momenta) :
    b.factor s x p = b.factor 4 0 p * Components.plane s x p := by
  have hk : Profile.momentum p = p.1.2 - p.2.2 := rfl
  have hd : dot p.2.2 (b.leftPos - x) + dot p.1.2 (x - b.rightPos) =
      (dot p.2.2 (b.leftPos - 0) + dot p.1.2 (0 - b.rightPos)) +
        dot (Profile.momentum p) x := by
    simp [hk,dot]
    ring
  unfold factor Components.plane
  rw [hd,Complex.ofReal_add,mul_add,Complex.exp_add,smul_mul_assoc,mul_smul_comm,
    smul_smul,← Real.exp_add]
  congr 2
  unfold meanE
  ring

/-- Match the original ordered Laplace factors before removing the shift. -/
lemma Full.of_ordered {S : Sector m} {v : ℝ → Space3 → ℂ}
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (L : P →L[ℝ] Momenta) (H : C(Y,SchwartzMap P ℂ))
    (W : SchwartzMap P ℂ →L[ℂ] ℂ) (A : Set P)
    (hw : Carried A W)
    (hs : ∀ z ∈ A, (L z).1 ∈ S.states ∧ (L z).2 ∈ S.states)
    (b : Y → Adjacent) (internal : Y → P → ℂ)
    (residual : ∀ y, ∀ z ∈ A, ⇑(H y) =ᶠ[𝓝 z]
      (fun w => internal y w * (b y).factor 4 0 (L w)))
    (laplace : ∀ᶠ s in atTop, ∀ x, ∃ g : Y → SchwartzMap P ℂ,
      (∀ y, ∀ z ∈ A, ⇑(g y) =ᶠ[𝓝 z]
        (fun w => internal y w * (b y).factor s x (L w))) ∧
      v s x = ∫ y, W (g y) ∂μ) : Full S v := by
  apply Full.of_laplace μ L H W A hw hs
  filter_upwards [laplace] with s h x
  obtain ⟨g,hg,he⟩ := h x
  refine ⟨g,?_,he⟩
  intro y z hz
  filter_upwards [hg y z hz,residual y z hz] with w h1 h2
  rw [h1,h2,(b y).split s x,mul_assoc]

lemma Full.contract {S : Sector m} {v : ℝ → Space3 → ℂ} (T : Full S v) (hm : 0 ≤ m) :
    ∃ U : Tempered, SupportedOn m U ∧
      ∀ᶠ s in atTop, ∀ x, Components.Represents m s x U (v s x) := by
  cases T with
  | of_laplace μ L H W A hw hs laplace =>
    have hu := support L H W μ S hm hw hs
    refine ⟨reduce L H W μ,hu,?_⟩
    filter_upwards [laplace,eventually_ge_atTop (5 : ℝ)] with s h h5 x
    obtain ⟨g,hg,he⟩ := h x
    apply (Waves.represents_iff h5 hu x _).mpr
    rw [he]
    apply evaluate L H W μ hw
    intro y z hz
    obtain ⟨hl,hr⟩ := hs z hz
    have hh := (L.continuous.tendsto z).eventually
      (Waves.family_near m h5 (in_shell S hm hl hr))
    filter_upwards [hg y z hz,hh] with w h1 h2
    exact h1.trans (congrArg (fun c => H y w * c) (h2 x).symm)

structure Data (S : Sector m) (a : ℝ → C(Space3,ℂ)) extends Kernel where
  v : Fin 3 → ℝ → Space3 → ℂ
  source : ∀ j, Full S (v j)
  identity : ∀ᶠ s in atTop, ∀ x, a s x = -Complex.I * ∑ j, ↑(vec x j) * v j s x

theorem Data.components {S : Sector m} {a : ℝ → C(Space3,ℂ)}
    (T : Data S a) (hm : 0 ≤ m) : Nonempty (Components.Data m a) := by
  choose U hu hv using fun j => (T.source j).contract hm
  refine ⟨⟨T.toKernel,U,hu,?_⟩⟩
  filter_upwards [T.identity,eventually_all.mpr hv] with s ha h x
  exact ⟨fun j => T.v j s x,fun j => h j x,ha x⟩

end SpinGap.Reduction

namespace SpinGap.Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem reduction_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (S : Spectrum.Sector m)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Reduction.Data S a)) :
    D/2 ≤ m := by
  apply wave_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,T.components hm⟩
end SpinGap.Operator

#print axioms SpinGap.Reduction.pull_bound
#print axioms SpinGap.Reduction.insertTest
#print axioms SpinGap.Reduction.insert_bound
#print axioms SpinGap.Reduction.uniform_action
#print axioms SpinGap.Reduction.integrable
#print axioms SpinGap.Reduction.reduce
#print axioms SpinGap.Reduction.support
#print axioms SpinGap.Reduction.evaluate
#print axioms SpinGap.Reduction.Full.contract
#print axioms SpinGap.Reduction.Data.components
#print axioms SpinGap.Operator.reduction_gap
#print axioms SpinGap.Reduction.Adjacent.positive
#print axioms SpinGap.Reduction.Adjacent.split
#print axioms SpinGap.Reduction.Full.of_ordered
