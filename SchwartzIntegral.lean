import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter Topology
open scoped BigOperators
/-! Integration of continuous families of Schwartz tests. Scalar
integrals may pass through any tempered distribution when the
Schwartz seminorms of the family are integrable. -/
namespace SpinGap.SchwartzIntegral
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : Type} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y}

abbrev DerivSpace (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => P) ℂ

def jet (j : ℕ) (x : P) : (SchwartzMap P ℂ) →ₗ[ℂ] DerivSpace P j where
  toFun f := iteratedFDeriv ℝ j f x
  map_add' f g := by
    change iteratedFDeriv ℝ j (⇑f + ⇑g) x = _
    rw [iteratedFDeriv_add_apply (f.smooth _) (g.smooth _)]
  map_smul' c f := by
    change iteratedFDeriv ℝ j (c • ⇑f) x = _
    rw [iteratedFDeriv_const_smul_apply (f.smooth _)]
    rfl

abbrev sn (k j : ℕ) : Seminorm ℂ (SchwartzMap P ℂ) := SchwartzMap.seminorm ℂ k j

lemma sn_cont (k j : ℕ) : Continuous (sn (P := P) k j) :=
  (schwartz_withSeminorms ℂ P ℂ).continuous_seminorm (k,j)

lemma jet_cont (j : ℕ) (p : P) : Continuous (jet j p) := by
  apply continuous_of_continuousAt_zero (jet j p)
  rw [ContinuousAt, map_zero]
  apply squeeze_zero_norm (fun f => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j p)
  simpa only [map_zero] using (sn_cont (P := P) 0 j).tendsto (0 : (SchwartzMap P ℂ))

variable {G : Y → (SchwartzMap P ℂ)}

structure SummableTests (μ : Measure Y) (G : Y → (SchwartzMap P ℂ)) : Prop where
  cont : Continuous G
  finite : ∀ k j : ℕ, Integrable (fun x => sn k j (G x)) μ

lemma SummableTests.jet_int (H : SummableTests μ G) (j : ℕ) (p : P) :
    Integrable (fun x => jet j p (G x)) μ :=
  (H.finite 0 j).mono' (((jet_cont j p).comp H.cont).comp_stronglyMeasurable stronglyMeasurable_id).aestronglyMeasurable
    (ae_of_all _ fun x => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (G x) j p)

def avg (μ : Measure Y) (G : Y → (SchwartzMap P ℂ)) (p : P) : ℂ := ∫ x, G x p ∂μ

lemma SummableTests.meas (H : SummableTests μ G) (j : ℕ) (p : P) :
    AEStronglyMeasurable (fun x => fderiv ℝ (iteratedFDeriv ℝ j (G x)) p) μ := by
  simp_rw [fderiv_iteratedFDeriv,Function.comp_apply]
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => P) ℂ).continuous.comp_aestronglyMeasurable
    (H.jet_int (j+1) p).aestronglyMeasurable

lemma SummableTests.diff (H : SummableTests μ G) (j : ℕ) (p : P) :
    HasFDerivAt (fun y => ∫ x, jet j y (G x) ∂μ)
      (∫ x, fderiv ℝ (iteratedFDeriv ℝ j (G x)) p ∂μ) p := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun y x => jet j y (G x))
    (F' := fun y x => fderiv ℝ (iteratedFDeriv ℝ j (G x)) y)
    zero_lt_one (Eventually.of_forall fun y => (H.jet_int j y).aestronglyMeasurable)
    (H.jet_int j p) (H.meas j p) ?_ (H.finite 0 (j+1)) ?_
  · filter_upwards with x y _
    rw [norm_fderiv_iteratedFDeriv]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (G x) (j+1) y
  · filter_upwards with x y _
    exact ((G x).smooth'.differentiable_iteratedFDeriv (m := j) (by simp) y).hasFDerivAt

lemma SummableTests.jets (H : SummableTests μ G) (j : ℕ) :
    iteratedFDeriv ℝ j (avg μ G) = fun p => ∫ x, jet j p (G x) ∂μ := by
  induction j with
  | zero =>
    funext p
    exact ((continuousMultilinearCurryFin0 ℝ P ℂ).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := μ) (fun x => G x p)).symm
  | succ n ih =>
    funext p
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,ih,(H.diff n p).fderiv]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => P) ℂ).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := μ) (fun x => fderiv ℝ (iteratedFDeriv ℝ n (G x)) p)).symm

def SummableTests.test (H : SummableTests μ G) : (SchwartzMap P ℂ) where
  toFun := avg μ G
  smooth' := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro n _
    rw [H.jets n]
    exact fun p => (H.diff n p).differentiableAt
  decay' := by
    intro k j
    refine ⟨∫ x, sn k j (G x) ∂μ, fun p => ?_⟩
    rw [H.jets j]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans
    have he := integral_smul (μ := μ) (‖p‖^k) (fun x => ‖jet j p (G x)‖)
    simp only [smul_eq_mul] at he
    rw [← he]
    exact integral_mono ((H.jet_int j p).norm.const_mul _) (H.finite k j)
      (fun x => SchwartzMap.le_seminorm ℂ k j (G x) p)

open scoped Classical
def total (μ : Measure Y) (S : SimpleFunc Y (SchwartzMap P ℂ)) : (SchwartzMap P ℂ) :=
  ∑ v ∈ S.range, (μ (⇑S ⁻¹' {v})).toReal • v

omit [NormedAddCommGroup Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma total_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : (SchwartzMap P ℂ) →ₗ[ℝ] E) (S : SimpleFunc Y (SchwartzMap P ℂ))
    (h : Integrable (fun x => L (S x)) μ) :
    L (total μ S) = ∫ x, L (S x) ∂μ := by
  let g := fun v => (⇑S ⁻¹' {v}).indicator (fun _ => L v)
  have hi (v : (SchwartzMap P ℂ)) : Integrable (g v) μ := by
    have he : g v = (⇑S ⁻¹' {v}).indicator (fun x => L (S x)) := by
      apply indicator_congr
      intro x hx
      exact congrArg L (Eq.symm hx)
    rw [he]
    exact h.indicator (S.measurableSet_fiber v)
  have he : (fun x => L (S x)) = fun x => ∑ v ∈ S.range, g v x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (S x) (S.mem_range_self x)]
    · exact (indicator_of_mem (show x ∈ ⇑S ⁻¹' {S x} from rfl) (fun _ => L (S x))).symm
    intro v _ hv
    exact indicator_of_not_mem (fun h => hv (Eq.symm h)) _
  rw [he,integral_finset_sum _ (fun i _ => hi i),total,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [g]
  rw [_root_.map_smul,integral_indicator (S.measurableSet_fiber _),setIntegral_const]

abbrev fam : SeminormFamily ℂ (SchwartzMap P ℂ) (ℕ × ℕ) := schwartzSeminormFamily ℂ P ℂ
omit [BorelSpace Y] [SecondCountableTopology Y] in
lemma sup_int (H : SummableTests μ G) (s : Finset (ℕ × ℕ)) :
    Continuous (fun v : (SchwartzMap P ℂ) => (s.sup (fam (P := P))) v) ∧ Integrable (fun x => s.sup (fam (P := P)) (G x)) μ := by
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact ⟨(sn_cont (P := P) i.1 i.2).max ih.1,(H.finite i.1 i.2).sup ih.2⟩

/-- Finite samples in the space variable. Discard any sample whose error
exceeds the seminorm of the original test. -/
lemma approx (H : SummableTests μ G) (p : Seminorm ℂ (SchwartzMap P ℂ)) (hp : Continuous p)
    (hi : Integrable (fun x => p (G x)) μ) :
    ∃ S : ℕ → SimpleFunc Y (SchwartzMap P ℂ),
      (∀ n, Integrable (fun x => p (G x - S n x)) μ) ∧
      Tendsto (fun n => ∫ x, p (G x - S n x) ∂μ) atTop (𝓝 0) := by
  let A (n : ℕ) := (SimpleFunc.approxOn (id : Y → Y) measurable_id
    univ 0 (mem_univ _) n).map G
  have hg : StronglyMeasurable G := H.cont.comp_stronglyMeasurable stronglyMeasurable_id
  let U (n : ℕ) := {x | p (G x - A n x) ≤ p (G x)}
  have hu (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_le (hp.comp_stronglyMeasurable (hg.sub (A n).stronglyMeasurable)).measurable
      (hp.comp_stronglyMeasurable hg).measurable
  let S (n : ℕ) := SimpleFunc.piecewise (U n) (hu n) (A n) 0
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => p (G x - S n x)) μ :=
    (hp.comp_stronglyMeasurable (hg.sub (S n).stronglyMeasurable)).aestronglyMeasurable
  have hb (n : ℕ) (x : Y) : ‖p (G x - S n x)‖ ≤ p (G x) ∧
      p (G x - S n x) ≤ p (G x - A n x) := by
    rw [Real.norm_of_nonneg (apply_nonneg _ _)]
    by_cases h : x ∈ U n
    · rw [show S n x = A n x from by simp [S,SimpleFunc.piecewise_apply,h]]
      exact ⟨h,le_rfl⟩
    · have he : S n x = 0 := by simp [S,SimpleFunc.piecewise_apply,h]
      rw [he,sub_zero]
      exact ⟨le_rfl,le_of_not_ge h⟩
  refine ⟨S,fun n => hi.mono' (hm n) (ae_of_all _ fun x => (hb n x).1),?_⟩
  have ht (x : Y) : Tendsto (fun n => A n x) atTop (𝓝 (G x)) :=
    (H.cont.tendsto x).comp (SimpleFunc.tendsto_approxOn measurable_id
      (mem_univ (0 : Y)) (x := x) (subset_closure (mem_univ _)))
  have hlim (x : Y) : Tendsto (fun n => p (G x - S n x)) atTop (𝓝 0) := by
    have he := (hp.tendsto _).comp ((tendsto_const_nhds (x := G x)).sub (ht x))
    simp only [sub_self,map_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => apply_nonneg _ _) (fun n => (hb n x).2)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun x => p (G x)) hm hi (fun n => ae_of_all _ fun x => (hb n x).1)
    (ae_of_all _ hlim)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma approximate_map (H : SummableTests μ G) {p : Seminorm ℂ (SchwartzMap P ℂ)}
    (hi : Integrable (fun x => p (G x)) μ) (S : SimpleFunc Y (SchwartzMap P ℂ))
    (he : Integrable (fun x => p (G x - S x)) μ)
    (L : (SchwartzMap P ℂ) →ₗ[ℝ] E) (hl : Continuous L) {C : ℝ} (hb : ∀ f, ‖L f‖ ≤ C * p f) :
    ‖(∫ x, L (G x) ∂μ) - L (total μ S)‖ ≤ C * ∫ x, p (G x - S x) ∂μ := by
  have hg := H.cont.comp_stronglyMeasurable stronglyMeasurable_id
  have hu : Integrable (fun x => L (G x)) μ :=
    (hi.const_mul C).mono' (hl.comp_stronglyMeasurable hg).aestronglyMeasurable
      (ae_of_all _ fun x => hb _)
  have hd : Integrable (fun x => L (G x) - L (S x)) μ := by
    apply (he.const_mul C).mono'
    · exact ((hl.comp_stronglyMeasurable hg).sub
        (hl.comp_stronglyMeasurable S.stronglyMeasurable)).aestronglyMeasurable
    · filter_upwards with x
      simpa only [map_sub] using hb (G x - S x)
  have hv : Integrable (fun x => L (S x)) μ := by
    convert hu.sub hd using 1
    funext x
    exact (sub_sub_cancel _ _).symm
  rw [total_map L S hv,← integral_sub hu hv]
  have eq := integral_smul (μ := μ) C (fun x => p (G x - S x))
  simp only [smul_eq_mul] at eq
  rw [← eq]
  apply norm_integral_le_of_norm_le (he.const_mul C)
  filter_upwards with x
  simpa only [map_sub] using hb (G x - S x)

private lemma completeJets {ι : Type} [Fintype ι] (M : ι → Type)
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)] :
    CompleteSpace (ContinuousMultilinearMap ℝ M ℂ) := by infer_instance

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 150000 in
lemma seminorm_error (H : SummableTests μ G) (s : Finset (ℕ × ℕ))
    (S : SimpleFunc Y (SchwartzMap P ℂ))
    (he : Integrable (fun x => s.sup (fam (P := P)) (G x - S x)) μ) :
    s.sup (fam (P := P)) (H.test - total μ S) ≤ ∫ x, s.sup (fam (P := P)) (G x - S x) ∂μ := by
  have hn := integral_nonneg (μ := μ) (f := fun x => s.sup (fam (P := P)) (G x - S x))
    (fun x => apply_nonneg _ _)
  apply Seminorm.finset_sup_apply_le hn
  rintro ⟨k,j⟩ hi
  apply SchwartzMap.seminorm_le_bound ℂ k j _ hn
  intro y
  let L := (‖y‖^k) • (jet j y).restrictScalars ℝ
  have hl : Continuous L := (show Continuous (fun _ : (SchwartzMap P ℂ) => ‖y‖^k) from continuous_const).smul (jet_cont j y)
  have eq (f : (SchwartzMap P ℂ)) : ‖L f‖ = ‖y‖^k * ‖jet j y f‖ := by
    change ‖(‖y‖^k) • jet j y f‖ = _
    rw [norm_smul (‖y‖^k) (jet j y f),Real.norm_of_nonneg (by positivity)]
  have hb (f : (SchwartzMap P ℂ)) : ‖L f‖ ≤ 1 * s.sup (fam (P := P)) f := by
    rw [eq,one_mul]
    have hs := Seminorm.le_finset_sup_apply (p := fam (P := P)) (x := f) hi
    change sn k j f ≤ _ at hs
    exact (SchwartzMap.le_seminorm ℂ k j f y).trans hs
  have hL : L H.test = ∫ x, L (G x) ∂μ := by
    change (‖y‖^k) • iteratedFDeriv ℝ j (avg μ G) y =
      ∫ x, (‖y‖^k) • jet j y (G x) ∂μ
    rw [H.jets j,integral_smul]
  letI : CompleteSpace (DerivSpace P j) := completeJets (fun _ : Fin j => P)
  have h := approximate_map (E := DerivSpace P j) (C := 1) H (sup_int H s).2 S he L hl hb
  rw [← hL,← map_sub,eq,one_mul] at h
  exact h

theorem interchange (H : SummableTests μ G) (W : SchwartzMap P ℂ →L[ℂ] ℂ) :
    W H.test = ∫ x, W (G x) ∂μ := by
  let p := (normSeminorm ℂ ℂ).comp W.toLinearMap
  have hp : Continuous p := W.continuous.norm
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ P ℂ) p hp
  have hw (f : (SchwartzMap P ℂ)) : ‖W f‖ ≤ (C:ℝ) * s.sup (fam (P := P)) f := hc f
  obtain ⟨h1,h2⟩ := sup_int H s
  obtain ⟨S,hi,ht⟩ := approx H _ h1 h2
  let e := fun n => ∫ x, s.sup (fam (P := P)) (G x - S n x) ∂μ
  have hlim : Tendsto (fun n => (C:ℝ) * e n + (C:ℝ) * e n) atTop (𝓝 0) := by
    simpa using (ht.const_mul (C:ℝ)).add (ht.const_mul (C:ℝ))
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards with n
  have hA := approximate_map H h2 (S n) (hi n) (W.toLinearMap.restrictScalars ℝ)
    W.continuous hw
  have hB := (hw (H.test - total μ (S n))).trans
    (mul_le_mul_of_nonneg_left (seminorm_error H s (S n) (hi n)) C.coe_nonneg)
  rw [map_sub,norm_sub_rev] at hB
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W (total μ (S n))) _).trans (add_le_add hA hB)

end
end SpinGap.SchwartzIntegral
#print axioms SpinGap.SchwartzIntegral.SummableTests.jets
#print axioms SpinGap.SchwartzIntegral.SummableTests.test
#print axioms SpinGap.SchwartzIntegral.total_map
#print axioms SpinGap.SchwartzIntegral.approximate_map
#print axioms SpinGap.SchwartzIntegral.seminorm_error
#print axioms SpinGap.SchwartzIntegral.interchange
