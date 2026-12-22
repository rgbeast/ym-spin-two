import Mathlib.MeasureTheory.Measure.Haar.Unique
import Schwartz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Set Filter Topology MeasureTheory ContinuousLinearMap Metric
open scoped Convolution
namespace SpinGap
noncomputable section

abbrev μ8 : Measure Momenta := (FiniteDimensional.finBasis ℝ Momenta).addHaar
local instance reg8 : μ8.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ8
local instance neg8 : μ8.IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular μ8

lemma conv_bound (n : ℕ) {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] ℝ →L[ℝ] V) (f : Momenta → U)
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ⊤ f)
    (g : Momenta → ℝ) (hg : LocallyIntegrable g μ8) (hb : ∀ x, ‖g x‖ ≤ 1) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (f ⋆[L, μ8] g) x‖ ≤ B := by
  induction n generalizing U V with
  | zero =>
    have hi := (hf.continuous.integrable_of_hasCompactSupport (μ := μ8) hc).norm.const_mul ‖L‖
    refine ⟨∫ y, ‖L‖ * ‖f y‖ ∂μ8, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, convolution_def]
    apply norm_integral_le_of_norm_le hi
    filter_upwards with y
    exact (L.le_opNorm₂ _ _).trans (mul_le_of_le_one_right (by positivity) (hb _))
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (L.precompL Momenta) (fderiv ℝ f)
      (hc.fderiv ℝ) (hf.fderiv_right le_top)
    have he : fderiv ℝ (f ⋆[L, μ8] g) = (fderiv ℝ f ⋆[L.precompL Momenta, μ8] g) := by
      funext x
      exact (hc.hasFDerivAt_convolution_left L (hf.of_le le_top) hg x).fderiv
    exact ⟨B, fun x => by rw [← norm_iteratedFDeriv_fderiv, he]; exact hB x⟩

variable {τ m : ℝ}

def shell (m : ℝ) : Set Momenta := {z |
  ‖z.1.2‖ ≤ z.1.1 ∧ ‖z.2.2‖ ≤ z.2.1 ∧
  m^2+z.1.2.1^2 ≤ z.1.1^2 ∧ m^2+z.2.2.1^2 ≤ z.2.1^2}

def bump8 (ht : 0 < τ) : ContDiffBump (0 : Momenta) :=
  ⟨τ/16, τ/8, by positivity, by linarith⟩

def mask (S : Set Momenta) (τ : ℝ) :=
  (thickening (τ/4) S).indicator (fun _ => (1:ℝ))

def cutoff (S : Set Momenta) (ht : 0 < τ) :=
  ((bump8 ht).normed μ8 ⋆[lsmul ℝ ℝ, μ8] mask S τ)

lemma mask_local (S : Set Momenta) (τ : ℝ) : LocallyIntegrable (mask S τ) μ8 :=
  (locallyIntegrable_const _).indicator isOpen_thickening.measurableSet

lemma cutoff_smooth (S : Set Momenta) (ht : 0 < τ) : ContDiff ℝ ⊤ (cutoff S ht) :=
  (bump8 ht).hasCompactSupport_normed.contDiff_convolution_left _
    (bump8 ht).contDiff_normed (mask_local S τ)

lemma cutoff_bounds (S : Set Momenta) (ht : 0 < τ) (n : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (cutoff S ht) x‖ ≤ B := by
  apply conv_bound n _ _ (bump8 ht).hasCompactSupport_normed
    (bump8 ht).contDiff_normed _ (mask_local S τ)
  intro x
  by_cases h : x ∈ thickening (τ/4) S <;> simp [mask,h]

lemma cutoff_one {S : Set Momenta} (ht : 0 < τ) {x : Momenta}
    (hx : x ∈ thickening (τ/8) S) : cutoff S ht x = 1 := by
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
  have h : ∀ y ∈ ball x (bump8 ht).rOut, mask S τ y = 1 := by
    intro y hy
    change dist y x < τ/8 at hy
    exact indicator_of_mem (mem_thickening_iff.mpr ⟨z,hz,by linarith [dist_triangle y x z]⟩) _
  have h0 := h x (mem_ball_self (show 0 < (bump8 ht).rOut from by change 0 < τ/8; positivity))
  exact (ContDiffBump.normed_convolution_eq_right (μ := μ8) (φ := bump8 ht)
    (g := mask S τ) (fun y hy => (h y hy).trans h0.symm)).trans h0

lemma cutoff_support (S : Set Momenta) (ht : 0 < τ) :
    tsupport (cutoff S ht) ⊆ thickening (τ/2) S := by
  intro x hx
  obtain ⟨b,hb,hd⟩ := Metric.mem_closure_iff.mp hx (τ/8) (by positivity)
  by_contra h
  have he : ∀ y ∈ ball b (bump8 ht).rOut, mask S τ y = 0 := by
    intro y hy
    change dist y b < τ/8 at hy
    unfold mask
    apply indicator_of_not_mem
    intro hm
    obtain ⟨z,hz,hd'⟩ := mem_thickening_iff.mp hm
    apply h
    exact mem_thickening_iff.mpr ⟨z,hz,by
      linarith [dist_triangle x b z,dist_triangle b y z,dist_comm y b]⟩
  have h0 := he b (mem_ball_self (show 0 < (bump8 ht).rOut from by change 0 < τ/8; positivity))
  apply hb
  exact (ContDiffBump.normed_convolution_eq_right (μ := μ8) (φ := bump8 ht)
    (g := mask S τ) (fun y hy => (he y hy).trans h0.symm)).trans h0

lemma shell_geometry {x : Momenta} (hx : x ∈ thickening (τ/2) (shell m)) :
    InTube τ x ∧ ∃ t : Tube m τ,
      t.energy = (x.1.1+x.2.1)/2 ∧ t.transfer = x.1.2.1-x.2.2.1 := by
  obtain ⟨z,⟨ha,hb,hp,ht⟩,hz⟩ := mem_thickening_iff.mp hx
  rw [dist_eq_norm] at hz
  refine ⟨⟨z,hz.le,ha,hb⟩,⟨_,_,?_⟩,rfl,rfl⟩
  refine ⟨z.1.2.1,z.2.2.1,z.1.1,z.2.1,(norm_nonneg _).trans ha,(norm_nonneg _).trans hb,hp,ht,?_⟩
  have a : ‖x.1.1-z.1.1‖ ≤ τ/2 := (norm_fst_le (x-z).1).trans ((norm_fst_le (x-z)).trans hz.le)
  have b : ‖x.2.1-z.2.1‖ ≤ τ/2 := (norm_fst_le (x-z).2).trans ((norm_snd_le (x-z)).trans hz.le)
  have c : ‖x.1.2.1-z.1.2.1‖ ≤ τ/2 :=
    (norm_fst_le (x-z).1.2).trans ((norm_snd_le (x-z).1).trans ((norm_fst_le (x-z)).trans hz.le))
  have d : ‖x.2.2.1-z.2.2.1‖ ≤ τ/2 :=
    (norm_fst_le (x-z).2.2).trans ((norm_snd_le (x-z).2).trans ((norm_snd_le (x-z)).trans hz.le))
  rw [Real.norm_eq_abs,abs_le] at a b c d
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma cutoff_jet_zero {S : Set Momenta} (ht : 0 < τ) {x : Momenta}
    (hx : x ∉ thickening (τ/2) S) (j : ℕ) :
    iteratedFDeriv ℝ j (cutoff S ht) x = 0 := by
  by_contra h
  exact hx (cutoff_support S ht (support_iteratedFDeriv_subset j h))

/-- Local bounds on derivatives suffice for all Schwartz seminorms. -/
lemma cutoff_product (S : Set Momenta) (ht : 0 < τ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Momenta → ℂ), ContDiff ℝ ⊤ g →
      ∀ (k : ℕ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ j, ∀ x ∈ thickening (τ/2) S, ‖x‖^k * ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => cutoff S ht y • g y) x‖ ≤ C*B := by
  choose A hA using cutoff_bounds S ht
  have ha (i : ℕ) : 0 ≤ A i := (norm_nonneg _).trans (hA i 0)
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (ha i)),?_⟩
  intro g hg k B hB h x
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le (cutoff_smooth S ht)
    hg x (n := j) le_top) (by positivity)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : x ∈ thickening (τ/2) S
  · rw [mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i x) (by positivity))
      (h _ (Nat.sub_le _ _) x hx) (by positivity) (mul_nonneg (by positivity) (ha i))
  · rw [cutoff_jet_zero ht hx i,norm_zero,mul_zero,zero_mul,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (ha i)) hB

def meanE (x : Momenta) := (x.1.1+x.2.1)/2
def transfer (x : Momenta) := x.1.2.1-x.2.2.1

/-- Derivative bounds for the uncut heat and kernel product. -/
structure HeatProfile where
  g : ℝ → ℝ → ℝ → Momenta → ℂ
  regular : ∀ s q r, ContDiff ℝ ⊤ (g s q r)
  localize : ∀ s q r : ℝ, 5 ≤ s → 0 < r → r ≤ 1 → ∀ j x,
    iteratedFDeriv ℝ j (g s q r) x ≠ 0 → |q-transfer x| ≤ r
  bound : ∀ K : ℕ, ∃ (D : ℝ) (N P : ℕ), 0 ≤ D ∧
    ∀ s q r : ℝ, 5 ≤ s → 0 < r → r ≤ 1 → ∀ j ≤ K, ∀ x,
    ‖iteratedFDeriv ℝ j (g s q r) x‖ ≤
      D * s^P / r^N * Real.exp (-(s-4)*meanE x)

namespace HeatProfile
variable (H : HeatProfile)

lemma local_weight (m : ℝ) (K : ℕ) :
    ∃ (C : ℝ) (N P : ℕ), 0 ≤ C ∧ ∀ (η τ R s q r : ℝ),
    0 < η → τ ≤ 1 → τ ≤ η/2 → 5 ≤ s → edgeR m q ≤ R → 0 < r → r ≤ τ →
    ∀ k ≤ K, ∀ j ≤ K, ∀ x ∈ thickening (τ/2) (shell m),
      ‖x‖^k * ‖iteratedFDeriv ℝ j (H.g s q r) x‖ ≤
        C * Real.exp (5*R) * s^P / r^N * Real.exp (s*(η-edgeR m q)) := by
  obtain ⟨D,N,P,hD,hb⟩ := H.bound K
  obtain ⟨A,hA,ha⟩ := absorb_weight K
  refine ⟨4^K*D*A,N,P,by positivity,?_⟩
  intro η τ R s q r hη ht ht' hs hq hr hr' k hk j hj x hx
  obtain ⟨hu,t,he,hp⟩ := shell_geometry hx
  have he' : t.energy = meanE x := he
  by_cases hz : iteratedFDeriv ℝ j (H.g s q r) x = 0
  · rw [hz,norm_zero,mul_zero]
    positivity
  have hl := H.localize s q r hs hr (hr'.trans ht) j x hz
  have hed := t.edge ht' hr' (q := q) (by rw [hp]; exact hl)
  have hlow := t.lower ht
  have hw := heat_weight hA (ha _ hlow) hs hed hq hη
  rw [he'] at hw hlow
  have h1 : 1 ≤ 2+meanE x := by linarith
  have hn : ‖x‖^k ≤ (4:ℝ)^K * (2+meanE x)^K := by
    apply (pow_le_pow_left (norm_nonneg _) (hu.weight ht) k).trans
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right (by norm_num) hk)
      (pow_le_pow_right h1 hk) (by positivity) (by positivity)
  apply (mul_le_mul hn (hb s q r hs hr (hr'.trans ht) j hj x) (norm_nonneg _) (by positivity)).trans
  calc
    _ = (4^K * (D*s^P/r^N)) * ((2+meanE x)^K * Real.exp (-(s-4)*meanE x)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)

def test (m : ℝ) (ht : 0 < τ) (ht1 : τ ≤ 1) (s q r : ℝ)
    (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ) : Tests where
  toFun x := cutoff (shell m) ht x • H.g s q r x
  smooth' := (cutoff_smooth _ ht).smul (H.regular s q r)
  decay' := by
    intro k j
    obtain ⟨C,N,P,hC,h⟩ := H.local_weight m (max k j)
    obtain ⟨B,_,hb⟩ := cutoff_product (shell m) ht j
    have hl := h 2 τ (edgeR m q) s q r (by norm_num) ht1 (by linarith) hs le_rfl hr hr'
      k (le_max_left _ _)
    exact ⟨_,hb _ (H.regular s q r) k
      (C*Real.exp (5*edgeR m q)*s^P/r^N*Real.exp (s*(2-edgeR m q))) (by positivity)
      (fun i hi => hl i (hi.trans (le_max_right _ _)))⟩

lemma test_near (m : ℝ) (ht : 0 < τ) (ht1 : τ ≤ 1) (s q r : ℝ)
    (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ) {x : Momenta} (hx : x ∈ shell m) :
    ⇑(H.test m ht ht1 s q r hs hr hr') =ᶠ[𝓝 x] H.g s q r := by
  have h : x ∈ thickening (τ/8) (shell m) :=
    mem_thickening_iff.mpr ⟨x,hx,by rw [dist_self]; positivity⟩
  filter_upwards [isOpen_thickening.mem_nhds h] with y hy
  change cutoff (shell m) ht y • H.g s q r y = _
  rw [cutoff_one ht hy,one_smul]

end HeatProfile

structure CutoffSpectrum (m : ℝ) (a : ℝ → Space3 → ℂ) extends Kernel where
  W : Tempered
  H : HeatProfile
  pairing : ∀ τ : ℝ, ∀ ht : 0 < τ, ∀ ht1 : τ ≤ 1, ∀ᶠ s in atTop,
    ∀ (q r : ℝ) (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ),
    W (H.test m ht ht1 s q r hs hr hr') = smooth a φ s q r

def CutoffSpectrum.toAverage {a : ℝ → Space3 → ℂ} (T : CutoffSpectrum m a) :
    SpectralAverage m a where
  toKernel := T.toKernel
  distribution := by
    intro S hS η hη
    let τ := min 1 (η/2)
    have ht : 0 < τ := lt_min zero_lt_one (half_pos hη)
    have ht1 : τ ≤ 1 := min_le_left _ _
    have hη' : τ ≤ η/2 := min_le_right _ _
    obtain ⟨K,C,hC,hw⟩ := finite_order T.W
    obtain ⟨D,N,P,hD,hb⟩ := T.H.local_weight m K
    obtain ⟨R,hR⟩ := (hS.image (show Continuous (edgeR m) by unfold edgeR; fun_prop)).bddAbove
    choose A hA ha using cutoff_product (shell m) ht
    let L := ∑ i ∈ Finset.range (K+1), A i
    have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hA i)
    refine ⟨N,P,C*L*D*Real.exp (5*R),τ,by positivity,ht,?_⟩
    filter_upwards [T.pairing τ ht ht1, eventually_ge_atTop (5:ℝ)] with s he hs q hq r hr hr'
    let B := D * Real.exp (5*R) * s^P / r^N * Real.exp (s*(η-edgeR m q))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hl := hb η τ R s q r hη ht1 hη' hs (hR (mem_image_of_mem _ hq)) hr hr'
    rw [← he q r hs hr hr']
    have hf := hw (T.H.test m ht ht1 s q r hs hr hr') (L*B) (mul_nonneg hL hB)
    apply le_trans _ (show r^N * (C*(L*B)) ≤ _ from le_of_eq (by
      dsimp only [B]
      field_simp
      ring))
    apply mul_le_mul_of_nonneg_left (hf ?_) (by positivity)
    intro k hk j hj x
    have hjL : A j ≤ L := Finset.single_le_sum (f := A) (fun i _ => hA i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (ha j _ (T.H.regular s q r) k B hB (fun i hi => hl k hk i (hi.trans hj)) x).trans
      (mul_le_mul_of_nonneg_right hjL hB)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Operator.cutoff_gap [Nontrivial E] {D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Operator.Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (CutoffSpectrum m (fun t => ⇑(a t)))) :
    D/2 ≤ m := by
  apply Operator.average_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toAverage⟩⟩

#print axioms cutoff_smooth
#print axioms cutoff_bounds
#print axioms cutoff_one
#print axioms cutoff_support
#print axioms shell_geometry
#print axioms cutoff_jet_zero
#print axioms cutoff_product
#print axioms HeatProfile.local_weight
#print axioms HeatProfile.test
#print axioms HeatProfile.test_near
#print axioms CutoffSpectrum.toAverage
#print axioms Operator.cutoff_gap
end
end SpinGap
