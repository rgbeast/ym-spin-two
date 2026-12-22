import Reduction
open Set Filter Topology MeasureTheory ContinuousLinearMap Metric
open scoped Convolution
namespace SpinGap.Residual
noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
abbrev haarP (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] : Measure P := (FiniteDimensional.finBasis ℝ P).addHaar
local instance regP : (haarP P).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (haarP P)
local instance negP : (haarP P).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular (haarP P)

lemma conv_bound (n : ℕ) {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] ℝ →L[ℝ] V) (f : P → U)
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ⊤ f) :
    ∃ B : ℝ, ∀ g : P → ℝ, LocallyIntegrable g (haarP P) → (∀ x, ‖g x‖ ≤ 1) → ∀ x, ‖iteratedFDeriv ℝ n (f ⋆[L, haarP P] g) x‖ ≤ B := by
  induction n generalizing U V with
  | zero =>
    have hi := (hf.continuous.integrable_of_hasCompactSupport (μ := haarP P) hc).norm.const_mul ‖L‖
    refine ⟨∫ y, ‖L‖ * ‖f y‖ ∂haarP P, fun g _ hb x => ?_⟩
    rw [norm_iteratedFDeriv_zero, convolution_def]
    apply norm_integral_le_of_norm_le hi
    filter_upwards with y
    exact (L.le_opNorm₂ _ _).trans (mul_le_of_le_one_right (by positivity) (hb _))
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (L.precompL P) (fderiv ℝ f)
      (hc.fderiv ℝ) (hf.fderiv_right le_top)
    refine ⟨B,fun g hg hb x => ?_⟩
    have he : fderiv ℝ (f ⋆[L, haarP P] g) = (fderiv ℝ f ⋆[L.precompL P, haarP P] g) := by
      funext x
      exact (hc.hasFDerivAt_convolution_left L (hf.of_le le_top) hg x).fderiv
    rw [← norm_iteratedFDeriv_fderiv, he]
    exact hB g hg hb x

variable {τ m : ℝ}
def bumpP (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (ht : 0 < τ) : ContDiffBump (0 : P) :=
  ⟨τ/16, τ/8, by positivity, by linarith⟩

def mask (S : Set P) (τ : ℝ) :=
  (thickening (τ/4) S).indicator (fun _ => (1:ℝ))

def cutoff (S : Set P) (ht : 0 < τ) :=
  ((bumpP P ht).normed (haarP P) ⋆[lsmul ℝ ℝ, haarP P] mask S τ)

lemma mask_local (S : Set P) (τ : ℝ) : LocallyIntegrable (mask S τ) (haarP P) :=
  (locallyIntegrable_const _).indicator isOpen_thickening.measurableSet

lemma cutoff_smooth (S : Set P) (ht : 0 < τ) : ContDiff ℝ ⊤ (cutoff S ht) :=
  (bumpP P ht).hasCompactSupport_normed.contDiff_convolution_left _
    (bumpP P ht).contDiff_normed (mask_local S τ)

lemma cutoff_bounds (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (ht : 0 < τ) (n : ℕ) :
    ∃ B : ℝ, ∀ S : Set P, ∀ x, ‖iteratedFDeriv ℝ n (cutoff S ht) x‖ ≤ B := by
  obtain ⟨B,h⟩ := conv_bound n (lsmul ℝ ℝ) (bumpP P ht).hasCompactSupport_normed
    (bumpP P ht).contDiff_normed (P := P) (f := (bumpP P ht).normed (haarP P))
  refine ⟨B,fun S => h _ (mask_local S τ) ?_⟩
  intro x
  by_cases h : x ∈ thickening (τ/4) S <;> simp [mask,h]

lemma cutoff_one {S : Set P} (ht : 0 < τ) {x : P}
    (hx : x ∈ thickening (τ/8) S) : cutoff S ht x = 1 := by
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
  have h : ∀ y ∈ ball x (bumpP P ht).rOut, mask S τ y = 1 := by
    intro y hy
    change dist y x < τ/8 at hy
    exact indicator_of_mem (mem_thickening_iff.mpr ⟨z,hz,by linarith [dist_triangle y x z]⟩) _
  have h0 := h x (mem_ball_self (show 0 < (bumpP P ht).rOut from by change 0 < τ/8; positivity))
  exact (ContDiffBump.normed_convolution_eq_right (μ := haarP P) (φ := bumpP P ht)
    (g := mask S τ) (fun y hy => (h y hy).trans h0.symm)).trans h0

lemma cutoff_support (S : Set P) (ht : 0 < τ) :
    tsupport (cutoff S ht) ⊆ thickening (τ/2) S := by
  intro x hx
  obtain ⟨b,hb,hd⟩ := Metric.mem_closure_iff.mp hx (τ/8) (by positivity)
  by_contra h
  have he : ∀ y ∈ ball b (bumpP P ht).rOut, mask S τ y = 0 := by
    intro y hy
    change dist y b < τ/8 at hy
    unfold mask
    apply indicator_of_not_mem
    intro hm
    obtain ⟨z,hz,hd'⟩ := mem_thickening_iff.mp hm
    apply h
    exact mem_thickening_iff.mpr ⟨z,hz,by
      linarith [dist_triangle x b z,dist_triangle b y z,dist_comm y b]⟩
  have h0 := he b (mem_ball_self (show 0 < (bumpP P ht).rOut from by change 0 < τ/8; positivity))
  apply hb
  exact (ContDiffBump.normed_convolution_eq_right (μ := haarP P) (φ := bumpP P ht)
    (g := mask S τ) (fun y hy => (he y hy).trans h0.symm)).trans h0
lemma cutoff_jet_zero {S : Set P} (ht : 0 < τ) {x : P}
    (hx : x ∉ thickening (τ/2) S) (j : ℕ) :
    iteratedFDeriv ℝ j (cutoff S ht) x = 0 := by
  by_contra h
  exact hx (cutoff_support S ht (support_iteratedFDeriv_subset j h))

/-- Local bounds on derivatives suffice for all Schwartz seminorms. -/
lemma cutoff_product (ht : 0 < τ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set P) (g : P → ℂ), ContDiff ℝ ⊤ g →
      ∀ (k : ℕ) (B : ℝ), 0 ≤ B →
      (∀ i ≤ j, ∀ x ∈ thickening (τ/2) S, ‖x‖^k * ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => cutoff S ht y • g y) x‖ ≤ C*B := by
  choose A hA using cutoff_bounds P ht
  have ha (i : ℕ) : 0 ≤ A i := (norm_nonneg _).trans (hA i ∅ 0)
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (ha i)),?_⟩
  intro S g hg k B hB h x
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le (cutoff_smooth S ht)
    hg x (n := j) le_top) (by positivity)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : x ∈ thickening (τ/2) S
  · rw [mul_left_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA i S x) (by positivity))
      (h _ (Nat.sub_le _ _) x hx) (by positivity) (mul_nonneg (by positivity) (ha i))
  · rw [cutoff_jet_zero ht hx i,norm_zero,mul_zero,zero_mul,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (ha i)) hB


section Estimates
omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

abbrev Form (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] := P →L[ℝ] ℂ

def Damped (A : Set P) (c : ℝ) (L : Form P) :=
  ∀ z ∈ A, (L z).re ≤ -(c * ‖z‖)

variable {A : Set P} {c B : ℝ} {L K : Form P}

lemma weight (hc : 0 < c) (hB : 0 ≤ B) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : Form P, ‖L‖ ≤ B → Damped A c L →
      ∀ z ∈ thickening ((1:ℝ)/2) A, ‖z‖^k * ‖Complex.exp (L z)‖ ≤ M := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (polynomial 1 k hc)
  refine ⟨(1 + (max R 0)^k) * Real.exp (B+c),by positivity,?_⟩
  intro L hL hd z hz
  obtain ⟨w,hw,hdist⟩ := mem_thickening_iff.mp hz
  rw [dist_eq_norm] at hdist
  have h1 := (L.le_opNorm (z-w)).trans
    (mul_le_mul hL (show ‖z-w‖ ≤ 1 by linarith) (norm_nonneg _) hB)
  have h2 : (L (z-w)).re ≤ B := (Complex.re_le_abs _).trans (by simpa using h1)
  rw [map_sub,Complex.sub_re] at h2
  have h3 : ‖z‖ ≤ ‖w‖ + 1 := by linarith [norm_sub_norm_le z w]
  have he : ‖z‖*c + (L z).re ≤ B+c := by
    nlinarith [hd w hw,mul_le_mul_of_nonneg_right h3 hc.le]
  have hp : ‖z‖^k ≤ (1 + (max R 0)^k) * Real.exp (‖z‖*c) := by
    rcases le_total R ‖z‖ with h|h
    · apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (by simp))
      simpa using hR _ h
    · apply le_trans _ (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by positivity)))
      exact (pow_le_pow_left (norm_nonneg _) (h.trans (le_max_left R 0)) k).trans (le_add_of_nonneg_left zero_le_one)
  apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
  rw [mul_assoc,show ‖Complex.exp (L z)‖ = Real.exp (L z).re from Complex.abs_exp _,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]

def signal (L : Form P) (a : F) (z : P) := Complex.exp (L z) • a

lemma jet_step (L : Form P) (a : F) (z : P) :
    HasFDerivAt (signal L a) (signal L (L.smulRight a) z) z := by
  convert (L.hasFDerivAt.cexp.smul_const a) using 1
  ext x
  simp [signal,mul_smul]

lemma coeff (L : Form P) (a : F) : ‖L.smulRight a‖ ≤ ‖L‖ * ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [smulRight_apply,norm_smul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)


lemma exp_diff (u v : ℂ) :
    ‖Complex.exp u - Complex.exp v‖ ≤
      2 * (‖Complex.exp u‖ + ‖Complex.exp v‖) * ‖u-v‖ := by
  by_cases h : ‖u-v‖ ≤ 1
  · have he : Complex.exp u - Complex.exp v = Complex.exp v * (Complex.exp (u-v) - 1) := by
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one]
    rw [he,norm_mul]
    apply (mul_le_mul_of_nonneg_left (Complex.abs_exp_sub_one_le h)
      (norm_nonneg (Complex.exp v))).trans
    change ‖Complex.exp v‖ * (2 * ‖u-v‖) ≤ _
    nlinarith [mul_nonneg (norm_nonneg (Complex.exp u)) (norm_nonneg (u-v))]
  · apply (norm_sub_le _ _).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_of_not_ge h))
    linarith [norm_nonneg (Complex.exp u),norm_nonneg (Complex.exp v)]

lemma weighted_diff (hc : 0 < c) (hB : 0 ≤ B) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L K : Form P, ‖L‖ ≤ B → ‖K‖ ≤ B →
      Damped A c L → Damped A c K → ∀ z ∈ thickening ((1:ℝ)/2) A,
      ‖z‖^k * ‖Complex.exp (L z) - Complex.exp (K z)‖ ≤ M * ‖L-K‖ := by
  obtain ⟨M,hM,h⟩ := weight (A := A) hc hB (k+1)
  refine ⟨4*M,by positivity,?_⟩
  intro L K hl hk dl dk z hz
  have ha := add_le_add (h L hl dl z hz) (h K hk dk z hz)
  rw [pow_succ] at ha
  apply (mul_le_mul_of_nonneg_left ((exp_diff (L z) (K z)).trans
    (mul_le_mul_of_nonneg_left ((L-K).le_opNorm z) (by positivity))) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg (L-K))]

lemma coeff_diff (hl : ‖L‖ ≤ B) (hk : ‖K‖ ≤ B) (a b : F) :
    ‖L.smulRight a - K.smulRight b‖ + ‖L-K‖ * ‖K.smulRight b‖ ≤
    (1+B) * (‖a-b‖ + ‖L-K‖ * ‖b‖) := by
  have he : L.smulRight a - K.smulRight b =
      L.smulRight (a-b) + (L-K).smulRight b := by
    ext x
    simp [smul_sub,sub_smul]
  rw [he]
  have ha := (coeff L (a-b)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hb := (coeff K b).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add ha (coeff (L-K) b)))
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))).trans
  linarith [norm_nonneg (a-b)]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 160000 in
lemma jet_diff (hc : 0 < c) (hB : 0 ≤ B) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L K : Form P, ‖L‖ ≤ B → ‖K‖ ≤ B →
      Damped A c L → Damped A c K → ∀ (a b : F) z, z ∈ thickening ((1:ℝ)/2) A →
      ‖z‖^k * ‖iteratedFDeriv ℝ j (signal L a - signal K b) z‖ ≤
        M * (‖a-b‖ + ‖L-K‖ * ‖b‖) := by
  induction j generalizing F with
  | zero =>
    obtain ⟨M,hM,h⟩ := weight (A := A) hc hB k
    obtain ⟨N,hN,hn⟩ := weighted_diff (A := A) hc hB k
    refine ⟨M+N,by positivity,?_⟩
    intro L K hl hk dl dk a b z hz
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply]
    have he : signal L a z - signal K b z = Complex.exp (L z) • (a-b) +
        (Complex.exp (L z) - Complex.exp (K z)) • b := by
      simp [signal,smul_sub,sub_smul]
    rw [he]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    rw [norm_smul,norm_smul,mul_add,← mul_assoc,← mul_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_right (h L hl dl z hz) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hn L K hl hk dl dk z hz) (norm_nonneg _))).trans
    nlinarith [mul_nonneg hN (norm_nonneg (a-b)),
      mul_nonneg hM (mul_nonneg (norm_nonneg (L-K)) (norm_nonneg b))]
  | succ j ih =>
    obtain ⟨M,hM,h⟩ := ih (F := P →L[ℝ] F)
    refine ⟨M*(1+B),by positivity,?_⟩
    intro L K hl hk dl dk a b z hz
    have he : fderiv ℝ (signal L a - signal K b) =
        signal L (L.smulRight a) - signal K (K.smulRight b) := by
      funext w
      exact ((jet_step L a w).sub (jet_step K b w)).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he,mul_assoc]
    exact (h L K hl hk dl dk _ _ z hz).trans
      (mul_le_mul_of_nonneg_left (coeff_diff hl hk a b) hM)
end Estimates

variable {A : Set P} {c B : ℝ}

def raw (A : Set P) (L : Form P) (z : P) :=
  cutoff A zero_lt_one z • Complex.exp (L z)

lemma raw_diff (A : Set P) (hc : 0 < c) (hB : 0 ≤ B) (k j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L K : Form P, ‖L‖ ≤ B → ‖K‖ ≤ B →
      Damped A c L → Damped A c K → ∀ a b : ℂ, ∀ z,
      ‖z‖^k * ‖iteratedFDeriv ℝ j
        (fun y => cutoff A zero_lt_one y • (signal L a - signal K b) y) z‖ ≤
        D * (‖a-b‖ + ‖L-K‖ * ‖b‖) := by
  obtain ⟨C,hC,h⟩ := cutoff_product (P := P) zero_lt_one j
  choose M hM he using fun i => jet_diff (A := A) (F := ℂ) hc hB k i
  have hs := Finset.sum_nonneg (s := Finset.range (j+1)) (fun i _ => hM i)
  refine ⟨C * ∑ i ∈ Finset.range (j+1), M i,mul_nonneg hC hs,?_⟩
  intro L K hl hk dl dk a b z
  rw [mul_assoc C]
  have hr (T : Form P) (v : ℂ) : ContDiff ℝ ⊤ (signal T v) :=
    (show ContDiff ℝ ⊤ (fun w => Complex.exp (T w)) from T.contDiff.cexp).mul (contDiff_const (c := v))
  apply h A _ ((hr L a).sub (hr K b)) k _ (by positivity) _ z
  intro i hi x hx
  apply (he i L K hl hk dl dk a b x hx).trans
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := M)
    (fun t _ => hM t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (by positivity)

def test (hc : 0 < c) (L : Form P) (hd : Damped A c L) : SchwartzMap P ℂ where
  toFun := raw A L
  smooth' := (cutoff_smooth _ _).smul L.contDiff.cexp
  decay' := by
    intro k j
    obtain ⟨D,_,h⟩ := raw_diff A hc (norm_nonneg L) k j
    refine ⟨D,fun z => ?_⟩
    simpa [raw,signal,Pi.sub_apply] using h L L le_rfl le_rfl hd hd 1 0 z

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

lemma continuous_test (hc : 0 < c) {L : Y → Form P} (hl : Continuous L)
    (hd : ∀ y, Damped A c (L y)) :
    Continuous (fun y => test hc (L y) (hd y)) := by
  obtain ⟨R,hR⟩ := (isCompact_range hl.norm).bddAbove
  have hb (y : Y) : ‖L y‖ ≤ max R 0 :=
    (hR (Set.mem_range_self y)).trans (le_max_left _ _)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((schwartz_withSeminorms ℂ P ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨D,hD,h⟩ := raw_diff A hc (le_max_right R 0) k j
  have ht : Tendsto (fun y => D * ‖L y - L x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((hl.sub (continuous_const (y := L x))).norm.tendsto x).const_mul D
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with y hy
  apply lt_of_le_of_lt _ hy
  apply SchwartzMap.seminorm_le_bound ℂ k j _ (mul_nonneg hD (norm_nonneg _))
  intro z
  have eq : ⇑(test hc (L y) (hd y) - test hc (L x) (hd x)) =
      fun w => cutoff A zero_lt_one w • (signal (L y) (1 : ℂ) - signal (L x) (1 : ℂ)) w := by
    funext w
    change raw A (L y) w - raw A (L x) w = _
    simp [raw,signal,smul_sub]
  rw [eq]
  simpa only [sub_self,norm_zero,zero_add,norm_one,mul_one] using
    h (L y) (L x) (hb y) (hb x) (hd y) (hd x) 1 1 z

lemma test_near (hc : 0 < c) (L : Form P) (hd : Damped A c L) {z : P} (hz : z ∈ A) :
    ⇑(test hc L hd) =ᶠ[𝓝 z] (fun w => Complex.exp (L w)) := by
  have h : z ∈ thickening ((1:ℝ)/8) A :=
    mem_thickening_iff.mpr ⟨z,hz,by rw [dist_self]; norm_num⟩
  filter_upwards [isOpen_thickening.mem_nhds h] with w hw
  change cutoff A zero_lt_one w • Complex.exp (L w) = _
  rw [cutoff_one zero_lt_one hw,one_smul]

end
end SpinGap.Residual
#print axioms SpinGap.Residual.cutoff_product
#print axioms SpinGap.Residual.weight
#print axioms SpinGap.Residual.jet_step
#print axioms SpinGap.Residual.weighted_diff
#print axioms SpinGap.Residual.jet_diff
#print axioms SpinGap.Residual.raw_diff
#print axioms SpinGap.Residual.test
#print axioms SpinGap.Residual.continuous_test
#print axioms SpinGap.Residual.test_near
