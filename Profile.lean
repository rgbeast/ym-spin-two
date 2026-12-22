import Cutoff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter Topology ContinuousLinearMap
namespace SpinGap
noncomputable section
namespace Profile

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def affine (L : Momenta →L[ℝ] F) (y : F) (x : Momenta) := L x - y

lemma affine_order (L : Momenta →L[ℝ] F) (y : F) (n : ℕ) (hn : 1 ≤ n) (x : Momenta) :
    ‖iteratedFDeriv ℝ n (affine L y) x‖ ≤ ‖L‖^n := by
  have hd : fderiv ℝ (affine L y) = fun _ => L := by
    funext p
    exact (L.hasFDerivAt.sub_const y).fderiv
  cases n with
  | zero => omega
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, hd]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,pow_one]
    | succ n => rw [iteratedFDeriv_succ_const]; simp

lemma affine_bound (L : Momenta →L[ℝ] F) (y : F) {g : F → G} (hg : ContDiff ℝ ⊤ g)
    (n : ℕ) (x : Momenta) {B : ℝ}
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (affine L y x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (g ∘ affine L y) x‖ ≤ n.factorial * B * ‖L‖^n := by
  have h : ContDiff ℝ ⊤ (affine L y) := L.contDiff.sub contDiff_const
  exact norm_iteratedFDeriv_comp_le hg h le_top x hb (fun i hi _ => affine_order L y i hi x)

abbrev Four := ℝ × Space3

def energy : Momenta →L[ℝ] ℝ :=
  (1/2:ℝ) • ((fst ℝ ℝ Space3).comp (fst ℝ Four Four) +
    (fst ℝ ℝ Space3).comp (snd ℝ Four Four))

def momentum : Momenta →L[ℝ] Space3 :=
  (snd ℝ ℝ Space3).comp (fst ℝ Four Four) - (snd ℝ ℝ Space3).comp (snd ℝ Four Four)

def heat (s : ℝ) := Real.exp ∘ affine ((-(s-4)) • energy) 0

lemma heat_eq (s : ℝ) (x : Momenta) : heat s x = Real.exp (-(s-4)*meanE x) := by
  simp [heat,affine,energy,meanE]
  ring_nf

lemma heat_reg (s : ℝ) : ContDiff ℝ ⊤ (heat s) :=
  Real.contDiff_exp.comp ((ContinuousLinearMap.contDiff _).sub contDiff_const)

lemma exp_norm (i : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ i Real.exp t‖ = Real.exp t := by
  have he : iteratedDeriv i Real.exp = Real.exp := by
    simpa using iteratedDeriv_exp_const_mul i 1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, he, Real.norm_of_nonneg (Real.exp_pos t).le]

lemma heat_bound (n : ℕ) {s : ℝ} (hs : 5 ≤ s) (x : Momenta) :
    ‖iteratedFDeriv ℝ n (heat s) x‖ ≤
      (n.factorial * ‖energy‖^n) * s^n * Real.exp (-(s-4)*meanE x) := by
  have h := affine_bound ((-(s-4)) • energy) 0 Real.contDiff_exp n x
    (B := heat s x) (fun i _ => (exp_norm i _).le)
  rw [heat_eq,norm_smul (-(s-4)) energy,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by linarith : 0 ≤ s-4),
    mul_pow] at h
  apply h.trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left (by linarith : 0 ≤ s-4) (by linarith : s-4 ≤ s) n)
    (pow_nonneg (norm_nonneg energy) n)) (by positivity))
  exact le_of_eq (by ring)

def shape (u : Kernel) (y : Space3) : ℂ := ↑(u.φ y)
lemma shape_reg (u : Kernel) : ContDiff ℝ ⊤ (shape u) :=
  Complex.ofRealCLM.contDiff.comp u.regular

lemma shape_bounded (u : Kernel) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (shape u) y‖ ≤ B := by
  have hc : HasCompactSupport (shape u) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space3) 1)
    intro y hy
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hy (by simp [shape,u.support y h]))
  have hb (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖iteratedFDeriv ℝ i (shape u) y‖ ≤ B := by
    have hi : HasCompactSupport (iteratedFDeriv ℝ i (shape u)) := hc.iteratedFDeriv i
    obtain ⟨C,hC⟩ := hi.exists_bound_of_continuousOn
      ((shape_reg u).continuous_iteratedFDeriv (show (i : ℕ∞) ≤ ⊤ from le_top)).continuousOn
    refine ⟨max C 0,le_max_right _ _,fun y => ?_⟩
    by_cases hy : iteratedFDeriv ℝ i (shape u) y = 0
    · simp [hy]
    exact (hC y (subset_closure hy)).trans (le_max_left _ _)
  choose C hC h using hb
  refine ⟨∑ i ∈ Finset.range (n+1), C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro i hi y
  exact (h i y).trans (Finset.single_le_sum (f := C) (fun k _ => hC k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

def scaled (q r : ℝ) := affine (r⁻¹ • momentum) (q/r,0,0)
def windowed (u : Kernel) (q r : ℝ) : Momenta → ℂ :=
  (r⁻¹^3) • (shape u ∘ scaled q r)

lemma scaled_reg (q r : ℝ) : ContDiff ℝ ⊤ (scaled q r) :=
  (ContinuousLinearMap.contDiff _).sub contDiff_const

lemma window_reg (u : Kernel) (q r : ℝ) : ContDiff ℝ ⊤ (windowed u q r) :=
  ((shape_reg u).comp (scaled_reg q r)).const_smul (r⁻¹^3)

lemma window_bound (u : Kernel) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q r : ℝ), 0 < r → ∀ x,
      ‖iteratedFDeriv ℝ n (windowed u q r) x‖ ≤ C/r^(n+3) := by
  obtain ⟨B,hB,h⟩ := shape_bounded u n
  refine ⟨n.factorial*B*‖momentum‖^n,by positivity,?_⟩
  intro q r hr x
  have hc := (shape_reg u).comp (scaled_reg q r)
  have hw := affine_bound (r⁻¹ • momentum) (q/r,0,0) (shape_reg u) n x
    (B := B) (fun i hi => h i hi _)
  rw [norm_smul (r⁻¹) momentum,Real.norm_of_nonneg (by positivity),mul_pow] at hw
  rw [windowed,iteratedFDeriv_const_smul_apply (hc.of_le (show (n : ℕ∞) ≤ ⊤ from le_top))]
  rw [norm_smul (r⁻¹^3) (iteratedFDeriv ℝ n (shape u ∘ scaled q r) x),Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hw (show 0 ≤ r⁻¹^3 by positivity)).trans
  rw [pow_add,div_eq_mul_inv,mul_inv,inv_pow,inv_pow]
  exact le_of_eq (by ring)

def product (u : Kernel) (s q r : ℝ) (x : Momenta) := heat s x • windowed u q r x

lemma product_reg (u : Kernel) (s q r : ℝ) : ContDiff ℝ ⊤ (product u s q r) :=
  (heat_reg s).smul (window_reg u q r)

lemma product_local (u : Kernel) (s q r : ℝ) (hr : 0 < r) (j : ℕ) (x : Momenta)
    (h : iteratedFDeriv ℝ j (product u s q r) x ≠ 0) : |q-transfer x| ≤ r := by
  have hc : IsClosed {y | |q-transfer y| ≤ r} := by
    apply isClosed_le _ continuous_const
    unfold transfer
    fun_prop
  apply closure_minimal _ hc (support_iteratedFDeriv_subset j h)
  intro y hy
  have he : (scaled q r y).1 = (transfer y-q)/r := by
    simp [scaled,affine,momentum,transfer,div_eq_mul_inv]
    ring
  have hl : ‖scaled q r y‖ ≤ 1 := by
    by_contra! hn
    apply hy
    simp [product,windowed,shape,u.support _ hn]
  have ht := (norm_fst_le _).trans hl
  rw [he,Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul,abs_sub_comm] at ht
  exact ht

lemma product_bound (u : Kernel) (K : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (s q r : ℝ), 5 ≤ s → 0 < r → r ≤ 1 → ∀ j ≤ K, ∀ x,
      ‖iteratedFDeriv ℝ j (product u s q r) x‖ ≤
        D*s^K/r^(K+3)*Real.exp (-(s-4)*meanE x) := by
  choose C hC hw using window_bound u
  let A (j i : ℕ) := (j.choose i : ℝ) * (i.factorial * ‖energy‖^i) * C (j-i)
  let B (j : ℕ) := ∑ i ∈ Finset.range (j+1), A j i
  have ha (j i : ℕ) : 0 ≤ A j i := mul_nonneg (by positivity) (hC _)
  have hb (j : ℕ) : 0 ≤ B j := Finset.sum_nonneg (fun i _ => ha j i)
  refine ⟨∑ j ∈ Finset.range (K+1), B j, Finset.sum_nonneg (fun j _ => hb j),?_⟩
  intro s q r hs hr hr1 j hj x
  have hs1 : 1 ≤ s := by linarith
  have hB : B j ≤ ∑ j ∈ Finset.range (K+1), B j :=
    Finset.single_le_sum (f := B) (fun i _ => hb i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  apply (norm_iteratedFDeriv_smul_le (heat_reg s) (window_reg u q r) x (n := j) le_top).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (pow_nonneg (by linarith : 0 ≤ s) K))
    (pow_nonneg hr.le (K+3))) (Real.exp_pos _).le)
  dsimp only [B]
  rw [Finset.sum_mul,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hiK : i ≤ K := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
  have he := (heat_bound i hs x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right hs1 hiK)
      (show 0 ≤ (i.factorial : ℝ)*‖energy‖^i by positivity)) (Real.exp_pos _).le)
  have hg := (hw (j-i) q r hr x).trans (div_le_div_of_nonneg_left
    (hC _) (pow_pos hr (K+3)) (pow_le_pow_of_le_one hr.le hr1 (by omega)))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hg
    (norm_nonneg _) (by positivity)).trans
  dsimp only [A]
  exact le_of_eq (by ring)

def explicitHeat (u : Kernel) : HeatProfile where
  g := product u
  regular := product_reg u
  localize := fun s q r _ hr _ j x => product_local u s q r hr j x
  bound := by
    intro K
    obtain ⟨D,hD,h⟩ := product_bound u K
    exact ⟨D,K+3,K,hD,h⟩

lemma product_value (u : Kernel) (s q r : ℝ) (x : Momenta) :
    product u s q r x =
      Real.exp (-(s-4)*meanE x) • ((r⁻¹^3) •
        (↑(u.φ ((transfer x-q)/r,(x.1.2.2.1-x.2.2.2.1)/r,
          (x.1.2.2.2-x.2.2.2.2)/r)) : ℂ)) := by
  have h : scaled q r x = ((transfer x-q)/r,(x.1.2.2.1-x.2.2.2.1)/r,
      (x.1.2.2.2-x.2.2.2.2)/r) := by
    ext <;> simp [scaled,affine,momentum,transfer,div_eq_mul_inv] <;> ring
  simp only [product, heat_eq, windowed, Pi.smul_apply, Function.comp_apply, shape, h]

end Profile

/-- The support condition is imposed on Schwartz tests vanishing locally
at every point of the enclosing spectral set. -/
def SupportedOn (m : ℝ) (W : Tempered) :=
  ∀ f : Tests, (∀ x ∈ shell m, ⇑f =ᶠ[𝓝 x] (fun _ => 0)) → W f = 0

lemma SupportedOn.congr {m : ℝ} {W : Tempered} (hw : SupportedOn m W)
    {f g : Tests} (h : ∀ x ∈ shell m, ⇑f =ᶠ[𝓝 x] ⇑g) : W f = W g := by
  rw [← sub_eq_zero, ← map_sub]
  apply hw
  intro x hx
  filter_upwards [h x hx] with y hy
  exact sub_eq_zero.mpr hy

/-- Only one width is needed for the Fourier pairing. -/
structure FourierSpectrum (m : ℝ) (a : ℝ → Space3 → ℂ) extends Kernel where
  W : Tempered
  supported : SupportedOn m W
  pairing : ∀ᶠ s in atTop, ∀ (q r : ℝ) (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ 1),
    W ((Profile.explicitHeat toKernel).test m zero_lt_one le_rfl s q r hs hr hr') =
      smooth a φ s q r

lemma HeatProfile.width_independent (H : HeatProfile) {m τ : ℝ} {W : Tempered}
    (hw : SupportedOn m W) (ht : 0 < τ) (ht1 : τ ≤ 1) (s q r : ℝ)
    (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ) :
    W (H.test m ht ht1 s q r hs hr hr') =
      W (H.test m zero_lt_one le_rfl s q r hs hr (hr'.trans ht1)) := by
  apply hw.congr
  intro x hx
  exact (H.test_near m ht ht1 s q r hs hr hr' hx).trans
    (H.test_near m zero_lt_one le_rfl s q r hs hr (hr'.trans ht1) hx).symm

def FourierSpectrum.toCutoff {m : ℝ} {a : ℝ → Space3 → ℂ} (T : FourierSpectrum m a) :
    CutoffSpectrum m a where
  toKernel := T.toKernel
  W := T.W
  H := Profile.explicitHeat T.toKernel
  pairing := by
    intro τ ht ht1
    filter_upwards [T.pairing] with s h q r hs hr hr'
    exact ((Profile.explicitHeat T.toKernel).width_independent T.supported ht ht1 s q r hs hr hr').trans
      (h q r hs hr (hr'.trans ht1))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Operator.fourier_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Operator.Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (FourierSpectrum m (fun t => ⇑(a t)))) :
    D/2 ≤ m := by
  apply Operator.cutoff_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toCutoff⟩⟩

#print axioms Profile.affine_bound
#print axioms Profile.heat_bound
#print axioms Profile.shape_bounded
#print axioms Profile.window_bound
#print axioms Profile.product_local
#print axioms Profile.product_bound
#print axioms Profile.explicitHeat
#print axioms Profile.product_value
#print axioms SupportedOn.congr
#print axioms HeatProfile.width_independent
#print axioms FourierSpectrum.toCutoff
#print axioms Operator.fourier_gap
end
end SpinGap
