import Components
open Filter Topology Metric
namespace SpinGap.Waves
noncomputable section
open Pairing Profile Exchange

variable {s : ℝ}

/-- Exponential damping absorbs any momentum weight on the enlarged cone. -/
lemma damping (m : ℝ) (hs : 5 ≤ s) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ thickening ((1:ℝ)/2) (shell m),
      ‖z‖^k * Real.exp (-(s-4)*meanE z) ≤ B := by
  obtain ⟨A,hA,ha⟩ := absorb_weight k
  refine ⟨4^k * (A * Real.exp (s-5)),by positivity,?_⟩
  intro z hz
  obtain ⟨hu,t,he,_⟩ := shell_geometry hz
  have h : -1 ≤ meanE z := (t.lower le_rfl).trans_eq he
  have hh : ‖z‖ ≤ 4 * (2 + meanE z) := hu.weight le_rfl
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left (norm_nonneg _) hh k)
    (Real.exp_pos _).le).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right (ha _ h) (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hA
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ meanE z + 1 by linarith)]

def base (m : ℝ) (hs : 5 ≤ s) : Tests where
  toFun z := cutoff (shell m) zero_lt_one z • (Complex.ofRealLI ∘ heat s) z
  smooth' := (cutoff_smooth _ _).smul (Complex.ofRealCLM.contDiff.comp (heat_reg s))
  decay' := by
    intro k j
    obtain ⟨B,hB,hb⟩ := damping m hs k
    obtain ⟨C,_,hc⟩ := cutoff_product (shell m) zero_lt_one j
    let a := fun i : ℕ => (i.factorial * ‖energy‖^i) * s^i * B
    have ha (i : ℕ) : 0 ≤ a i := by dsimp only [a]; positivity
    refine ⟨_,hc (Complex.ofRealLI ∘ heat s) (Complex.ofRealCLM.contDiff.comp (heat_reg s))
      k (∑ i ∈ Finset.range (j+1), a i) (Finset.sum_nonneg fun i _ => ha i) ?_⟩
    intro i hi z hz
    apply le_trans _ (Finset.single_le_sum (f := a) (fun n _ => ha n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (heat_reg s) z le_top]
    apply (mul_le_mul_of_nonneg_left (heat_bound i hs z) (by positivity)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb z hz) (by positivity)

def osc (t : ℝ) := Complex.exp (↑t * Complex.I)
lemma osc_reg : ContDiff ℝ ⊤ osc := by
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma osc_deriv (n : ℕ) : iteratedDeriv n osc = fun t => Complex.I^n * osc t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have h := (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp.const_mul
      (Complex.I^n)).deriv
    unfold osc
    rw [h,Complex.ofReal_one,one_mul,pow_succ]
    ring

abbrev Form := Momenta →L[ℝ] ℝ
def wave (L : Form) := osc ∘ affine L 0

lemma value (L : Form) (z : Momenta) : wave L z = osc (L z) := by
  simp [wave,affine]

lemma wave_reg (L : Form) : ContDiff ℝ ⊤ (wave L) :=
  osc_reg.comp (L.contDiff.sub contDiff_const)

lemma wave_bound (L : Form) (z : Momenta) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (wave L) z‖ ≤ i.factorial * ‖L‖^i := by
  have h := affine_bound L 0 osc_reg i z (B := 1) (by
    intro n _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,osc_deriv]
    simp [osc,Complex.norm_exp_ofReal_mul_I])
  simpa only [mul_one] using h

def cost (f : Tests) (k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * i.factorial *
    (sn k (j-i) f + sn (k+1) (j-i) f)

lemma cost_nonneg (f : Tests) (k j : ℕ) : 0 ≤ cost f k j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
    (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

lemma product_est (f : Tests) (k j : ℕ) {g : Momenta → ℂ} (hg : ContDiff ℝ ⊤ g)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i ≤ j, ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤
      i.factorial * M * (1 + ‖z‖)) (z : Momenta) :
    ‖z‖^k * ‖iteratedFDeriv ℝ j (fun y => g y * f y) z‖ ≤ cost f k j * M := by
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hg f.smooth' z
    (n := j) le_top) (by positivity)).trans
  rw [cost,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) z
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity)) (norm_nonneg _)) (by positivity)).trans
  have he := add_le_add (SchwartzMap.le_seminorm ℂ k (j-i) f z)
    (SchwartzMap.le_seminorm ℂ (k+1) (j-i) f z)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (j.choose i : ℝ) * i.factorial by positivity)) hm)
  exact le_of_eq (by ring!)

lemma oscillatory_est (f : Tests) (L : Form) (k j : ℕ) (z : Momenta) :
    ‖z‖^k * ‖iteratedFDeriv ℝ j (fun y => wave L y * f y) z‖ ≤
      cost f k j * (1 + ‖L‖^j) := by
  apply product_est f k j (wave_reg L) (by positivity) _ z
  intro i hi y
  apply (wave_bound L y i).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (by simp : 1 ≤ 1 + ‖y‖))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖L‖ 1 with h|h
  · exact (pow_le_one i (norm_nonneg _) h).trans (by simp)
  · exact (pow_le_pow_right h hi).trans (by simp)

def modulate (f : Tests) (L : Form) : Tests where
  toFun z := wave L z * f z
  smooth' := (wave_reg L).mul f.smooth'
  decay' := fun k j => ⟨_,oscillatory_est f L k j⟩

lemma small (L : Form) (h : ‖L‖ ≤ 1) (i : ℕ) (z : Momenta) :
    ‖iteratedFDeriv ℝ i (fun y => wave L y + (-1 : ℂ)) z‖ ≤
      i.factorial * (2 * ‖L‖) * (1 + ‖z‖) := by
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,value,← sub_eq_add_neg,Nat.factorial_zero,Nat.cast_one,one_mul]
    have hn : ‖(↑(L z) : ℂ) * Complex.I‖ ≤ ‖L‖ * ‖z‖ := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
      exact L.le_opNorm z
    unfold osc
    by_cases hl : ‖(↑(L z) : ℂ) * Complex.I‖ ≤ 1
    · exact (Complex.abs_exp_sub_one_le hl).trans (by
        change 2 * ‖(↑(L z) : ℂ) * Complex.I‖ ≤ _
        nlinarith [norm_nonneg L])
    · apply (norm_sub_le _ _).trans
      rw [Complex.norm_exp_ofReal_mul_I,norm_one]
      nlinarith [norm_nonneg L]
  | succ i =>
    rw [iteratedFDeriv_add_apply' ((wave_reg L).of_le le_top) contDiff_const,
      iteratedFDeriv_succ_const,Pi.zero_apply,add_zero]
    apply (wave_bound L z (i+1)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (by simp : 1 ≤ 1 + ‖z‖))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_one i (norm_nonneg _) h).trans
      (by norm_num)) (norm_nonneg _)

lemma difference (f : Tests) (L K : Form) (h : ‖L-K‖ ≤ 1) (k j : ℕ) :
    sn k j (modulate f L - modulate f K) ≤ cost (modulate f K) k j * (2 * ‖L-K‖) := by
  have he : ⇑(modulate f L - modulate f K) =
      fun y => (wave (L-K) y + (-1 : ℂ)) * modulate f K y := by
    funext y
    change wave L y * f y - wave K y * f y = _ * (wave K y * f y)
    have e : wave (L-K) y * wave K y = wave L y := by
      simp only [value,osc,ContinuousLinearMap.sub_apply,Complex.ofReal_sub,← Complex.exp_add]
      congr 1
      ring
    rw [← e]
    ring
  apply SchwartzMap.seminorm_le_bound ℂ k j _
    (mul_nonneg (cost_nonneg _ _ _) (by positivity))
  intro z
  rw [he]
  exact product_est (modulate f K) k j ((wave_reg _).add contDiff_const)
    (by positivity) (fun i _ => small (L-K) h i) z

lemma continuous_modulate (f : Tests) : Continuous (modulate f) := by
  apply continuous_iff_continuousAt.mpr
  intro K
  apply ((schwartz_withSeminorms ℂ Momenta ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  have ht : Tendsto (fun L : Form => ‖L-K‖) (𝓝 K) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const :
      Continuous (fun L : Form => L - K)).norm.tendsto K
  have hc : Tendsto (fun L : Form => cost (modulate f K) k j * (2 * ‖L-K‖))
      (𝓝 K) (𝓝 0) := by
    simpa using (ht.const_mul 2).const_mul (cost (modulate f K) k j)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    hc.eventually (gt_mem_nhds hε)] with L hl he
  exact (difference f L K (le_of_lt hl) k j).trans_lt he

def linearForm (x : Space3) : Form :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => dot (momentum z) x
      map_add' := by intro a b; simp [dot]; ring
      map_smul' := by intro c z; simp [dot]; ring }

def frequencyMap : Space3 →L[ℝ] Form :=
  LinearMap.toContinuousLinearMap
    { toFun := linearForm
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro z
        change dot (momentum z) (a+b) = dot (momentum z) a + dot (momentum z) b
        simp [dot]
        ring
      map_smul' := by
        intro c x
        apply ContinuousLinearMap.ext
        intro z
        change dot (momentum z) (c • x) = c * dot (momentum z) x
        simp [dot]
        ring }

def family (f : Tests) : Family where
  F x := modulate f (frequencyMap x)
  cont := (continuous_modulate f).comp frequencyMap.continuous
  growth := by
    intro k j
    have hc := cost_nonneg f k j
    refine ⟨cost f k j * (1 + ‖frequencyMap‖^j),j,by positivity,?_⟩
    intro x
    apply SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity)
    intro z
    apply (oscillatory_est f (frequencyMap x) k j z).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    have h := pow_le_pow_left (norm_nonneg _) (frequencyMap.le_opNorm x) j
    rw [mul_pow] at h
    nlinarith [pow_nonneg (norm_nonneg frequencyMap) j,pow_nonneg (norm_nonneg x) j]

lemma family_near (m : ℝ) (hs : 5 ≤ s) {p : Momenta} (hp : p ∈ shell m) :
    ∀ᶠ z in 𝓝 p, ∀ x, (family (base m hs)).F x z = Components.plane s x z := by
  have h : p ∈ thickening ((1:ℝ)/8) (shell m) :=
    mem_thickening_iff.mpr ⟨p,hp,by rw [dist_self]; norm_num⟩
  filter_upwards [isOpen_thickening.mem_nhds h] with z hz x
  change wave (frequencyMap x) z *
    (cutoff (shell m) zero_lt_one z • (↑(heat s z) : ℂ)) = _
  rw [value,cutoff_one zero_lt_one hz,one_smul,heat_eq]
  change Complex.exp (↑(dot (momentum z) x) * Complex.I) * _ = _
  rw [mul_comm _ Complex.I, mul_comm,Components.plane,Complex.real_smul]

/-- The component value is independent of every choice of extension. -/
lemma represents_iff {m : ℝ} (hs : 5 ≤ s) {W : Tempered} (hw : SupportedOn m W)
    (x : Space3) (v : ℂ) :
    Components.Represents m s x W v ↔ W ((family (base m hs)).F x) = v := by
  have hf : ∀ p ∈ shell m, ⇑((family (base m hs)).F x) =ᶠ[𝓝 p] Components.plane s x := by
    intro p hp
    filter_upwards [family_near m hs hp] with z hz
    exact hz x
  constructor
  · rintro ⟨g,hg,hp⟩
    exact (hw.congr (fun p h => (hf p h).trans (hp p h).symm)).trans hg
  · exact fun hv => ⟨_,hv,hf⟩

theorem extensions (m : ℝ) : Components.Extensions m := by
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with s hs
  exact ⟨family (base m hs),fun _ hp => family_near m hs hp⟩

end
end SpinGap.Waves

namespace SpinGap.Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem wave_gap [Nontrivial E] {m D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Components.Data m a)) :
    D/2 ≤ m :=
  component_gap (E := E) hm hd (Waves.extensions m) words
end SpinGap.Operator

#print axioms SpinGap.Waves.damping
#print axioms SpinGap.Waves.base
#print axioms SpinGap.Waves.osc_deriv
#print axioms SpinGap.Waves.wave_bound
#print axioms SpinGap.Waves.product_est
#print axioms SpinGap.Waves.modulate
#print axioms SpinGap.Waves.difference
#print axioms SpinGap.Waves.continuous_modulate
#print axioms SpinGap.Waves.family
#print axioms SpinGap.Waves.family_near
#print axioms SpinGap.Waves.represents_iff
#print axioms SpinGap.Waves.extensions
#print axioms SpinGap.Operator.wave_gap
