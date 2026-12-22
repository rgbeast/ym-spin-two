import Moment
open Set Filter Topology MeasureTheory
namespace SpinGap
noncomputable section

lemma phase_tail (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖Complex.exp z‖ = 1 →
    ‖(∑ k ∈ Finset.range (n+1), z^k / k.factorial) - Complex.exp z‖ ≤ C * ‖z‖^(n+1) := by
  let A := ((↑(n+1).succ : ℝ) * (↑(n+1).factorial * ↑(n+1) : ℝ)⁻¹)
  refine ⟨max A (↑(n+1)+1), le_max_of_le_right (by positivity), ?_⟩
  intro z hz
  rcases le_total ‖z‖ 1 with h|h
  · rw [norm_sub_rev]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [mul_comm A]
    exact Complex.exp_bound h (Nat.succ_pos n)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  apply (norm_sub_le _ _).trans
  rw [hz, add_mul, one_mul]
  apply add_le_add _ (one_le_pow_of_one_le h _)
  apply (norm_sum_le _ _).trans
  have hb : ∀ k ∈ Finset.range (n+1), ‖z^k / (k.factorial : ℂ)‖ ≤ ‖z‖^(n+1) := by
    intro k hk
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
      (pow_le_pow_right h (Finset.mem_range.mp hk).le)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hb

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D : ℝ} {a : ℝ → C(Space3,ℂ)}

lemma moment_tail (hd : 0 < D) (k : ℕ) :
    Integrable (fun x : Space3 => ‖x‖^k * (‖x‖ * Real.exp (-(D*‖x‖)))) dx := by
  let g : C(Space3,ℂ) := ⟨fun x => ↑(‖x‖^k * (‖x‖ * Real.exp (-(D*‖x‖)))), by fun_prop⟩
  obtain ⟨R,hR⟩ := eventually_atTop.1 (polynomial 1 k (half_pos hd))
  have hi : Integrable g dx := by
    apply Operator.spatial_integrable (half_pos hd) (R := R) zero_le_one
    intro x hx
    dsimp [g]
    rw [Complex.abs_ofReal, abs_of_nonneg (by positivity), one_mul]
    have hh := hR _ hx
    rw [one_mul] at hh
    apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
    rw [mul_left_comm, ← Real.exp_add]
    exact le_of_eq (by congr 2; ring)
  exact hi.re

lemma moments (f : Operator.Reflected E D a) (hd : 0 < D) (k : ℕ) :
    ∃ (W : Space3 → ℝ) (P : ℕ), Integrable W dx ∧ ∀ᶠ s in atTop,
      ∀ x, ‖a s x‖ * ‖x‖^k ≤ s^P * W x := by
  obtain ⟨C,P,hC,hl⟩ := f.local_bound
  obtain ⟨B,hB,hf⟩ := f.far
  let U := Metric.closedBall (0:Space3) f.radius
  let v := U.indicator (fun _ => C*f.radius^k)
  have hv : Integrable v dx := (integrableOn_const.mpr (.inr (isCompact_closedBall _ _).measure_lt_top)).integrable_indicator
    measurableSet_closedBall
  refine ⟨_,P,hv.add ((moment_tail hd k).const_mul B),?_⟩
  filter_upwards [hl,hf,eventually_ge_atTop (1:ℝ)] with s hn hh hs x
  simp only [Pi.add_apply,mul_add]
  rcases le_total ‖x‖ f.radius with hx|hx
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [show v x = C*f.radius^k from indicator_of_mem (by simpa [U] using hx) _]
    rw [mul_left_comm]
    exact (mul_le_mul (hn x hx) (pow_le_pow_left (norm_nonneg _) hx k)
      (by positivity) (by positivity)).trans_eq (by ring)
  · have hxv : 0 ≤ v x := indicator_nonneg (fun _ _ => mul_nonneg hC (pow_nonneg f.pos.le k)) _
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow_of_one_le hs P))
    exact (mul_le_mul_of_nonneg_right (hh x hx) (by positivity)).trans_eq (by ring)

abbrev Pair3 := Space3 × Space3
abbrev dxy := dx.prod dx

def arg (p : Pair3) : ℂ :=
  -Complex.I * ↑(p.1.1*p.2.1 + p.1.2.1*p.2.2.1 + p.1.2.2*p.2.2.2)

lemma arg_bound (y x : Space3) (hy : ‖y‖ ≤ 1) : ‖arg (y,x)‖ ≤ 3*‖x‖ := by
  have aux {b c : ℝ} (hb : ‖b‖ ≤ ‖y‖) (hc : ‖c‖ ≤ ‖x‖) : ‖b*c‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb.trans hy)).trans hc
  unfold arg
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    (aux (norm_fst_le y) (norm_fst_le x))
    (aux ((norm_fst_le _).trans (norm_snd_le y)) ((norm_fst_le _).trans (norm_snd_le x)))))
    (aux ((norm_snd_le _).trans (norm_snd_le y)) ((norm_snd_le _).trans (norm_snd_le x)))).trans
  linarith

def amp (φ : Space3 → ℝ) (a : Space3 → ℂ) (q : ℝ) (p : Pair3) :=
  φ p.1 • oscillate a q p.2

structure Kernel where
  φ : Space3 → ℝ
  regular : ContDiff ℝ ⊤ φ
  support : ∀ y, 1 < ‖y‖ → φ y = 0
  mass : (∫ y, φ y ∂dx) = 1

lemma majorant (f : Operator.Reflected E D a) (hd : 0 < D) (u : Kernel) (k : ℕ) :
    ∃ (V : Pair3 → ℝ) (P : ℕ), Integrable V dxy ∧ ∀ᶠ s in atTop,
    ∀ q p, ‖amp u.φ (a s) q p‖ * ‖arg p‖^k ≤ s^P * V p := by
  obtain ⟨W,P,hW,h⟩ := moments f hd k
  have hi : Integrable u.φ dx := by
    apply u.regular.continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space3) 1)
    intro y hy
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h => hy (u.support y h))
  refine ⟨_,P,(hi.norm.prod_mul hW).const_mul (3^k:ℝ),?_⟩
  filter_upwards [h] with s hs q p
  rw [amp,norm_smul,phase_norm]
  by_cases hy : ‖p.1‖ ≤ 1
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left (norm_nonneg _) (arg_bound p.1 p.2 hy) k)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    rw [mul_pow]
    calc
      _ = (‖u.φ p.1‖ * 3^k) * (‖a s p.2‖ * ‖p.2‖^k) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hs p.2) (by positivity)).trans_eq (by ring)
  · simp [u.support _ (lt_of_not_ge hy)]

def phase (r : ℝ) (p : Pair3) := Complex.exp ((r:ℂ)*arg p)

lemma phase_one (r : ℝ) (p : Pair3) : ‖phase r p‖ = 1 := by
  simp [phase,arg,Complex.norm_eq_abs,Complex.abs_exp,Complex.mul_re,Complex.mul_im]

lemma amp_cont (u : Kernel) (b : C(Space3,ℂ)) (q : ℝ) :
    Continuous (amp u.φ b q) := by
  have hu := u.regular.continuous
  unfold amp oscillate
  fun_prop

def coeff (F : Pair3 → ℂ) (k : ℕ) (p : Pair3) := F p * (arg p ^ k / k.factorial)

lemma coeff_int (f : Operator.Reflected E D a) (hd : 0 < D) (u : Kernel) (k : ℕ) :
    ∀ᶠ s in atTop, ∀ q, Integrable (coeff (amp u.φ (a s) q) k) dxy := by
  obtain ⟨V,P,hV,h⟩ := majorant f hd u k
  filter_upwards [h] with s hs q
  have hc := amp_cont u (a s) q
  have hg : Continuous arg := by unfold arg; fun_prop
  apply (hV.const_mul (s^P)).mono'
    (show Continuous (coeff (amp u.φ (a s) q) k) by unfold coeff; fun_prop).aestronglyMeasurable
  filter_upwards with p
  rw [coeff,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (div_le_self (by positivity)
    (by exact_mod_cast Nat.factorial_pos k)) (norm_nonneg _)).trans (hs q p)

lemma smooth_prod (u : Kernel) (b : C(Space3,ℂ)) (q r : ℝ)
    (h : Integrable (amp u.φ b q) dxy) :
    Integrable (fun p => amp u.φ b q p * phase r p) dxy ∧
    (∫ p, amp u.φ b q p * phase r p ∂dxy) = smooth (fun _ => b) u.φ 0 q r := by
  have hi : Integrable (fun p => amp u.φ b q p * phase r p) dxy := by
    apply h.norm.mono' ((amp_cont u b q).mul
      (show Continuous (phase r) by unfold phase arg; fun_prop)).aestronglyMeasurable
    filter_upwards with p
    simp only [norm_mul,phase_one,mul_one,le_refl]
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  unfold smooth
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [amp,phase,arg,smul_mul_assoc]
  rw [← mul_assoc, mul_comm (r:ℂ)]

lemma rem_point (n : ℕ) (F : Pair3 → ℂ) {C r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖Complex.exp z‖ = 1 →
    ‖(∑ k ∈ Finset.range (n+1), z^k / k.factorial) - Complex.exp z‖ ≤ C * ‖z‖^(n+1))
    (p : Pair3) :
    ‖(∑ k ∈ Finset.range (n+1), (r:ℂ)^k * coeff F k p) - F p * phase r p‖ ≤
      (C*r^(n+1)) * (‖F p‖ * ‖arg p‖^(n+1)) := by
  have he : (∑ k ∈ Finset.range (n+1), (r:ℂ)^k * coeff F k p) =
      F p * ∑ k ∈ Finset.range (n+1), ((r:ℂ)*arg p)^k / k.factorial := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff,mul_pow]
    ring
  rw [he, phase, ← mul_sub, norm_mul]
  apply (mul_le_mul_of_nonneg_left (h _ (phase_one r p)) (norm_nonneg _)).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_pow]
  exact le_of_eq (by ring)

theorem taylor_uniform (f : Operator.Reflected E D a) (hd : 0 < D) (u : Kernel) (n : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ q : ℝ, ∃ c : ℕ → ℂ,
      c 0 = full (fun t => ⇑(a t)) s q ∧ ∀ r : ℝ, 0 < r →
      ‖(∑ k ∈ Finset.range (n+1), c k * (r:ℂ)^k) -
        smooth (fun t => ⇑(a t)) u.φ s q r‖ ≤ C*s^P*r^(n+1) := by
  obtain ⟨V,P,hV,h⟩ := majorant f hd u (n+1)
  obtain ⟨C,hC,ht⟩ := phase_tail n
  have hall : ∀ᶠ s in atTop, ∀ k ∈ Finset.range (n+1), ∀ q,
      Integrable (coeff (amp u.φ (a s) q) k) dxy :=
    (eventually_all_finite (Finset.range (n+1)).finite_toSet).2 (fun k _ => coeff_int f hd u k)
  refine ⟨C * |∫ p, V p ∂dxy|,P,by positivity,?_⟩
  filter_upwards [h,hall,eventually_ge_atTop (0:ℝ)] with s hs ha hs0 q
  let F := amp u.φ (a s) q
  have h0 : Integrable F dxy := by
    have hz : coeff F 0 = F := by funext p; simp [coeff]
    rw [← hz]
    exact ha 0 (by simp) q
  have hi (r : ℝ) := smooth_prod u (a s) q r h0
  refine ⟨fun k => ∫ p, coeff F k p ∂dxy,?_,?_⟩
  · have he := (hi 0).2
    rw [smooth_zero _ u.mass] at he
    simpa only [coeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,phase,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero] using he
  intro r hr
  let g (k : ℕ) (p : Pair3) := (r:ℂ)^k * coeff F k p
  have hg : ∀ k ∈ Finset.range (n+1), Integrable (g k) dxy :=
    fun k hk => (ha k hk q).const_mul _
  have he : (∑ k ∈ Finset.range (n+1), (∫ p, coeff F k p ∂dxy) * (r:ℂ)^k) =
      ∫ p, ∑ k ∈ Finset.range (n+1), g k p ∂dxy := by
    rw [integral_finset_sum _ hg]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
    exact (integral_smul (μ := dxy) ((r:ℂ)^k) (coeff F k)).symm
  have hsm : smooth (fun t => ⇑(a t)) u.φ s q r = ∫ p, F p * phase r p ∂dxy := (hi r).2.symm
  rw [he,hsm,← integral_sub (integrable_finset_sum _ hg) (hi r).1]
  let B := C*r^(n+1)*s^P
  apply (norm_integral_le_of_norm_le (hV.const_mul B) ?_).trans
  · have hm := integral_smul (μ := dxy) B V
    simp only [smul_eq_mul] at hm
    rw [hm]
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (show 0 ≤ B by dsimp [B]; positivity)).trans
    dsimp only [B]
    exact le_of_eq (by ring)
  filter_upwards with p
  apply (rem_point n F hr ht p).trans
  dsimp only [B]
  rw [mul_assoc (C*r^(n+1))]
  exact mul_le_mul_of_nonneg_left (hs q p) (by positivity)

structure SpectralAverage (m : ℝ) (a : ℝ → Space3 → ℂ) extends Kernel where
  distribution : ∀ S : Set ℝ, IsCompact S → ∀ η : ℝ, 0 < η →
    ∃ (N P : ℕ) (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧
    ∀ᶠ s in atTop, ∀ q ∈ S, ∀ r : ℝ, 0 < r → r ≤ ρ →
      r^N * ‖smooth a φ s q r‖ ≤ C*s^P * Real.exp (s*(η-edgeR m q))

def SpectralAverage.toSmearing {m : ℝ} (T : SpectralAverage m (fun s => ⇑(a s)))
    (f : Operator.Reflected E D a) (hd : 0 < D) : Smearing m (fun s => ⇑(a s)) where
  φ := T.φ
  regular := T.regular
  support := T.support
  mass := T.mass
  distribution := T.distribution
  taylor := by
    intro _ _ n
    obtain ⟨C,P,hC,h⟩ := taylor_uniform f hd T.toKernel n
    refine ⟨C,P,hC,?_⟩
    filter_upwards [h] with s hs q _
    obtain ⟨c,hc,hb⟩ := hs q
    exact ⟨c,hc,fun r hr _ => hb r hr⟩

theorem Operator.average_gap [Nontrivial E] {m : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Operator.Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (SpectralAverage m (fun t => ⇑(a t)))) :
    D/2 ≤ m := by
  apply Operator.smearing_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,⟨f⟩,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,⟨f⟩,hw,⟨T.toSmearing f hd⟩⟩

#print axioms phase_tail
#print axioms moments
#print axioms majorant
#print axioms coeff_int
#print axioms smooth_prod
#print axioms rem_point
#print axioms taylor_uniform
#print axioms SpectralAverage.toSmearing
#print axioms Operator.average_gap
end
end SpinGap
