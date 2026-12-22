import SpatialProbe

/-! Uniform error on the spatial cube gives a controlled additive
error on the compact shear test. Sparse upper bounds suffice. -/
open Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace SpinGap

theorem Sharp.sparse {f : ℝ → ℝ} {d b : ℝ} (h : Sharp f d) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ t in atTop, f t ≤ c * Real.exp (-(t*b))) ↔ b ≤ d := by
  constructor
  · rintro ⟨c,hc,hu⟩
    by_contra! hd
    obtain ⟨r,hdr,hrb⟩ := exists_between hd
    obtain ⟨t,ht,h₁,h₂,h₃⟩ := (hu.and_eventually ((eventually_gt_atTop (0:ℝ)).and
      ((eventually_gt_atTop (Real.log c / (b-r))).and ((tendsto_order.mp h.limit).2 r hdr)))).exists
    have he := Real.log_le_log (h.pos h₁.le) ht
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at he
    rw [div_lt_iff h₁] at h₃
    linarith [(div_lt_iff (sub_pos.mpr hrb)).mp h₂]
  · intro hb
    obtain ⟨c,hc,hu⟩ := h.best.mpr hb
    exact ⟨c,hc,hu.frequently⟩

namespace Shear.Box
noncomputable section
variable {G H : Space3 → ℂ} {x u : Space3} {a ε : ℝ} {i : Bool}

lemma step_cont (a : ℝ) (i : Bool) (u : Space3) (hc : Continuous G) :
    Continuous (step a i u G) := by
  cases i
  · have h : Continuous (fun x : Space3 => ∫ y in (-a)..a, G (x + y • u)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry
      fun_prop
    exact h.div_const _
  · unfold step
    simp only [if_true]
    fun_prop

lemma block_cont (a : ℝ) (i : Bool) (hc : Continuous G) :
    Continuous (block a i G) := by
  unfold block
  repeat' apply step_cont
  exact hc

def cost (a : ℝ) (i : Bool) (ε : ℝ) := if i then ε / a else ε

lemma step_bound (ha : 0 < a) (hg : Continuous G) (hh : Continuous H)
    (h : ∀ y ∈ Icc (-a) a, ‖G (x + y • u) - H (x + y • u)‖ ≤ ε) :
    ‖step a i u G x - step a i u H x‖ ≤ cost a i ε := by
  have he : -a ≤ a := by linarith
  cases i
  · have h1 : Continuous (fun y : ℝ => G (x + y • u)) := by fun_prop
    have h2 : Continuous (fun y : ℝ => H (x + y • u)) := by fun_prop
    have hs := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a)
      (f := fun y => G (x + y • u) - H (x + y • u))
      (fun y hy => h y (by rw [uIoc_of_le he] at hy; exact Ioc_subset_Icc_self hy))
    simp only [step,cost,Bool.false_eq_true,if_false]
    rw [← sub_div,← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha,div_le_iff₀ (by positivity : 0 < 2*a)]
    rwa [sub_neg_eq_add,abs_of_pos (add_pos ha ha),← two_mul] at hs
  · simp only [step,cost,if_true]
    rw [← sub_div,sub_sub_sub_comm,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ha,div_le_iff₀ (by positivity : 0 < 2*a)]
    apply le_trans (norm_sub_le _ _)
    exact (add_le_add (h a ⟨he,le_rfl⟩) (h (-a) ⟨le_rfl,he⟩)).trans
      (le_of_eq (by field_simp; ring))

lemma block_bound (ha : 0 < a) (hg : Continuous G) (hh : Continuous H)
    (h : ∀ y : Space3, ‖y‖ ≤ 2*a → ‖G (x+y) - H (x+y)‖ ≤ ε) :
    ‖block a i G x - block a i H x‖ ≤ ε/a^2 := by
  have he : cost a false (cost a (!i) (cost a false (cost a false (cost a i
      (cost a true ε))))) = ε/a^2 := by
    cases i <;> simp [cost,pow_two,div_eq_mul_inv] <;> ring
  rw [← he]
  unfold block
  apply step_bound ha (by (repeat' apply step_cont); exact hg) (by (repeat' apply step_cont); exact hh)
  rintro p ⟨hp,hp'⟩
  apply step_bound ha (by (repeat' apply step_cont); exact hg) (by (repeat' apply step_cont); exact hh)
  rintro p' ⟨hq,hq'⟩
  apply step_bound ha (by (repeat' apply step_cont); exact hg) (by (repeat' apply step_cont); exact hh)
  rintro r ⟨hr,hr'⟩
  apply step_bound ha (by (repeat' apply step_cont); exact hg) (by (repeat' apply step_cont); exact hh)
  rintro r' ⟨hs,hs'⟩
  apply step_bound ha (step_cont _ _ _ hg) (step_cont _ _ _ hh)
  rintro y ⟨hy,hy'⟩
  apply step_bound ha hg hh
  rintro y' ⟨hz,hz'⟩
  simp only [add_assoc]
  apply h
  simp only [Prod.norm_def,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_one,mul_zero,add_zero,zero_add,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma mirror_cont (h : Continuous G) : Continuous (mirror G) :=
  Complex.continuous_conj.comp (h.comp continuous_neg)

theorem channel_bound (ha : 0 < a) (hg : Continuous G) (hh : Continuous H)
    (h : ∀ x : Space3, ‖x‖ ≤ 4*a → ‖G x - H x‖ ≤ ε) :
    |channel a i G - channel a i H| ≤ ε/a^4 := by
  unfold channel
  rw [← Complex.sub_re]
  apply le_trans (Complex.abs_re_le_abs _)
  rw [show ε/a^4 = ε/a^2/a^2 by ring]
  apply block_bound ha (mirror_cont (block_cont a i hg)) (mirror_cont (block_cont a i hh))
  intro y hy
  rw [zero_add,mirror,mirror,← map_sub,RCLike.norm_conj]
  apply block_bound ha hg hh
  intro z hz
  apply h
  apply le_trans (norm_add_le _ _)
  rw [norm_neg]
  linarith

theorem stability {F F' : ℝ → Space3 → ℂ} {t : ℝ}
    (ha : 0 < a) (hg : Continuous (F t)) (hh : Continuous (F' t))
    (h : ∀ x : Space3, ‖x‖ ≤ 4*a → ‖F t x - F' t x‖ ≤ ε) :
    |localSignal a F t - localSignal a F' t| ≤ 4*ε/a^4 := by
  rw [localSignal,localSignal,← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (channel_bound (i := true) ha hg hh h) (channel_bound (i := false) ha hg hh h))
    (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)


lemma spatial_cont (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν] {t : ℝ}
    (ht : 0 ≤ t) : Continuous (spatial τ ν t) := by
  let f := fun k => (↑(density τ ν t k) : ℂ)
  have h := represents τ ν ht
  apply continuous_of_dominated (bound := fun k => ‖f k‖)
    (F := fun x k => f k * phase k x)
  · exact fun x => (h.integrable x).aestronglyMeasurable
  · intro x
    filter_upwards with k
    rw [norm_mul,phase_norm,mul_one]
  · exact h.int.norm
  · filter_upwards with k
    unfold phase Pairing.dot
    fun_prop

/-- The approximate data and the error bound are required only at the
same arbitrarily large times. No uniform estimate over the full space
or control for all intermediate times is used. -/
def Observation (a D : ℝ) (G F : ℝ → Space3 → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ t in atTop, Continuous (G t) ∧
    localSignal a G t ≤ C * Real.exp (-(t*D)) ∧
    ∀ x : Space3, ‖x‖ ≤ 4*a → ‖F t x - G t x‖ ≤ C * Real.exp (-(t*D))

theorem Observation.threshold {d D : ℝ} {G F : ℝ → Space3 → ℂ}
    (h : Observation a D G F) (ha : 0 < a) (hc : ∀ t : ℝ, 0 ≤ t → Continuous (F t))
    (hs : Sharp (localSignal a F) d) : D ≤ d := by
  obtain ⟨C,hC,h⟩ := h
  apply hs.sparse.mp
  refine ⟨C + 4*C/a^4,by positivity,?_⟩
  refine (h.and_eventually (eventually_ge_atTop (0:ℝ))).mono ?_
  rintro t ⟨⟨hg,hu,hx⟩,ht⟩
  have he := (abs_le.mp (stability ha (hc _ ht) hg hx)).2
  rw [add_mul,show 4*C/a^4 * Real.exp (-(t*D)) = 4*(C*Real.exp (-(t*D)))/a^4 by ring]
  linarith

end
end Shear.Box
end SpinGap
#print axioms SpinGap.Sharp.sparse
#print axioms SpinGap.Shear.Box.block_bound
#print axioms SpinGap.Shear.Box.channel_bound
#print axioms SpinGap.Shear.Box.stability
#print axioms SpinGap.Shear.Box.spatial_cont
#print axioms SpinGap.Shear.Box.Observation.threshold
