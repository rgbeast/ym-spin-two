import Shells

/-! The open energy cut as a strong limit of bounded continuous multipliers.
The input to the gap theorem need not contain any interval projections. -/
namespace SpinGap.Diagonal.Resolution
open Filter MeasureTheory Set Topology
open scoped Classical InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Resolution E)

section Approximation
variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
  (hc : ∀ n, Continuous (f n)) (hb : ∀ n e, |f n e| ≤ 1)
  (hl : ∀ e, Tendsto (fun n => f n e) atTop (𝓝 (g e)))

include hc hb hl
lemma approx_cauchy (u : E) : CauchySeq (fun n => A.mult (f n) u) := by
  have ht : Tendsto (fun p : ℕ × ℕ => A.mult (f p.1) u - A.mult (f p.2) u)
      atTop (𝓝 0) := by
    apply A.strong_zero u _ (fun p e => f p.1 e - f p.2 e)
    · exact Eventually.of_forall fun p => by
        filter_upwards [A.sub (A.mult (f p.1) u) (A.mult (f p.2) u),
          A.eval (f p.1) ⟨hc _,1,hb _⟩ u,A.eval (f p.2) ⟨hc _,1,hb _⟩ u] with x hx hy hz
        rw [hx,hy,hz,sub_smul]
    · intro e
      rw [← prod_atTop_atTop_eq]
      simpa [Function.comp_def] using ((hl e).comp (tendsto_fst (g := atTop (α := ℕ)))).sub
        ((hl e).comp tendsto_snd)
    · exact Eventually.of_forall fun p e =>
        (abs_sub _ _).trans (by linarith [hb p.1 e,hb p.2 e])
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa [dist_eq_norm] using ht.norm

lemma approx_eval (u v : E) (hv : Tendsto (fun n => A.mult (f n) u) atTop (𝓝 v)) :
    ∀ᵐ x ∂A.μ, A.ψ v x = g (A.energy x) • A.ψ u x := by
  let F := fun (n : ℕ) x => ‖A.ψ (A.mult (f n) u - v) x‖^2
  let G := fun x => ‖g (A.energy x) • A.ψ u x - A.ψ v x‖^2
  let B := fun x => 2 * ‖A.ψ u x‖^2 + 2 * ‖A.ψ v x‖^2
  have hi : Integrable B A.μ :=
    ((A.square u).const_mul 2).add ((A.square v).const_mul 2)
  have hm (n) : AEStronglyMeasurable (F n) A.μ := (A.square _).aestronglyMeasurable
  have he : ∀ᵐ x ∂A.μ, ∀ n, F n x = ‖f n (A.energy x) • A.ψ u x - A.ψ v x‖^2 := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [A.sub (A.mult (f n) u) v,A.eval (f n) ⟨hc _,1,hb _⟩ u] with x hx hy
    simp only [F,hx,hy,energy]
  have bound (n) : ∀ᵐ x ∂A.μ, ‖F n x‖ ≤ B x := by
    filter_upwards [he] with x hx
    rw [hx,Real.norm_of_nonneg (sq_nonneg _)]
    apply le_trans (pow_le_pow_left (norm_nonneg _) (norm_sub_le _ _) 2)
    rw [norm_smul,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right (hb n (A.energy x)) (norm_nonneg (A.ψ u x))
    rw [one_mul] at h
    apply le_trans (pow_le_pow_left (by positivity)
      (add_le_add h (le_refl ‖A.ψ v x‖)) 2)
    dsimp only [B]
    nlinarith [sq_nonneg (‖A.ψ u x‖ - ‖A.ψ v x‖)]
  have ht : ∀ᵐ x ∂A.μ, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    filter_upwards [he] with x hx
    simp_rw [hx]
    exact (((hl (A.energy x)).smul_const (A.ψ u x)).sub_const (A.ψ v x)).norm.pow 2
  have hg : Integrable G A.μ := by
    apply hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht)
    filter_upwards [ht,ae_all_iff.mpr bound] with x hx hy using le_of_tendsto' hx.norm hy
  have hz : ∫ x, G x ∂A.μ = 0 := by
    apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ hm hi bound ht)
    simp only [F,A.norm]
    simpa using (hv.sub_const v).norm.pow 2
  have hg₀ := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hg).mp hz
  filter_upwards [hg₀] with x hx
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))).symm

end Approximation

variable [CompleteSpace E]

/-- The whole continuous calculus may be used to construct bounded
pointwise limits with a common unit bound. -/
theorem realize_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hc : ∀ n, Continuous (f n)) (hb : ∀ n e, |f n e| ≤ 1)
    (hl : ∀ e, Tendsto (fun n => f n e) atTop (𝓝 (g e))) :
    ∃ L : Operator.Op E, ∀ u, ∀ᵐ x ∂A.μ, A.ψ (L u) x = g (A.energy x) • A.ψ u x := by
  choose L hL using fun u => cauchySeq_tendsto_of_complete (A.approx_cauchy hc hb hl u)
  have lin : IsBoundedLinearMap ℂ L := by
    refine ⟨⟨?_,?_⟩,1,one_pos,?_⟩
    · intro u v
      apply tendsto_nhds_unique (hL (u + v))
      simpa only [map_add] using (hL u).add (hL v)
    · intro c u
      apply tendsto_nhds_unique (hL (c • u))
      simpa only [_root_.map_smul] using (hL u).const_smul c
    · intro u
      apply le_of_tendsto' (hL u).norm
      intro n
      exact ((A.mult (f n)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (A.op_bound (hc n) zero_le_one (hb n)) (norm_nonneg _))
  exact ⟨lin.toContinuousLinearMap,fun u => A.approx_eval hc hb hl u _ (hL u)⟩

/-- Vanishes at *both* endpoints even for spectra with atoms. -/
def openApprox (b : ℝ) (n : ℕ) (e : ℝ) : ℝ := min 1 (max 0 (n * min e (b-e)))

def window (b e : ℝ) : ℝ := if e ∈ Ioo 0 b then 1 else 0

lemma approx_limit (b e : ℝ) :
    Tendsto (fun n => openApprox b n e) atTop (𝓝 (window b e)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : e ∈ Ioo 0 b
  · have hp : 0 < min e (b-e) := lt_min h.1 (sub_pos.mpr h.2)
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
      (eventually_ge_atTop (1:ℝ))] with n hn
    rw [openApprox,window,if_pos h,min_eq_left (le_max_of_le_right hn)]
  · have hn : min e (b-e) ≤ 0 := by
      apply le_of_not_gt
      intro he
      exact h ⟨(lt_min_iff.mp he).1,sub_pos.mp (lt_min_iff.mp he).2⟩
    filter_upwards with n
    rw [openApprox,window,if_neg h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) hn),min_eq_right zero_le_one]

theorem exists_cut (b : ℝ) :
    ∃ L : Operator.Op E, ∀ u, ∀ᵐ x ∂A.μ,
    A.ψ (L u) x = if A.energy x ∈ Ioo 0 b then A.ψ u x else 0 := by
  have hc (n) : Continuous (openApprox b n) := by unfold openApprox; fun_prop
  have hb (n e) : |openApprox b n e| ≤ 1 := by
    unfold openApprox
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  obtain ⟨L,hL⟩ := A.realize_limit hc hb (approx_limit b)
  refine ⟨L,fun u => ?_⟩
  filter_upwards [hL u] with x hx
  rw [hx,window]
  split_ifs <;> simp

def projections : A.Projections where
  cut b := (A.exists_cut b).choose
  apply b := (A.exists_cut b).choose_spec

variable {A}
omit [CompleteSpace E] in
lemma Projections.idem (P : A.Projections) (b : ℝ) : P.cut b * P.cut b = P.cut b := by
  ext u
  change P.cut b (P.cut b u) = P.cut b u
  apply A.unique
  filter_upwards [P.apply b (P.cut b u),P.apply b u] with x hx hz
  rw [hx,hz]
  split_ifs <;> rfl

lemma Projections.sa (P : A.Projections) (b : ℝ) : IsSelfAdjoint (P.cut b) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪P.cut b u, v⟫_ℂ = ⟪u,P.cut b v⟫_ℂ
  rw [A.pair,A.pair u]
  apply integral_congr_ae
  filter_upwards [P.apply b u,P.apply b v] with x hx hy
  rw [hx,hy]
  split_ifs <;> simp

end
end SpinGap.Diagonal.Resolution

#print axioms SpinGap.Diagonal.Resolution.approx_cauchy
#print axioms SpinGap.Diagonal.Resolution.approx_eval
#print axioms SpinGap.Diagonal.Resolution.realize_limit
#print axioms SpinGap.Diagonal.Resolution.exists_cut
#print axioms SpinGap.Diagonal.Resolution.projections
#print axioms SpinGap.Diagonal.Resolution.Projections.idem
#print axioms SpinGap.Diagonal.Resolution.Projections.sa
