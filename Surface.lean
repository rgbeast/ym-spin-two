import Vacuum
import Diagonal

/-! Removing the Ward cutoff using only the high-energy insertion. -/
open Filter Set MeasureTheory Topology
namespace SpinGap.Flux
open Diagonal
noncomputable section
abbrev Space4 := ℝ × Space3
abbrev dy : Measure Space4 := (volume : Measure ℝ).prod dx
local instance haar4 : dy.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume dx

/-- A rim term is a pairing with a bounded weight escaping to infinity.
For each fixed separation its insertion is a separated heat matrix element.
The vectors, time origin and bound may all depend on that separation. -/
structure Rim {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Resolution E) (r : ℕ → ℂ) where
  w : ℕ → Space4 → ℂ
  k : Space4 → ℂ
  rep : ∀ n, r n = ∫ y, w n y * k y ∂dy
  meas : ∀ n, AEStronglyMeasurable (fun y => w n y * k y) dy
  L : ℝ
  escapes : ∀ n y, w n y ≠ 0 → L ≤ ‖y‖ ∧ (n : ℝ) ≤ ‖y‖
  B : ℝ
  bound : ∀ n y, ‖w n y‖ ≤ B
  C : ℝ
  orbit : ∀ y, L ≤ ‖y‖ → ∃ (u v : E),
    ‖u‖ ≤ C ∧ ‖v‖ ≤ C ∧ A.Created v ∧ k y = innerSL ℂ u (A.U 0 (‖y‖-L) v)

variable {D : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma decay4 (hd : 0 < D) :
    Integrable (fun y : Space4 => Real.exp (-(D * ‖y‖))) dy := by
  let n := FiniteDimensional.finrank ℝ Space4 + 1
  have hi : Integrable (fun y : Space4 => (1 + ‖y‖) ^ (-(n : ℝ))) dy := by
    apply integrable_one_add_norm
    dsimp [n]
    exact_mod_cast Nat.lt_succ_self _
  obtain ⟨r,hr⟩ := eventually_atTop.1 (tail_weight hd n)
  let f := fun y : Space4 => Real.exp (-(D * ‖y‖))
  have hc : Continuous f := by dsimp only [f]; fun_prop
  let U := Metric.closedBall (0:Space4) (max r 1)
  have hin : IntegrableOn f U dy :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hc.continuousOn
  have hout : IntegrableOn f Uᶜ dy := by
    apply (hi.integrableOn (s := Uᶜ)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (s := Uᶜ) measurableSet_closedBall.compl] with y hy
    have h : max r 1 < ‖y‖ := by simpa [U,Metric.mem_closedBall] using hy
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (le_mul_of_one_le_left (Real.exp_pos _).le ((le_max_right _ _).trans h.le)).trans
      ((hr _ ((le_max_left _ _).trans h.le)).trans
       (mul_le_of_le_one_left (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
  exact integrableOn_univ.mp (by simpa using hin.union hout)

variable {A : Resolution E}

lemma Rim.vanish {r : ℕ → ℂ} (R : Rim A r) (hd : 0 < D) (hs : A.CurlFloor D) :
    Tendsto r atTop (𝓝 0) := by
  let F := fun n y => R.w n y * R.k y
  have hi := (decay4 hd).const_mul (|R.B| * |R.C| * |R.C| * Real.exp (D*R.L))
  have hlim : ∀ᵐ y ∂dy, Tendsto (fun n => F n y) atTop (𝓝 ((fun _ : Space4 => (0:ℂ)) y)) := by
    apply ae_of_all
    intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖y‖)] with n hn
    have hz : R.w n y = 0 := Classical.byContradiction fun h => (not_le.mpr hn) (R.escapes n y h).2
    simp [F,hz]
  have hbound : ∀ n, ∀ᵐ y ∂dy, ‖F n y‖ ≤
      |R.B| * |R.C| * |R.C| * Real.exp (D*R.L) * Real.exp (-(D*‖y‖)) := by
    intro n
    apply ae_of_all
    intro y
    by_cases hz : R.w n y = 0
    · simp only [F,hz,zero_mul,norm_zero]
      positivity
    obtain ⟨u,v,hu,hv,hg,hk⟩ := R.orbit y (R.escapes n y hz).1
    have ht := A.decay hd (sub_nonneg.mpr (R.escapes n y hz).1)
    rw [← A.unchanged hd hs hg] at hk
    have ht' := ((A.U D (‖y‖-R.L)).le_opNorm v).trans (mul_le_mul ht (hv.trans (le_abs_self _))
      (norm_nonneg _) (Real.exp_pos _).le)
    have h := (norm_inner_le_norm (𝕜 := ℂ) u (A.U D (‖y‖-R.L) v)).trans
      (mul_le_mul (hu.trans (le_abs_self _)) ht' (norm_nonneg _) (abs_nonneg _))
    dsimp only [F]
    rw [norm_mul,hk]
    apply (mul_le_mul ((R.bound n y).trans (le_abs_self _)) h (norm_nonneg _)
      (abs_nonneg _)).trans
    rw [show -(D*(‖y‖-R.L)) = D*R.L + -(D*‖y‖) by ring,Real.exp_add]
    exact le_of_eq (by ring)
  have ht := tendsto_integral_of_dominated_convergence _ R.meas hi hbound hlim
  rw [integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (R.rep n).symm)

/-- Local tests at one word separation. The Ward hypothesis is only at
finite cutoff. The central component identity is just evaluation against
the compact spatial cutoff after the time smearing. -/
structure Tests {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Resolution E) (v : Fin 3 → Space3 → ℂ) (κ Q : ℂ) where
  V : Type
  [group : AddCommGroup V]
  ops : Calculus V
  stress : Stress ops
  mid : ℕ → V
  outer : ℕ → Ix → V
  closed : ∀ n a c, ops.D a ((if c = 0 then mid n else 0) + outer n c) =
    ops.D c ((if a = 0 then mid n else 0) + outer n a)
  ward : ∀ n, Q = κ * stress.flux 0 (fun c => (if c = 0 then mid n else 0) + outer n c)
  rim : ∀ a c, Rim A (fun n => stress.K a 0 c (ops.X a (outer n c)))
  ρ : ℕ → Space3 → ℂ
  size : ∀ n x, ‖ρ n x‖ ≤ 1
  plateau : ∀ x, ∀ᶠ n in atTop, ρ n x = 1
  int : ∀ n j, Integrable (fun x => ρ n x * (↑(Pairing.vec x j) * v j x)) dx
  read : ∀ n (j : Fin 3), stress.K j.succ 0 0 (ops.X j.succ (mid n)) =
    ∫ x, ρ n x * (↑(Pairing.vec x j) * v j x) ∂dx

attribute [instance] Tests.group
namespace Tests
variable {v : Fin 3 → Space3 → ℂ} {κ Q : ℂ} (u : Tests A v κ Q)

include u in
lemma vanish (hd : 0 < D) (hs : A.CurlFloor D) :
    Tendsto (fun n => u.stress.moment 0 (u.outer n)) atTop (𝓝 0) := by
  have h (c : Ix) : Tendsto (fun n => ∑ a, u.stress.K a 0 c (u.ops.X a (u.outer n c)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum
      (a := fun _ => (0:ℂ)) Finset.univ (fun a _ => (u.rim a c).vanish hd hs)
  simpa only [Finset.sum_const_zero, Stress.moment] using tendsto_finset_sum
    (a := fun _ => (0:ℂ)) Finset.univ (fun c _ => h c)

lemma middle (a : Space3 → ℂ) (hi : Integrable a dx)
    (ha : ∀ x, a x = -Complex.I * ∑ j, ↑(Pairing.vec x j) * v j x) :
    Tendsto (fun n => ∑ j : Fin 3, u.stress.K j.succ 0 0 (u.ops.X j.succ (u.mid n)))
      atTop (𝓝 (Complex.I * ∫ x, a x ∂dx)) := by
  let F := fun n x => u.ρ n x * a x
  have he (n : ℕ) (x : Space3) :
      Complex.I * F n x = ∑ j, u.ρ n x * (↑(Pairing.vec x j) * v j x) := by
    dsimp only [F]
    rw [ha, ← Finset.mul_sum]
    linear_combination -(u.ρ n x * ∑ j, ↑(Pairing.vec x j) * v j x) * Complex.I_sq
  have hf (n : ℕ) : Integrable (F n) dx := by
    have h := (integrable_finset_sum Finset.univ (fun j _ => u.int n j)).const_mul (-Complex.I)
    exact h.congr (ae_of_all _ fun x => by
      dsimp only
      rw [← he, ← mul_assoc, neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_mul])
  have hlim : ∀ᵐ x ∂dx, Tendsto (fun n => F n x) atTop (𝓝 (a x)) := by
    apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [u.plateau x] with n hn
    simp [F,hn]
  have hbound (n : ℕ) : ∀ᵐ x ∂dx, ‖F n x‖ ≤ ‖a x‖ := by
    apply ae_of_all
    intro x
    rw [show F n x = u.ρ n x * a x from rfl, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (u.size n x)
  have ht := tendsto_integral_of_dominated_convergence _ (fun n => (hf n).aestronglyMeasurable)
    hi.norm hbound hlim
  apply (ht.const_mul Complex.I).congr'
  apply Eventually.of_forall
  intro n
  have hmul := integral_smul (μ := dx) Complex.I (F n)
  simp only [smul_eq_mul,he] at hmul
  simp only [u.read]
  exact hmul.symm.trans (integral_finset_sum _ (fun j _ => u.int n j))

include u in
/-- Removal of the outer boundary precedes taking a large word separation. -/
theorem ward_limit (hd : 0 < D) (hs : A.CurlFloor D) (hk : κ ≠ 0) (a : Space3 → ℂ) (hi : Integrable a dx)
    (ha : ∀ x, a x = -Complex.I * ∑ j, ↑(Pairing.vec x j) * v j x) :
    (∫ x, a x ∂dx) = 2 * Complex.I / κ * Q := by
  have ht := (u.middle a hi ha).add (u.vanish hd hs)
  have ht' : Tendsto (fun n => u.stress.moment 0
      (fun c => (if c = 0 then u.mid n else 0) + u.outer n c)) atTop (𝓝 (-2*(Q/κ))) := by
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [u.stress.compact_flux 0 _ (u.closed n)]
    apply (congrArg (fun z : ℂ => -2 * (z/κ)) (u.ward n)).trans
    dsimp only
    rw [mul_div_cancel_left₀ _ hk]
  simp only [u.stress.split_moment, add_zero] at ht'
  rw [add_zero] at ht
  have eq := tendsto_nhds_unique ht ht'
  field_simp [hk] at eq ⊢
  linear_combination -Complex.I * eq + ((∫ x, a x ∂dx) * κ) * Complex.I_sq

end Tests
end
end SpinGap.Flux

#print axioms SpinGap.Flux.Rim.vanish
#print axioms SpinGap.Flux.Tests.ward_limit
