import WardCutoff
import Translations

/-! From the finite local Ward identity for ordinary compactly supported
smooth cutoffs to the data of the cutoff-removal theorem. The stress
tensor is only tested away from the external word supports. -/
open Set Filter Topology MeasureTheory
namespace SpinGap.Flux
open Diagonal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {v : Fin 3 → Space3 → ℂ} {κ Q : ℂ}

/-- Conservation identifies the flux for any two separating cutoffs.
Only the difference of the cutoffs is tested against the divergence. -/
theorem Stress.flux_independent {F : Set Space4} (T : Stress (calculus F))
    (b : Ix) (v w : WardCut F) : T.flux b v.grad = T.flux b w.grad := by
  let z : Test F := ⟨(fun y => v.χ y - w.χ y),v.smooth.sub w.smooth,by
    simp only [sub_eq_add_neg]
    exact v.compact.add w.compact.neg',by
      intro y hy
      filter_upwards [v.values y hy,w.values y hy] with x hx hx'
      simp [hx,hx']⟩
  have he (a) : (calculus F).D a z = v.grad a - w.grad a := by
    apply Subtype.ext
    funext y
    change fderiv ℝ (fun y => v.χ y - w.χ y) y (axis a) =
      fderiv ℝ v.χ y (axis a) - fderiv ℝ w.χ y (axis a)
    rw [fderiv_sub (v.smooth.differentiable le_top y) (w.smooth.differentiable le_top y)]
    rfl
  have h := T.conserved b z
  simp only [he,map_sub,Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

/-- The k components are the ordinary functions representing the weak
curl off the external word. Their values on F can be assigned arbitrarily. -/
structure LocalWard (A : Resolution E) (v : Fin 3 → Space3 → ℂ) (κ Q : ℂ) where
  S : Region
  stress : Stress (calculus S.F)
  one : ∃ w : WardCut S.F, Q = κ * stress.flux 0 w.grad
  k : Ix → Ix → Space4 → ℂ
  regular : ∀ a c y, y ∉ S.F → ContinuousAt (k a c) y
  pair : ∀ a c (f : Test S.F),
    stress.K a 0 c f = ∫ y, ↑(f.val y) * k a c y ∂dy
  read : ∀ j x, v j x = ∫ t, ↑(Window.η t) * k j.succ 0 (t,x)
  exterior : ∀ a c, Exterior A S.L (k a c)

namespace LocalWard
variable (W : LocalWard A v κ Q)

theorem ward (w : WardCut W.S.F) : Q = κ * W.stress.flux 0 w.grad := by
  obtain ⟨u,h⟩ := W.one
  rw [← W.stress.flux_independent 0 u w]
  exact h

lemma integrable (a c : Ix) (f : Test W.S.F) :
    Integrable (fun y => (↑(f.val y) : ℂ) * W.k a c y) dy := by
  have hc : HasCompactSupport (fun y => (↑(f.val y) : ℂ)) :=
    f.property.2.1.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ W.S.F
  · have hz : (fun z => (↑(f.val z) : ℂ) * W.k a c z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [f.property.2.2 y hy] with z he
      simp [he]
    exact (continuousAt_congr hz).mpr continuousAt_const
  exact (Complex.continuous_ofReal.comp f.property.1.continuous).continuousAt.mul
    (W.regular a c y hy)

def R (n : ℕ) := 1 + max W.S.L n

lemma ge (n : ℕ) : 1 ≤ W.R n := by
  have he := (Nat.cast_nonneg (α := ℝ) n).trans (le_max_right W.S.L n)
  unfold R
  linarith

lemma pos (n : ℕ) : 0 < W.R n := zero_lt_one.trans_le (W.ge n)

lemma radius (n : ℕ) : W.S.L < W.R n := by
  unfold R
  linarith [le_max_left W.S.L (n:ℝ)]

lemma grows (n : ℕ) : (n:ℝ) ≤ W.R n := by
  unfold R
  linarith [le_max_right W.S.L (n:ℝ)]

def w (n : ℕ) (a c : Ix) (y : Space4) : ℂ :=
  ↑(coord a y * Window.rim (W.R n) c y)

def ρ (n : ℕ) (x : Space3) : ℂ := ↑(Window.cube ((W.R n)⁻¹ • x))

lemma plateau (x : Space3) : ∀ᶠ n in atTop, W.ρ n x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)]
    with n hn
  have he : ‖(W.R n)⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (W.pos n).le),
      inv_mul_le_iff₀ (W.pos n),mul_one]
    exact hn.trans (W.grows n)
  rw [ρ,Window.cube_one he,Complex.ofReal_one]

def rim (a c : Ix) : Rim A (fun n =>
    W.stress.K a 0 c ((calculus W.S.F).X a (W.S.outer (W.radius n) (W.pos n) c))) where
  w := fun n => W.w n a c
  k := W.k a c
  rep := fun n => W.pair a c ((calculus W.S.F).X a (W.S.outer (W.radius n) (W.pos n) c))
  meas := fun n =>
    (W.integrable a c ((calculus W.S.F).X a
      (W.S.outer (W.radius n) (W.pos n) c))).aestronglyMeasurable
  L := W.S.L
  escapes := by
    intro n y hy
    have he : W.R n ≤ ‖y‖ := by
      by_contra! h
      exact hy (by simp [w,(Window.rim_zero c h).eq_of_nhds])
    exact ⟨(W.radius n).le.trans he,(W.grows n).trans he⟩
  B := (Window.rim_bound a c).choose
  bound := by
    intro n y
    change ‖(↑(coord a y * Window.rim (W.R n) c y) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact (Window.rim_bound a c).choose_spec _ _
  C := (W.exterior a c).bound
  orbit := (W.exterior a c).orbit

def middle (n : ℕ) (j : Fin 3) : Test W.S.F :=
  (calculus W.S.F).X j.succ (W.S.mid (W.R n) (W.pos n))

lemma section_eq (n : ℕ) (j : Fin 3) :
    (fun x => ∫ t, (↑((W.middle n j).val (t,x)) : ℂ) * W.k j.succ 0 (t,x)) =
      (fun x => W.ρ n x * (↑(Pairing.vec x j) * v j x)) := by
  funext x
  rw [W.read,← mul_assoc]
  have he := integral_smul (μ := (volume : Measure ℝ)) (W.ρ n x * ↑(Pairing.vec x j))
    (fun t => (↑(Window.η t) : ℂ) * W.k j.succ 0 (t,x))
  simp only [smul_eq_mul] at he
  rw [← he]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (↑(coord j.succ (t,x) * Window.center (W.R n) (t,x)) : ℂ) * _ = _
  rw [Window.center_eq (W.ge n),space_coord,ρ]
  push_cast
  ring

def tests : Tests A v κ Q where
  V := Test W.S.F
  ops := calculus W.S.F
  stress := W.stress
  mid := fun n => W.S.mid (W.R n) (W.pos n)
  outer := fun n => W.S.outer (W.radius n) (W.pos n)
  closed := by
    intro n a c
    rw [← W.S.grad (W.radius n) (W.pos n) c,← W.S.grad (W.radius n) (W.pos n) a]
    exact WardCut.closed _ _ _
  ward := by
    intro n
    have he := W.ward (W.S.cut (W.radius n) (W.pos n))
    exact he.trans (congrArg (fun g => κ * W.stress.flux 0 g)
      (funext (W.S.grad (W.radius n) (W.pos n))))
  rim := W.rim
  ρ := W.ρ
  size := by
    intro n x
    rw [ρ,Complex.norm_real]
    exact Window.cube_size _
  plateau := W.plateau
  int := by
    intro n j
    rw [← W.section_eq n j]
    exact (W.integrable j.succ 0 (W.middle n j)).integral_prod_right
  read := by
    intro n j
    rw [← W.section_eq n j]
    exact (W.pair j.succ 0 (W.middle n j)).trans (integral_prod_symm _
      (W.integrable j.succ 0 (W.middle n j)))

include W in
/-- Continuity of the time-smeared insertion follows from regularity
away from the external words, even if k has no regularity at the words. -/
lemma continuous (j : Fin 3) : Continuous (v j) := by
  let g : Space4 → ℂ := fun y => ↑(Window.η y.1) * W.k j.succ 0 y
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ W.S.F
    · have hz : g =ᶠ[𝓝 y] fun _ => 0 := by
        have hh : (1:ℝ)/2 < ‖y.1‖ := by
          rw [Real.norm_eq_abs,lt_abs]
          rcases W.S.apart y hy with h|h
          · left; linarith
          · right; linarith
        filter_upwards [continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hh)] with z h
        have he : Window.η z.1 = 0 := by
          by_contra hn
          exact (not_lt.mpr (Window.η_support hn)) h
        simp [g,he]
      exact (continuousAt_congr hz).mpr continuousAt_const
    exact (Complex.continuous_ofReal.comp
      (Window.η_smooth.continuous.comp continuous_fst)).continuousAt.mul
      (W.regular _ _ _ hy)
  have he : v j = fun x => ∫ t, g (t,x) := funext (W.read j)
  rw [he,continuous_iff_continuousOn_univ]
  apply continuousOn_integral_of_compact_support (f := fun x t => g (t,x))
    (isCompact_closedBall (0:ℝ) (1/2)) (hc.comp continuous_swap).continuousOn
  intro x t _ ht
  have hh : Window.η t = 0 := by
    by_contra hn
    exact ht (by rw [Metric.mem_closedBall,dist_zero_right]; exact Window.η_support hn)
  simp [g,hh]

end LocalWard
end
end SpinGap.Flux

#print axioms SpinGap.Flux.LocalWard.integrable
#print axioms SpinGap.Flux.LocalWard.plateau
#print axioms SpinGap.Flux.LocalWard.section_eq
#print axioms SpinGap.Flux.LocalWard.tests

#print axioms SpinGap.Flux.LocalWard.continuous

#print axioms SpinGap.Flux.Stress.flux_independent
#print axioms SpinGap.Flux.LocalWard.ward
