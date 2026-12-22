import Taylor

open Set Filter Topology
namespace SpinGap
noncomputable section

/-- A point in a fixed tube around a pair of allowed energy-momenta.
Only the mean energy and the longitudinal momentum transfer are needed. -/
structure Tube (m τ : ℝ) where
  energy : ℝ
  transfer : ℝ
  near : ∃ p t e f : ℝ, 0 ≤ e ∧ 0 ≤ f ∧ m^2+p^2 ≤ e^2 ∧ m^2+t^2 ≤ f^2 ∧
    |energy - (e+f)/2| ≤ τ ∧ |transfer - (p-t)| ≤ τ

variable {m τ s q r η : ℝ}

lemma Tube.lower (x : Tube m τ) (ht : τ ≤ 1) : -1 ≤ x.energy := by
  obtain ⟨p,t,e,f,he,hf,_,_,ha,_⟩ := x.near
  linarith [(abs_le.mp ha).1]

lemma Tube.edge (x : Tube m τ) (ht : τ ≤ η/2) (hr : r ≤ τ)
    (hq : |q-x.transfer| ≤ r) : edgeR m q - η ≤ x.energy := by
  obtain ⟨p,t,e,f,he,hf,hp,hf',ha,hb⟩ := x.near
  have h : |q-(p-t)| ≤ r+τ :=
    (abs_sub_le q x.transfer (p-t)).trans (add_le_add hq hb)
  unfold edgeR
  linarith [transfer_error m q (p-t), pair_energy he hf hp hf', (abs_le.mp ha).1]

/-- One time unit absorbs every fixed polynomial weight on the tube. -/
lemma absorb_weight (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ E : ℝ, -1 ≤ E → (2+E)^N ≤ A * Real.exp E := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (polynomial 1 N zero_lt_one)
  refine ⟨Real.exp 2 + (max L 1)^N * Real.exp 1, by positivity, ?_⟩
  intro E hE
  rw [add_mul]
  rcases le_total L (2+E) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← Real.exp_add]
    simpa using hL _ h
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc, ← Real.exp_add]
    apply (pow_le_pow_left (by linarith : 0 ≤ 2+E) (h.trans (le_max_left _ 1)) N).trans
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by linarith))

lemma heat_weight {N : ℕ} {A E R : ℝ}
    (hA : 0 ≤ A) (hw : (2+E)^N ≤ A * Real.exp E)
    (hs : 5 ≤ s) (hE : edgeR m q - η ≤ E) (hq : edgeR m q ≤ R)
    (hη : 0 < η) :
    (2+E)^N * Real.exp (-(s-4)*E) ≤
      (A*Real.exp (5*R)) * Real.exp (s*(η-edgeR m q)) := by
  apply (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans
  rw [mul_assoc, mul_assoc A (Real.exp (5*R)), ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hs)]

/-- A single term after differentiating the localized Laplace test.
The complex coefficient contains cutoff and kernel derivatives. -/
structure Term (m τ : ℝ) (N P : ℕ) where
  point : Tube m τ
  timeOrder : ℕ
  scaleOrder : ℕ
  time_le : timeOrder ≤ P
  scale_le : scaleOrder ≤ N
  transverse : ℝ × ℝ
  profile : Space3 → ℂ
  bounded : ∀ y, ‖profile y‖ ≤ 1
  support : ∀ y, 1 < ‖y‖ → profile y = 0

variable {N P : ℕ}

def Term.coord (t : Term m τ N P) (q r : ℝ) : Space3 :=
  ((t.point.transfer-q)/r, t.transverse.1/r, t.transverse.2/r)

def Term.coeff (t : Term m τ N P) (q r : ℝ) := t.profile (t.coord q r)

lemma Term.localized (t : Term m τ N P) (hr : 0 < r) (hz : t.coeff q r ≠ 0) :
    |q-t.point.transfer| ≤ r := by
  have h : ‖t.coord q r‖ ≤ 1 := le_of_not_gt (fun h => hz (t.support _ h))
  have h1 := (norm_fst_le (t.coord q r)).trans h
  change ‖(t.point.transfer-q)/r‖ ≤ 1 at h1
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul,abs_sub_comm] at h1
  exact h1

def Term.test (t : Term m τ N P) (s q r : ℝ) : ℂ :=
  ((s^t.timeOrder / r^t.scaleOrder * Real.exp (-(s-4)*t.point.energy) : ℝ) : ℂ) * t.coeff q r

lemma Term.control (t : Term m τ N P) {A R : ℝ} (hA : 0 ≤ A)
    (hw : ∀ E : ℝ, -1 ≤ E → (2+E)^N ≤ A*Real.exp E)
    (ht : τ ≤ 1) (ht' : τ ≤ η/2) (hs : 5 ≤ s) (hr : 0 < r) (hr' : r ≤ τ)
    (hq : edgeR m q ≤ R) (hη : 0 < η) :
    r^N * ((2+t.point.energy)^N * ‖t.test s q r‖) ≤
      (A*Real.exp (5*R)) * s^P * Real.exp (s*(η-edgeR m q)) := by
  have hs1 : 1 ≤ s := by linarith
  have he := t.point.lower ht
  have h2 : 0 ≤ 2+t.point.energy := by linarith
  by_cases hz : t.coeff q r = 0
  · simp only [test,hz,mul_zero,norm_zero]
    positivity
  have hE := t.point.edge ht' hr' (t.localized hr hz)
  have hb := heat_weight hA (hw _ he) hs hE hq hη
  have hp : r^N * (s^t.timeOrder / r^t.scaleOrder) ≤ s^P := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (s^P)]
    exact mul_le_mul (pow_le_pow_of_le_one hr.le (hr'.trans ht) t.scale_le)
      (pow_le_pow_right hs1 t.time_le) (by positivity) (by positivity)
  rw [test,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply le_trans _ (show s^P * ((A*Real.exp (5*R)) * Real.exp (s*(η-edgeR m q))) ≤ _
    from le_of_eq (by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (show 0 ≤ s^P by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (by positivity))
  apply le_trans _ (le_of_eq (by
    rw [show r^N * (s^t.timeOrder / r^t.scaleOrder) *
        ((2+t.point.energy)^N * Real.exp (-(s-4)*t.point.energy)) =
        r^N * ((2+t.point.energy)^N * (s^t.timeOrder / r^t.scaleOrder *
          Real.exp (-(s-4)*t.point.energy))) by ring]))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (t.bounded (t.coord q r)))
    (by positivity)) (by positivity)

/-- A finite-order estimate on a space of test data. Indices may record
both momentum coordinates and the term of the product rule. -/
structure TubeAction (m τ : ℝ) (a : ℝ → Space3 → ℂ) (u : Kernel) where
  N : ℕ
  P : ℕ
  ι : Type
  term : ι → Term m τ N P
  domain : Submodule ℂ (ι → ℂ)
  action : domain →ₗ[ℂ] ℂ
  C : ℝ
  nonneg : 0 ≤ C
  order : ∀ (v : domain) (B : ℝ), 0 ≤ B →
    (∀ i, (2+(term i).point.energy)^N * ‖v.val i‖ ≤ B) → ‖action v‖ ≤ C*B
  represent : ∀ᶠ s in atTop, ∀ q r : ℝ, 0 < r → r ≤ 1 →
    ∃ v : domain, (∀ i, v.val i = (term i).test s q r) ∧
      action v = smooth a u.φ s q r

variable {a : ℝ → Space3 → ℂ} {u : Kernel}

theorem TubeAction.estimate (T : TubeAction m τ a u)
    (ht : τ ≤ 1) (ht' : τ ≤ η/2) (hη : 0 < η)
    (S : Set ℝ) (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ q ∈ S, ∀ r : ℝ, 0 < r → r ≤ τ →
      r^T.N * ‖smooth a u.φ s q r‖ ≤ C*s^T.P * Real.exp (s*(η-edgeR m q)) := by
  have hc : Continuous (edgeR m) := by unfold edgeR; fun_prop
  obtain ⟨R,hR⟩ := (hS.image hc).bddAbove
  obtain ⟨A,hA,hw⟩ := absorb_weight T.N
  refine ⟨T.C * (A*Real.exp (5*R)), mul_nonneg T.nonneg (by positivity),?_⟩
  filter_upwards [T.represent, eventually_ge_atTop (5:ℝ)] with s hs hs5 q hq r hr hr'
  obtain ⟨v,hv,he⟩ := hs q r hr (hr'.trans ht)
  let z : ℂ := ↑(r^T.N)
  have hz : ‖z‖ = r^T.N := by
    dsimp only [z]
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [← he, ← hz, ← norm_smul, ← map_smul]
  rw [mul_assoc T.C _ (s^T.P), mul_assoc T.C]
  apply T.order _ _ (by positivity)
  intro i
  change (2+(T.term i).point.energy)^T.N * ‖z • v.val i‖ ≤ _
  rw [norm_smul,hz,hv,mul_left_comm]
  exact (T.term i).control hA hw ht ht' hs5 hr hr' (hR (mem_image_of_mem _ hq)) hη

structure LocalizedSpectrum (m : ℝ) (a : ℝ → Space3 → ℂ) extends Kernel where
  tubes : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Nonempty (TubeAction m τ a toKernel)

def LocalizedSpectrum.toAverage (T : LocalizedSpectrum m a) : SpectralAverage m a where
  toKernel := T.toKernel
  distribution := by
    intro S hS η hη
    let τ := min 1 (η/2)
    have ht : 0 < τ := lt_min zero_lt_one (half_pos hη)
    obtain ⟨L⟩ := T.tubes τ ht (min_le_left _ _)
    obtain ⟨C,hC,h⟩ := L.estimate (min_le_left _ _) (min_le_right _ _) hη S hS
    exact ⟨L.N,L.P,C,τ,hC,ht,h⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Operator.localized_gap [Nontrivial E] {D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Operator.Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (LocalizedSpectrum m (fun t => ⇑(a t)))) :
    D/2 ≤ m := by
  apply Operator.average_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toAverage⟩⟩

#print axioms Tube.lower
#print axioms Tube.edge
#print axioms absorb_weight
#print axioms heat_weight
#print axioms Term.localized
#print axioms Term.control
#print axioms TubeAction.estimate
#print axioms LocalizedSpectrum.toAverage
#print axioms Operator.localized_gap
end
end SpinGap
