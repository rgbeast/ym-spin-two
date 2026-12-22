import Support
import Mathlib.Analysis.Distribution.SchwartzSpace

open Set Filter Topology
namespace SpinGap
noncomputable section

abbrev Momenta := (ℝ × Space3) × (ℝ × Space3)
abbrev Tests := SchwartzMap Momenta ℂ
abbrev Tempered := Tests →L[ℂ] ℂ
abbrev DerivSpace (j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => Momenta) ℂ

def jet (j : ℕ) (x : Momenta) : Tests →ₗ[ℂ] DerivSpace j where
  toFun f := iteratedFDeriv ℝ j f x
  map_add' f g := by
    change iteratedFDeriv ℝ j (⇑f + ⇑g) x = _
    rw [iteratedFDeriv_add_apply (f.smooth _) (g.smooth _)]
  map_smul' c f := by
    change iteratedFDeriv ℝ j (c • ⇑f) x = _
    rw [iteratedFDeriv_const_smul_apply (f.smooth _)]
    rfl

theorem finite_order (W : Tempered) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : Tests) (B : ℝ), 0 ≤ B →
      (∀ k ≤ K, ∀ j ≤ K, ∀ x : Momenta, ‖x‖^k * ‖jet j x f‖ ≤ B) →
      ‖W f‖ ≤ C * B := by
  let p := (normSeminorm ℂ ℂ).comp W.toLinearMap
  have hp : Continuous p := W.continuous.norm
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ Momenta ℂ) p hp
  let K := s.sup (fun i => max i.1 i.2)
  refine ⟨K,C,C.coe_nonneg,?_⟩
  intro f B hB h
  apply (hc f).trans
  change (C : ℝ) * (s.sup (schwartzSeminormFamily ℂ Momenta ℂ)) f ≤ _
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  apply Seminorm.finset_sup_apply_le hB
  intro i hi
  have hK : max i.1 i.2 ≤ K := Finset.le_sup (f := fun i => max i.1 i.2) hi
  exact SchwartzMap.seminorm_le_bound ℂ i.1 i.2 f hB
    (h i.1 ((le_max_left _ _).trans hK) i.2 ((le_max_right _ _).trans hK))

variable {m τ : ℝ} {a : ℝ → Space3 → ℂ} {u : Kernel}

/-- Each row combines the terms of the product rule at one momentum. -/
structure Row (ι : Type) (j : ℕ) where
  indices : Finset ι
  factor : ι → DerivSpace j

def Row.eval {ι : Type} {j : ℕ} (R : Row ι j) : (ι → ℂ) →ₗ[ℂ] DerivSpace j where
  toFun v := ∑ i ∈ R.indices, v i • R.factor i
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact add_smul (v i) (w i) (R.factor i)
  map_smul' c v := by simp [mul_smul,Finset.smul_sum]

def InTube (τ : ℝ) (x : Momenta) : Prop :=
  ∃ z : Momenta, ‖x-z‖ ≤ τ/2 ∧ ‖z.1.2‖ ≤ z.1.1 ∧ ‖z.2.2‖ ≤ z.2.1

lemma InTube.weight {x : Momenta} (h : InTube τ x) (ht : τ ≤ 1) :
    ‖x‖ ≤ 4 * (2+(x.1.1+x.2.1)/2) := by
  obtain ⟨z,hz,h1,h2⟩ := h
  have ha := (norm_nonneg _).trans h1
  have hb := (norm_nonneg _).trans h2
  have hm : ‖z‖ ≤ z.1.1 + z.2.1 := by
    rw [Prod.norm_def z,Prod.norm_def z.1,Prod.norm_def z.2, Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ha,abs_of_nonneg hb]
    exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hl : ‖x.1.1-z.1.1‖ ≤ τ/2 :=
    (norm_fst_le (x-z).1).trans ((norm_fst_le (x-z)).trans hz)
  have hr : ‖x.2.1-z.2.1‖ ≤ τ/2 :=
    (norm_fst_le (x-z).2).trans ((norm_snd_le (x-z)).trans hz)
  rw [Real.norm_eq_abs, abs_le] at hl hr
  have hu := norm_add_le (x-z) z
  rw [sub_add_cancel] at hu
  linarith

structure JetSystem (m τ : ℝ) (K : ℕ) where
  N : ℕ
  P : ℕ
  large : K ≤ N
  ι : Type
  term : ι → Term m τ N P
  row : ∀ j : ℕ, Momenta → Row ι j
  L : ℝ
  nonneg : 0 ≤ L
  uniform : ∀ j ≤ K, ∀ x, ∑ i ∈ (row j x).indices, ‖(row j x).factor i‖ ≤ L
  geometry : ∀ j ≤ K, ∀ x, ∀ i ∈ (row j x).indices,
    InTube τ x ∧ (term i).point.energy = (x.1.1+x.2.1)/2 ∧
    (term i).point.transfer = x.1.2.1-x.2.2.1

namespace JetSystem
variable {K : ℕ} (J : JetSystem m τ K)

def graph : Submodule ℂ ((J.ι → ℂ) × Tests) where
  carrier := {p | ∀ j ≤ K, ∀ x, jet j x p.2 = (J.row j x).eval p.1}
  zero_mem' := by intro j _ x; simp
  add_mem' := by
    intro v w hv hw j hj x
    simp only [Prod.snd_add, Prod.fst_add, map_add, hv j hj x, hw j hj x]
  smul_mem' := by
    intro c v hv j hj x
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul, hv j hj x]

def coords : J.graph →ₗ[ℂ] (J.ι → ℂ) :=
  (LinearMap.fst ℂ (J.ι → ℂ) Tests).comp J.graph.subtype

def testMap : J.graph →ₗ[ℂ] Tests :=
  (LinearMap.snd ℂ (J.ι → ℂ) Tests).comp J.graph.subtype

lemma control (ht : τ ≤ 1) (v : J.graph) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, (2+(J.term i).point.energy)^J.N * ‖J.coords v i‖ ≤ B)
    (k : ℕ) (hk : k ≤ K) (j : ℕ) (hj : j ≤ K) (x : Momenta) :
    ‖x‖^k * ‖jet j x (J.testMap v)‖ ≤ 4^K * B * J.L := by
  let R := J.row j x
  have he : jet j x (J.testMap v) = ∑ i ∈ R.indices, J.coords v i • R.factor i :=
    v.property j hj x
  rw [he]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (J.uniform j hj x) (show 0 ≤ (4:ℝ)^K * B by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul (J.coords v i) (R.factor i), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h1 : 1 ≤ 2+(J.term i).point.energy := by linarith [(J.term i).point.lower ht]
  have h2 : ‖x‖^k ≤ (4:ℝ)^K * (2+(J.term i).point.energy)^J.N := by
    obtain ⟨htube,he,_⟩ := J.geometry j hj x i hi
    have hw := htube.weight ht
    rw [← he] at hw
    apply (pow_le_pow_left (norm_nonneg _) hw k).trans
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right (by norm_num) hk)
      (pow_le_pow_right h1 (hk.trans J.large)) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

lemma section_exists : ∃ g : ↥(LinearMap.range J.coords) →ₗ[ℂ] J.graph, ∀ y, J.coords (g y) = y.val := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective J.coords.rangeRestrict
    (LinearMap.range_rangeRestrict J.coords)
  refine ⟨g,fun y => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg y)
end JetSystem

/-- Only individual test identities are required, with no estimate on W. -/
def Represents (J : JetSystem m τ K) (W : Tempered) (a : ℝ → Space3 → ℂ) (u : Kernel) :=
  ∀ᶠ s in atTop, ∀ q r : ℝ, 0 < r → r ≤ 1 →
    ∃ f : Tests, W f = smooth a u.φ s q r ∧
      ∀ j ≤ K, ∀ x, jet j x f = (J.row j x).eval (fun i => (J.term i).test s q r)

theorem build_action (ht : τ ≤ 1) (W : Tempered)
    (hr : ∀ K : ℕ, ∃ J : JetSystem m τ K, Represents J W a u) :
    Nonempty (TubeAction m τ a u) := by
  obtain ⟨K,C,hC,ho⟩ := finite_order W
  obtain ⟨J,hJ⟩ := hr K
  obtain ⟨g,hg⟩ := J.section_exists
  have hL := J.nonneg
  let w := W.toLinearMap.comp J.testMap
  have bound : ∀ (v : J.graph) (B : ℝ), 0 ≤ B →
      (∀ i, (2+(J.term i).point.energy)^J.N * ‖J.coords v i‖ ≤ B) →
      ‖w v‖ ≤ (C*4^K*J.L)*B := by
    intro v B hB hv
    exact (ho (J.testMap v) (4^K*B*J.L) (by positivity)
      (J.control ht v hB hv)).trans_eq (by ring)
  have factor : ∀ (v : J.graph), w (g (J.coords.rangeRestrict v)) = w v := by
    intro v
    let d := g (J.coords.rangeRestrict v) - v
    have hd : J.coords d = 0 := by
      dsimp only [d]
      rw [map_sub,hg]
      exact sub_self _
    have h := bound d 0 le_rfl (by intro i; simp [hd])
    rw [mul_zero, norm_le_zero_iff] at h
    dsimp only [d] at h
    rwa [map_sub, sub_eq_zero] at h
  refine ⟨⟨J.N,J.P,J.ι,J.term,LinearMap.range J.coords,w.comp g,
    C*4^K*J.L,by positivity,?_,?_⟩⟩
  · intro y B hB hy
    apply bound (g y) B hB
    rw [hg]
    exact hy
  filter_upwards [hJ] with s hs q r h0 h1
  obtain ⟨f,hf,hjet⟩ := hs q r h0 h1
  let v : J.graph := ⟨(fun i => (J.term i).test s q r, f), hjet⟩
  exact ⟨J.coords.rangeRestrict v, fun _ => rfl, (factor v).trans hf⟩

structure SchwartzSpectrum (m : ℝ) (a : ℝ → Space3 → ℂ) extends Kernel where
  W : Tempered
  tests : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ K : ℕ,
    ∃ J : JetSystem m τ K, Represents J W a toKernel

def SchwartzSpectrum.toLocalized (T : SchwartzSpectrum m a) : LocalizedSpectrum m a where
  toKernel := T.toKernel
  tubes := fun τ h ht => build_action ht T.W (T.tests τ h ht)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Operator.schwartz_gap [Nontrivial E] {D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Operator.Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (SchwartzSpectrum m (fun t => ⇑(a t)))) :
    D/2 ≤ m := by
  apply Operator.localized_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,⟨T.toLocalized⟩⟩

#print axioms finite_order
#print axioms InTube.weight
#print axioms JetSystem.control
#print axioms JetSystem.section_exists
#print axioms build_action
#print axioms SchwartzSpectrum.toLocalized
#print axioms Operator.schwartz_gap
end
end SpinGap
