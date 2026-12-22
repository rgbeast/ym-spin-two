import Windows
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap

/-! A densely defined self-adjoint Hamiltonian in the multiplication
representation. It is recovered from the bounded multiplier (1+E)⁻¹.
This construction requires neither a Ward identity nor a mass threshold. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace SpinGap.Diagonal.Resolution
open Operator
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Resolution E)

lemma plus (u v : E) : ∀ᵐ x ∂A.μ, A.ψ (u + v) x = A.ψ u x + A.ψ v x := by
  filter_upwards [A.sub (u + v) v] with x hx
  rw [add_sub_cancel_right] at hx
  exact (sub_eq_iff_eq_add.mp hx.symm)

def unitInv (e : ℝ) := (1 + max 0 e)⁻¹

def B : Op E := A.mult unitInv

lemma unitInv_ok : Admissible unitInv := by
  have hp (e : ℝ) : 1 ≤ 1 + max 0 e := le_add_of_nonneg_right (le_max_left _ _)
  refine ⟨Continuous.inv₀ (by fun_prop) (fun e => (zero_lt_one.trans_le (hp e)).ne'),1,?_⟩
  intro e
  rw [unitInv,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hp e)))]
  simpa [one_div] using one_div_le_one_div_of_le zero_lt_one (hp e)

lemma shift (u : E) : ∀ᵐ x ∂A.μ, A.ψ (A.B u) x = (1 + A.energy x)⁻¹ • A.ψ u x := by
  filter_upwards [A.eval _ unitInv_ok u,A.physical] with x hx hp
  rw [B,hx,unitInv,max_eq_right hp.future,energy]

lemma injective : Function.Injective A.B := by
  intro u v h
  apply A.unique
  filter_upwards [A.shift u,A.shift v,A.physical] with x hx hy hp
  rw [h,hy] at hx
  have he : 0 ≤ A.energy x := hp.future
  exact smul_right_injective ℂ (by positivity : (1 + A.energy x)⁻¹ ≠ 0) hx.symm

def pairs : Submodule ℂ (E × E) where
  carrier := {p | A.B (p.1 + p.2) = p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨u,v⟩ ⟨x,y⟩ (h : A.B (u+v) = u) (h' : A.B (x+y) = x)
    change A.B (u + x + (v + y)) = u + x
    rw [add_add_add_comm,map_add,h,h']
  smul_mem' := by
    rintro a ⟨u,v⟩ (h : A.B (u+v) = u)
    change A.B (a • u + a • v) = a • u
    rw [← smul_add,_root_.map_smul,h]

def H : E →ₗ.[ℂ] E := A.pairs.toLinearPMap

lemma graph : A.H.graph = A.pairs := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ (h : A.B (x+y) = x) (hz : x = 0)
  change y = 0
  apply A.injective
  simpa [hz] using h

lemma graph_iff (x y : E) : (x,y) ∈ A.H.graph ↔ A.B (x+y) = x := by
  rw [A.graph]
  rfl

lemma closed_H : A.H.IsClosed := by
  change IsClosed (A.H.graph : Set (E × E))
  rw [A.graph]
  exact isClosed_eq (A.B.continuous.comp (continuous_fst.add continuous_snd)) continuous_fst

lemma B_mem (z : E) : (A.B z,z - A.B z) ∈ A.H.graph := by
  rw [graph_iff,add_sub_cancel]

lemma domain_B (z : E) : A.B z ∈ A.H.domain :=
  LinearPMap.mem_domain_of_mem_graph (A.B_mem z)

/-- The maximal multiplication domain, stated without fixing a common
representative on null sets. -/
theorem acts (u v : E) :
    (u,v) ∈ A.H.graph ↔ ∀ᵐ x ∂A.μ, A.ψ v x = A.energy x • A.ψ u x := by
  rw [A.graph_iff]
  constructor
  · intro h
    filter_upwards [A.plus u v,A.shift (u + v),A.physical] with x hx he hp
    have he' : 0 ≤ A.energy x := hp.future
    rw [h,hx,eq_inv_smul_iff₀ (by positivity : 1 + A.energy x ≠ 0),add_smul,
      one_smul,add_right_inj] at he
    exact he.symm
  · intro h
    apply A.unique
    filter_upwards [h,A.plus u v,A.shift (u+v),A.physical] with x hx ha he hp
    have he' : 0 ≤ A.energy x := hp.future
    rw [he,ha,hx,inv_smul_eq_iff₀ (by positivity : 1 + A.energy x ≠ 0),add_smul,one_smul]

variable [CompleteSpace E]

lemma symmetric_B (u v : E) : ⟪A.B u,v⟫_ℂ = ⟪u,A.B v⟫_ℂ :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.sa unitInv_ok) u v

lemma dense_H : Dense (A.H.domain : Set E) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
  intro y hy
  have he (z : E) : ⟪z,A.B y⟫_ℂ = 0 := by
    rw [← A.symmetric_B]
    exact hy _ (A.domain_B z)
  apply A.injective
  rw [map_zero]
  exact ext_inner_left ℂ fun z => by rw [he,inner_zero_right]

omit [CompleteSpace E] in
lemma relation (x : A.H.domain) : A.B (x.val + A.H x) = x.val :=
  (A.graph_iff _ _).mp (A.H.mem_graph x)

lemma symmetric_H : A.H.IsFormalAdjoint A.H := by
  intro x y
  have h := A.symmetric_B (x.val + A.H x) (y.val + A.H y)
  rw [A.relation x,A.relation y,inner_add_right,inner_add_left,add_right_inj] at h
  exact h.symm

theorem selfadjoint_H : IsSelfAdjoint A.H := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (A.symmetric_H.le_adjoint A.dense_H)
  apply LinearPMap.le_of_le_graph
  intro p h
  obtain ⟨q,rfl⟩ := A.H.adjoint.mem_graph_iff'.mp h
  rw [A.graph_iff]
  apply ext_inner_right ℂ
  intro z
  have hs := LinearPMap.adjoint_isFormalAdjoint A.dense_H q ⟨A.B z,A.domain_B z⟩
  have hB : A.H ⟨A.B z,A.domain_B z⟩ = z - A.B z :=
    A.H.mem_graph_snd_inj (A.H.mem_graph ⟨A.B z,A.domain_B z⟩) (A.B_mem z) rfl
  rw [hB] at hs
  change ⟪A.H.adjoint q,A.B z⟫_ℂ = ⟪q.val,z-A.B z⟫_ℂ at hs
  rw [A.symmetric_B,inner_add_left,hs,inner_sub_right]
  abel

omit [CompleteSpace E] in
/-- Norms and the inner product force complex linearity a.e. No
coherent choice of pointwise representatives is required. -/
lemma complex_scale (c : ℂ) (u : E) :
    ∀ᵐ x ∂A.μ, A.ψ (c • u) x = c • A.ψ u x := by
  by_cases hc : c = 0
  · simpa [hc] using A.zero_ae
  by_cases hu : u = 0
  · filter_upwards [A.zero_ae] with x hx
    simp [hu,hx]
  let F := fun x => ⟪A.ψ (c • u) x,A.ψ u x⟫_ℂ
  have hi : Integrable F A.μ := by
    by_contra hn
    have he := A.pair (c • u) u
    rw [integral_undef hn,inner_smul_left,inner_self_eq_norm_sq_to_K] at he
    apply (mul_ne_zero (show (starRingEnd ℂ) c ≠ 0 by simpa using hc) _) he
    exact pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
  let G := fun x => ‖A.ψ (c • u) x - c • A.ψ u x‖^2
  have he : G = fun x => ‖A.ψ (c • u) x‖^2 - 2 * (c * F x).re + ‖c‖^2 * ‖A.ψ u x‖^2 := by
    funext x
    simp only [G,F,norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,mul_pow]
    rfl
  have h₁ := (A.square (c • u)).sub (((hi.const_mul c).re).const_mul 2)
  have h₂ := (A.square u).const_mul (‖c‖^2)
  have hg : Integrable G A.μ := by rw [he]; exact h₁.add h₂
  have hn : ∫ x, G x ∂A.μ = 0 := by
    rw [he]
    erw [integral_add h₁ h₂]
    simp only [Pi.sub_apply]
    rw [integral_sub (A.square _) (((hi.const_mul c).re).const_mul 2)]
    rw [A.norm,integral_mul_left,integral_re (hi.const_mul c),integral_mul_left,
      show (∫ x, F x ∂A.μ) = ⟪c • u,u⟫_ℂ from (A.pair _ _).symm,
      ← inner_smul_right,inner_self_eq_norm_sq_to_K,integral_mul_left,A.norm]
    simp only [← RCLike.ofReal_pow,RCLike.ofReal_re,norm_smul]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hg).mp hn
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

section
omit [CompleteSpace E]

lemma norm_mono {u v : E} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᵐ x ∂A.μ, ‖A.ψ v x‖ ≤ C * ‖A.ψ u x‖) : ‖v‖ ≤ C * ‖u‖ := by
  apply (abs_le_of_sq_le_sq' _ (mul_nonneg hc (norm_nonneg _))).2
  rw [← A.norm,mul_pow,← A.norm u]
  have he := integral_smul (μ := A.μ) (C^2) (fun x => ‖A.ψ u x‖^2)
  simp only [smul_eq_mul] at he
  rw [← he]
  apply integral_mono_ae (A.square _) ((A.square u).const_mul _)
  filter_upwards [h] with x hx
  simpa [mul_pow] using pow_le_pow_left (norm_nonneg _) hx 2

def multC (f : ℝ → ℂ) : Op E :=
  A.mult (fun e => (f e).re) + Complex.I • A.mult (fun e => (f e).im)

lemma multC_eval {f : ℝ → ℂ} {C : ℝ} (hf : Continuous f)
    (hb : ∀ e, ‖f e‖ ≤ C) (u : E) :
    ∀ᵐ x ∂A.μ, A.ψ (A.multC f u) x = f (A.energy x) * A.ψ u x := by
  have hr : Admissible (fun e => (f e).re) :=
    ⟨Complex.continuous_re.comp hf,C,fun e => (Complex.abs_re_le_abs _).trans (hb e)⟩
  have hi : Admissible (fun e => (f e).im) :=
    ⟨Complex.continuous_im.comp hf,C,fun e => (Complex.abs_im_le_abs _).trans (hb e)⟩
  let r := A.mult (fun e => (f e).re)
  let i := A.mult (fun e => (f e).im)
  filter_upwards [A.plus (r u) (Complex.I • i u),A.complex_scale Complex.I (i u),
    A.eval _ hr u,A.eval _ hi u] with x hx hy hz hw
  change A.ψ (r u + Complex.I • i u) x = _
  rw [hx,hy]
  dsimp only [r,i,energy]
  rw [hz,hw,Complex.real_smul,Complex.real_smul,smul_eq_mul]
  calc
    _ = (↑(f (A.p x 0)).re + ↑(f (A.p x 0)).im * Complex.I) * A.ψ u x := by ring
    _ = _ := by rw [Complex.re_add_im]

lemma multC_norm {f : ℝ → ℂ} {C : ℝ} (hf : Continuous f)
    (hc : 0 ≤ C) (hb : ∀ e, ‖f e‖ ≤ C) : ‖A.multC f‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro u
  apply A.norm_mono hc
  filter_upwards [A.multC_eval hf hb u] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

variable {A} {o : Vacuum.State E} {u v : E}

lemma zero_fiber (hv : A.UniqueVacuum o) :
    ⟪o.Ω,u⟫_ℂ = 0 ↔ ∀ᵐ x ∂A.μ, A.energy x = 0 → A.ψ u x = 0 := by
  constructor
  · intro hu
    filter_upwards [vacuum_orthogonal hv hu] with x hx hz
    exact Classical.byContradiction fun hn => (hx hn).ne hz.symm
  · intro hu
    have h : o.P u = 0 := by
      apply A.unique
      filter_upwards [hv u,hu,A.zero_ae] with x hx he hz
      rw [hx,hz]
      split_ifs with h₀
      · exact he h₀
      rfl
    rw [← o.fix, o.symmetric, h, inner_zero_right]

lemma vacuum_H (hv : A.UniqueVacuum o) :
    (u, (0 : E)) ∈ A.H.graph ↔ o.P u = u := by
  rw [A.acts]
  constructor
  · intro h
    apply A.unique
    filter_upwards [hv u,h,A.zero_ae] with x hx he hz
    rw [hx]
    split_ifs with hh
    · rfl
    rw [hz] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hh |>.symm
  · intro h
    filter_upwards [hv u,A.zero_ae] with x hx hz
    rw [h] at hx
    rw [hz]
    split_ifs at hx with hh
    · rw [hh,zero_smul]
    rw [hx,smul_zero]

lemma reduced (hv : A.UniqueVacuum o) (h : (u,v) ∈ A.H.graph) :
    ⟪o.Ω,v⟫_ℂ = 0 := by
  apply (zero_fiber hv).mpr
  filter_upwards [(A.acts _ _).mp h] with x hx hz
  rw [hx,hz,zero_smul]

lemma equation (u v : E) (z : ℂ) :
    (u,v + z • u) ∈ A.H.graph ↔
      ∀ᵐ x ∂A.μ, (↑(A.energy x) - z) * A.ψ u x = A.ψ v x := by
  rw [A.acts]
  apply eventually_congr
  filter_upwards [A.plus v (z • u),A.complex_scale z u] with x hx he
  rw [hx,he,smul_eq_mul,Complex.real_smul,sub_mul,sub_eq_iff_eq_add]
  exact eq_comm

end
end
end SpinGap.Diagonal.Resolution

#print axioms SpinGap.Diagonal.Resolution.acts
#print axioms SpinGap.Diagonal.Resolution.closed_H
#print axioms SpinGap.Diagonal.Resolution.dense_H
#print axioms SpinGap.Diagonal.Resolution.selfadjoint_H
#print axioms SpinGap.Diagonal.Resolution.complex_scale
#print axioms SpinGap.Diagonal.Resolution.multC_eval
#print axioms SpinGap.Diagonal.Resolution.vacuum_H
#print axioms SpinGap.Diagonal.Resolution.reduced
#print axioms SpinGap.Diagonal.Resolution.equation
