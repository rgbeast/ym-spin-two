import TubeTotal
import FourierUniqueness
import Mathlib.LinearAlgebra.Dual

/-! A uniqueness theorem for ordered momentum distributions.
Causal support can be enlarged to the coordinate cone used below.
Continue along two lines and invert at strictly positive time gaps. -/
open Set Filter Topology MeasureTheory
namespace SpinGap.Cone
open Tube Profile
noncomputable section

variable {n : ℕ}

def cone (n : ℕ) := {p : Points n | ∀ i, ‖(p i).2‖ ≤ (p i).1}

lemma cone_closed (n : ℕ) : IsClosed (cone n) := by
  rw [cone,setOf_forall]
  exact isClosed_iInter fun i => isClosed_le
    (continuous_snd.comp (continuous_apply i)).norm (continuous_fst.comp (continuous_apply i))

def temporal (y : Points n) : Module.Dual ℝ (Points n) where
  toFun p := ∑ i, (y i).1 * (p i).1
  map_add' := by
    intro p q
    simp only [Pi.add_apply,Prod.fst_add,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r p
    simp only [Pi.smul_apply,Prod.smul_fst,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def positional (y : Points n) : Module.Dual ℝ (Points n) where
  toFun p := ∑ i, Pairing.dot (y i).2 (p i).2
  map_add' := by
    intro p q
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pairing.dot]
    ring
  map_smul' := by
    intro r p
    simp only [smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pairing.dot]
    ring

lemma t_add (x y p : Points n) :
    temporal (x+y) p = temporal x p + temporal y p := by
  simp [temporal,add_mul,Finset.sum_add_distrib]

lemma s_add (x y p : Points n) :
    positional (x+y) p = positional x p + positional y p := by
  simp only [positional,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pairing.dot]
  ring

lemma t_mul (r : ℝ) (x p : Points n) :
    temporal (r • x) p = r * temporal x p := by
  simp [temporal,Finset.mul_sum,mul_assoc]

lemma s_mul (r : ℝ) (x p : Points n) :
    positional (r • x) p = r * positional x p := by
  simp only [positional,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pairing.dot]
  ring

def pairing (n : ℕ) : Points n →ₗ[ℝ] Module.Dual ℝ (Points n) where
  toFun y := temporal y + positional y
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro p
    simp only [LinearMap.add_apply,t_add,s_add]
    ring
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro p
    simp [t_mul,s_mul,mul_add]

lemma pairing_zero (y : Points n) (he : pairing n y = 0) : y = 0 := by
  have hh : temporal y y + positional y y = 0 :=
    congrArg (fun f : Module.Dual ℝ (Points n) => f y) he
  change (∑ i, (y i).1 * (y i).1) + (∑ i, Pairing.dot (y i).2 (y i).2) = 0 at hh
  rw [← Finset.sum_add_distrib] at hh
  have hp (i : Fin n) : 0 ≤ (y i).1 * (y i).1 + Pairing.dot (y i).2 (y i).2 := by
    unfold Pairing.dot
    exact add_nonneg (mul_self_nonneg _) (add_nonneg (add_nonneg
      (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hh i (Finset.mem_univ _)
  unfold Pairing.dot at h
  change y i = (0 : Four)
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith

lemma pairing_surjective (n : ℕ) : Function.Surjective (pairing n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
  exact (injective_iff_map_eq_zero _).mpr (pairing_zero (n := n))

def exponent (n : ℕ) : Points n →L[ℝ] Residual.Form (Points n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => LinearMap.toContinuousLinearMap {
      toFun := fun p => ⟨-temporal y p,positional y p⟩
      map_add' := by
        intro p q
        apply Complex.ext <;> simp [neg_add,add_comm]
      map_smul' := by
        intro r p
        apply Complex.ext <;> simp [Complex.real_smul] }
    map_add' := by
      intro x y
      ext1 p
      change (⟨-temporal (x+y) p,positional (x+y) p⟩ : ℂ) =
        ⟨-temporal x p,positional x p⟩ + ⟨-temporal y p,positional y p⟩
      apply Complex.ext <;> simp [t_add,s_add,neg_add,add_comm]
    map_smul' := by
      intro r y
      ext1 p
      change (⟨-temporal (r • y) p,positional (r • y) p⟩ : ℂ) =
        r • (⟨-temporal y p,positional y p⟩ : ℂ)
      apply Complex.ext <;> simp [t_mul,s_mul,Complex.real_smul] }

lemma exponent_re (y p : Points n) : (exponent n y p).re = -temporal y p := rfl
lemma exponent_im (y p : Points n) : (exponent n y p).im = positional y p := rfl

theorem damping {y : Points n} (hy : y ∈ positive n) :
    exponent n y ∈ Residual.interior (cone n) := by
  have hall : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, c < (y i).1 :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hy i))
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c,hc,h⟩ := (hpos.and hall).exists
  change 0 < c at hc
  refine ⟨c,hc,fun p hp => ?_⟩
  rw [exponent_re,neg_le_neg_iff]
  have he (i : Fin n) : 0 ≤ (p i).1 := (norm_nonneg _).trans (hp i)
  have hn : ‖p‖ ≤ ∑ i, (p i).1 := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => he i))).mpr
    intro i
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (he i),max_eq_left (hp i)]
    exact Finset.single_le_sum (f := fun j => (p j).1) (fun j _ => he j) (Finset.mem_univ i)
  apply (mul_le_mul_of_nonneg_left hn hc.le).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).le (he i)

variable {W : RawTest n →L[ℂ] ℂ} {B : Patch n}

lemma affine (y d : Points n) (t : ℝ) :
    exponent n (y + t • d) = Residual.line (exponent n y) (exponent n d) t := by
  rw [Residual.line,map_add,_root_.map_smul]
  ext1 p
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Complex.real_smul,smul_eq_mul]

theorem section_zero
    (h : ∀ x ∈ B.U, W (Residual.packet (cone n) (exponent n x)) = 0)
    {y : Points n} (hy : y ∈ positive n) :
    W (Residual.packet (cone n) (exponent n y)) = 0 := by
  obtain ⟨x,hx⟩ := B.nonempty
  let d := y - x
  have he : Residual.line (exponent n x) (exponent n d) 1 = exponent n y := by
    simp [Residual.line,d]
  rw [← he]
  apply Residual.line_zero W (damping (B.inside hx)) (he.symm ▸ damping hy)
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x + t • d)).tendsto 0
  filter_upwards [ht (B.isOpen.mem_nhds hx)] with t htx
  rw [← affine]
  exact h _ htx

def shift (x y : Points n) : Points n := fun i => ((x i).1,(y i).2)
def direction (w : Points n) : Points n := fun i => (-(w i).1,0)

lemma represent (x : Points n) (M : Residual.Form (Points n))
    (hM : ∀ p, (M p).re = (exponent n x p).re) :
    ∃ w : Points n, Residual.line (exponent n (shift x w)) (exponent n (direction w))
      Complex.I = M := by
  obtain ⟨w,hw⟩ := pairing_surjective n (Complex.imCLM.comp M).toLinearMap
  refine ⟨w,?_⟩
  ext1 p
  have he : temporal w p + positional w p = (M p).im :=
    congrArg (fun f : Module.Dual ℝ (Points n) => f p) hw
  have h₁ : temporal (direction w) p = -temporal w p := by
    simp [temporal,direction,Finset.sum_neg_distrib]
  have h₂ : positional (direction w) p = 0 := by
    simp [positional,direction,Pairing.dot]
  have h₃ : temporal (shift x w) p = temporal x p := rfl
  have h₄ : positional (shift x w) p = positional w p := rfl
  apply Complex.ext
  · simp [Residual.line,hM p,exponent_re,exponent_im,h₂,h₃]
  · simp [Residual.line,exponent_re,exponent_im,h₁,h₄,← he,add_comm]

/-- The hypotheses involve only the distribution, its support on compact
tests and its Laplace values in a nonempty open Euclidean patch. -/
theorem patch_unique (hs : Carriers.OnCompact (cone n) W)
    (h : ∀ x ∈ B.U, W (Residual.packet (cone n) (exponent n x)) = 0) : W = 0 := by
  obtain ⟨x,hx⟩ := B.nonempty
  have hx' := B.inside hx
  apply Residual.slice_unique hs (damping hx')
  intro M hM
  obtain ⟨w,hw⟩ := represent x M hM
  have hh : M ∈ Residual.interior (cone n) := by
    obtain ⟨c,hc,hd⟩ := damping hx'
    refine ⟨c,hc,fun p hp => ?_⟩
    rw [hM]
    exact hd p hp
  have hy : shift x w ∈ positive n := hx'
  rw [← hw] at hh ⊢
  apply Residual.line_zero W (damping hy) hh
  have ht : Tendsto (fun t : ℝ => shift x w + t • direction w) (𝓝 0) (𝓝 (shift x w)) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => shift x w + t • direction w)).tendsto 0
  filter_upwards [ht ((positive_open n).mem_nhds hy)] with t hty
  rw [← affine]
  exact section_zero h hty

end
end SpinGap.Cone
#print axioms SpinGap.Cone.cone_closed
#print axioms SpinGap.Cone.damping
#print axioms SpinGap.Cone.section_zero
#print axioms SpinGap.Cone.represent
#print axioms SpinGap.Cone.patch_unique
