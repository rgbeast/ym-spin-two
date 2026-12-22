import Shells

/-! Actual momentum phases give the required regularity and norm bounds
of the vectors moving parallel to a reflection plane. -/
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace SpinGap
open Diagonal Operator Modes Flux
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {u v : E}
namespace Diagonal.Resolution

def phase (A : Resolution E) (b : Space3) (x : A.X) :=
  Complex.exp (↑(-Pairing.dot (A.momentum x).2 b) * Complex.I)

lemma phase_norm (A : Resolution E) (b : Space3) (x : A.X) : ‖A.phase b x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def Shift (A : Resolution E) (b : Space3) (u v : E) :=
  ∀ᵐ x ∂A.μ, A.ψ v x = A.phase b x * A.ψ u x

lemma Shift.norm {b : Space3} (h : A.Shift b u v) : ‖v‖ = ‖u‖ := by
  have he : ‖v‖^2 = ‖u‖^2 := by
    rw [← A.norm v, ← A.norm u]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx,norm_mul,phase_norm,one_mul]
  nlinarith [norm_nonneg v,norm_nonneg u]

lemma Created.mul {p : Polarization.Momentum} {t : Polarization.Tensor} {z : ℂ}
    (hz : ∃ c : Ix → Ix → Ix → ℂ, z = ∑ i, ∑ j, ∑ k, c i j k * Polarization.curl p t i j k)
    (w : ℂ) : ∃ c : Ix → Ix → Ix → ℂ, w * z = ∑ i, ∑ j, ∑ k,
      c i j k * Polarization.curl p t i j k := by
  obtain ⟨c,rfl⟩ := hz
  refine ⟨fun i j k => w * c i j k,?_⟩
  simp only [Finset.mul_sum,mul_assoc]

lemma Shift.created {b : Space3} (h : A.Shift b u v) (hu : A.Created u) : A.Created v := by
  filter_upwards [h,hu] with x hx hx'
  rw [hx]
  exact Created.mul hx' _

lemma Created.smul (hu : A.Created u) (a : ℝ) : A.Created (a • u) := by
  filter_upwards [A.scale a u,hu] with x hx hx'
  rw [hx,Complex.real_smul]
  exact Created.mul hx' _

lemma Created.add (hu : A.Created u) (hv : A.Created v) : A.Created (u + v) := by
  rw [show u + v = u - (0 - v) by abel]
  filter_upwards [A.sub u (0-v),A.sub 0 v,A.zero_ae,hu,hv] with x hs he hz hx hy
  obtain ⟨c,hc⟩ := hx
  obtain ⟨d,hd⟩ := hy
  refine ⟨fun i j k => c i j k + d i j k,?_⟩
  rw [hs,he,hz,zero_sub,sub_neg_eq_add,hc,hd]
  simp only [add_mul,Finset.sum_add_distrib]

lemma created_sum (w : Fin 3 → E) (hw : ∀ j, A.Created (w j)) :
    A.Created (∑ j, w j) := by
  rw [Fin.sum_univ_three]
  exact ((hw 0).add (hw 1)).add (hw 2)

lemma cont_shift {V : Plane → E} {b : C(Plane,Space3)}
    (h : ∀ y, A.Shift (b y) u (V y)) : Continuous V := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let f := fun z x => ‖(A.phase (b z) x - A.phase (b y) x) * A.ψ u x‖^2
  have he (z : Plane) : (fun x => ‖A.ψ (V z - V y) x‖^2) =ᶠ[ae A.μ] f z := by
    filter_upwards [A.sub (V z) (V y),h z,h y] with x hx hz hy
    simp only [f,hx,hz,hy,sub_mul]
  have hm : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (f z) A.μ :=
    Eventually.of_forall fun z => (A.square _).aestronglyMeasurable.congr (he z)
  have hb : ∀ᶠ z in 𝓝 y, ∀ᵐ x ∂A.μ, ‖f z x‖ ≤ 2^2 * ‖A.ψ u x‖^2 := by
    filter_upwards with z
    apply ae_of_all
    intro x
    have ht : ‖A.phase (b z) x - A.phase (b y) x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [phase_norm,phase_norm]; norm_num)
    dsimp only [f]
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left (norm_nonneg _) ht 2) (sq_nonneg _)
  have hl : ∀ᵐ x ∂A.μ, Tendsto (fun z => f z x) (𝓝 y) (𝓝 ((fun _ => (0:ℝ)) x)) := by
    apply ae_of_all
    intro x
    have hc : Continuous (fun z => f z x) := by
      dsimp only [f,phase,Pairing.dot]
      fun_prop
    have hh : f y x = 0 := by simp [f]
    exact hh ▸ hc.continuousAt (x := y)
  have ht := tendsto_integral_filter_of_dominated_convergence _ hm hb
    ((A.square u).const_mul _) hl
  rw [integral_zero] at ht
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards with z
  rw [← integral_congr_ae (he z),A.norm,Real.sqrt_sq (norm_nonneg _)]

end Diagonal.Resolution

namespace Operator

/-- The affine distance dependence of each spatial coordinate on a face. -/
def front (d : Direction) (L : ℝ) (j : Fin 3) (y : Plane) :=
  Pairing.vec (position d L y) j

def slope (d : Direction) (j : Fin 3) := front d 1 j 0

lemma front_eq (d : Direction) (L r : ℝ) (j : Fin 3) (y : Plane) :
    Pairing.vec (position d (L+r) y) j = front d L j y + r * slope d j := by
  unfold slope front
  rcases d with ⟨i,b⟩
  fin_cases i <;> fin_cases j <;> cases b <;> simp [position,Pairing.vec] <;> ring

lemma front_cont (d : Direction) (L : ℝ) (j : Fin 3) :
    Continuous (front d L j) := by
  rcases d with ⟨i,b⟩
  unfold front
  fin_cases i <;> fin_cases j <;> simp [position,Pairing.vec] <;> fun_prop

lemma front_norm (d : Direction) (L : ℝ) (j : Fin 3) (y : Plane) :
    ‖front d L j y‖ ≤ ‖L‖ + ‖y‖ := by
  have hl := le_add_of_nonneg_right (a := ‖L‖) (norm_nonneg y)
  have hy := le_add_of_nonneg_left (a := ‖y‖) (norm_nonneg L)
  have h₁ : ‖y.1‖ ≤ ‖L‖ + ‖y‖ := (norm_fst_le y).trans hy
  have h₂ : ‖y.2‖ ≤ ‖L‖ + ‖y‖ := (norm_snd_le y).trans hy
  unfold front
  rcases d with ⟨i,b⟩
  fin_cases i <;> fin_cases j <;> cases b <;> simp [position,Pairing.vec] <;>
    first | simpa using hl | simpa using h₁ | simpa using h₂

/-- The fixed vector is obtained from the positive-time half of the
double reflection. The insertion vectors include the factor -i. -/
structure SpatialFace (A : Resolution E) where
  pair : ℝ → E
  fixed : E
  reflection : ∀ᶠ s in atTop, innerSL ℂ (pair s) (pair s) = innerSL ℂ fixed (A.U 0 s fixed)
  Z : Fin 3 → Plane → E
  source : ∀ j, A.Created (Z j 0)
  parallel : ∀ j, ∃ b : C(Plane,Space3), ∀ y, A.Shift (b y) (Z j 0) (Z j y)

namespace SpatialFace
variable (P : SpatialFace A)

lemma continuity (j : Fin 3) : Continuous (P.Z j) := by
  obtain ⟨_,h⟩ := P.parallel j
  exact Resolution.cont_shift h

lemma norm (j : Fin 3) (y : Plane) : ‖P.Z j y‖ = ‖P.Z j 0‖ := by
  obtain ⟨_,h⟩ := P.parallel j
  exact (h y).norm

lemma created (j : Fin 3) (y : Plane) : A.Created (P.Z j y) := by
  obtain ⟨_,h⟩ := P.parallel j
  exact (h y).created (P.source j)

def B (d : Direction) (L : ℝ) : C(Plane,E) where
  toFun y := ∑ j, front d L j y • P.Z j y
  continuous_toFun := continuous_finset_sum _ fun j _ => (front_cont d L j).smul (P.continuity j)

def C (d : Direction) : C(Plane,E) where
  toFun y := ∑ j, slope d j • P.Z j y
  continuous_toFun := continuous_finset_sum _ fun j _ => continuous_const.smul (P.continuity j)

lemma combination (a : Fin 3 → ℝ) (y : Plane) {B : ℝ} (ha : ∀ j, ‖a j‖ ≤ B) :
    ‖∑ j, a j • P.Z j y‖ ≤ B * ∑ j, ‖P.Z j 0‖ := by
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,P.norm]
  exact mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)

lemma growth (d : Direction) (L : ℝ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ y, ‖P.B d L y‖ ≤ F*(1+‖y‖) ∧ ‖P.C d y‖ ≤ F := by
  let N := ∑ j, ‖P.Z j 0‖
  have hn : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(1+‖L‖)*N,by positivity,?_⟩
  intro y
  constructor
  · apply (P.combination _ y (fun j => front_norm d L j y)).trans
    change (‖L‖+‖y‖)*N ≤ _
    rw [mul_right_comm (1+‖L‖)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg L,norm_nonneg y]) hn
  · apply (P.combination (slope d) y (B := 1) (fun j => by
      simpa [slope] using front_norm d 1 j 0)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hn

def mirror (d : Direction) (L : ℝ) : Mirror A where
  pair := P.pair
  fixed := P.fixed
  norm := P.reflection
  B := P.B d L
  C := P.C d
  created := fun y => ⟨Resolution.created_sum _ fun j => (P.created j y).smul _,
    Resolution.created_sum _ fun j => (P.created j y).smul _⟩
  growth := P.growth d L

lemma read (d : Direction) (L s t : ℝ) (y : Plane) :
    (P.mirror d L).read s y t =
      ∑ j, ↑(Pairing.vec (position d (L+t) y) j) * innerSL ℂ (P.pair s) (A.U 0 t (P.Z j y)) := by
  change innerSL ℂ (P.pair s)
    (A.U 0 t (∑ j, front d L j y • P.Z j y) +
      t • A.U 0 t (∑ j, slope d j • P.Z j y)) = _
  rw [map_add,map_sum,map_sum,← Complex.coe_smul t,_root_.map_smul,smul_eq_mul,map_sum,map_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.coe_smul,← Complex.coe_smul,_root_.map_smul,_root_.map_smul,
    _root_.map_smul,_root_.map_smul,front_eq]
  push_cast
  simp only [smul_eq_mul]
  ring

end SpatialFace

/-- The individual K components, before taking the spatial moment.
There is no norm bound among these data. -/
structure Spatial (A : Resolution E) (v : Fin 3 → ℝ → Space3 → ℂ) where
  radius : ℝ
  pos : 0 < radius
  side : Direction → SpatialFace A
  insert : ∀ᶠ s in atTop, ∀ d : Direction, ∀ y : Plane, ∀ t : ℝ, 0 ≤ t → ∀ j,
    -Complex.I * v j s (position d (radius+t) y) =
      innerSL ℂ ((side d).pair s) (A.U 0 t ((side d).Z j y))

def Spatial.rotation [CompleteSpace E] {a : ℝ → C(Space3,ℂ)}
    {v : Fin 3 → ℝ → Space3 → ℂ} (P : Spatial A v)
    (h : ∀ᶠ s in atTop, ∀ x, a s x = -Complex.I * ∑ j, ↑(Pairing.vec x j) * v j s x) :
    Rotation A a where
  radius := P.radius
  pos := P.pos
  side := fun d => (P.side d).mirror d P.radius
  insert := by
    filter_upwards [h,P.insert] with s hs hi d y t ht
    rw [hs,SpatialFace.read,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hi d y t ht j]
    ring

end Operator
end
end SpinGap

#print axioms SpinGap.Diagonal.Resolution.cont_shift
#print axioms SpinGap.Diagonal.Resolution.Shift.norm
#print axioms SpinGap.Operator.SpatialFace.growth
#print axioms SpinGap.Operator.SpatialFace.read
#print axioms SpinGap.Operator.Spatial.rotation

namespace SpinGap.Flux
open Diagonal
noncomputable section

/-- The two temporal directions and the six spatial directions. -/
abbrev Normal := Option (Fin 3) × Bool

def location (d : Normal) (r : ℝ) (z : Space3) : Space4 :=
  match d.1 with
  | none => (if d.2 then r else -r,z)
  | some j => (z.1,Operator.position (j,d.2) r z.2)

lemma cover (y : Space4) : ∃ (d : Normal) (z : Space3), location d ‖y‖ z = y := by
  obtain ⟨t,x⟩ := y
  rw [Prod.norm_def,Real.norm_eq_abs]
  rcases le_total ‖x‖ |t| with h|h
  · rw [max_eq_left h]
    rcases le_total 0 t with ht|ht
    · exact ⟨(none,true),x,by simp [location,abs_of_nonneg ht]⟩
    · exact ⟨(none,false),x,by simp [location,abs_of_nonpos ht]⟩
  · rw [max_eq_right h]
    obtain ⟨⟨i,b⟩,z,_,he⟩ := Operator.face_cover x
    exact ⟨(some i,b),(t,z),by simp [location,he]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {k : Space4 → ℂ} {L : ℝ}

/-- Quantizations for the full space-time rim at a fixed word separation.
The base insertion is translated parallel to each of eight hyperplanes. -/
structure Exterior (A : Resolution E) (L : ℝ) (k : Space4 → ℂ) where
  fixed : Normal → E
  Z : Normal → E
  source : ∀ d, A.Created (Z d)
  parallel : ∀ d z, ∃ b : Space3, ∃ v : E, A.Shift b (Z d) v ∧
    ∀ r : ℝ, 0 ≤ r → k (location d (L+r) z) = innerSL ℂ (fixed d) (A.U 0 r v)

namespace Exterior
variable (P : Exterior A L k)

def bound : ℝ := ∑ d, (‖P.fixed d‖ + ‖P.Z d‖)

theorem orbit (y : Space4) (hy : L ≤ ‖y‖) :
    ∃ u v : E, ‖u‖ ≤ P.bound ∧ ‖v‖ ≤ P.bound ∧ A.Created v ∧
      k y = innerSL ℂ u (A.U 0 (‖y‖-L) v) := by
  obtain ⟨d,z,hz⟩ := cover y
  obtain ⟨b,v,hv,he⟩ := P.parallel d z
  have hb : ‖P.fixed d‖ + ‖P.Z d‖ ≤ P.bound :=
    Finset.single_le_sum (f := fun i => ‖P.fixed i‖ + ‖P.Z i‖)
      (fun _ _ => by positivity) (Finset.mem_univ d)
  have hk := he (‖y‖-L) (sub_nonneg.mpr hy)
  rw [show L + (‖y‖-L) = ‖y‖ by ring,hz] at hk
  exact ⟨P.fixed d,v,(le_add_of_nonneg_right (norm_nonneg _)).trans hb,
    hv.norm.le.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hb),
    hv.created (P.source _),hk⟩

end Exterior
end
end SpinGap.Flux

#print axioms SpinGap.Flux.cover
#print axioms SpinGap.Flux.Exterior.orbit
