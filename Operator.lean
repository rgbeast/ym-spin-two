import Continuation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Complex Set Filter Topology
open MeasureTheory hiding map_smul
open scoped InnerProductSpace
namespace SpinGap
noncomputable section
namespace Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

variable {T : Op E} {D σ : ℝ} {K : Type} [TopologicalSpace K] [CompactSpace K]
  {M : Modes D K}

/-- The spectral parameter is the bounded inverse energy. -/
structure Chart (T : Op E) (M : Modes D K) (σ ω : ℝ) where
  sa : IsSelfAdjoint T
  node : C(spectrum ℂ T, K)
  freq : ∀ z, M.freq (node z) = ω
  invEnergy : ∀ z, M.p (node z) = σ * (z.val).re

namespace Chart
variable {ω : ℝ} (P : Chart T M σ ω)

def calcOp : C(spectrum ℂ T, ℂ) →L[ℂ] Op E :=
  cfcL (R := ℂ) P.sa.isStarNormal

def R (x : ℝ) : Op E := P.calcOp ((M.resol x).comp P.node)

omit [CompactSpace K] in
lemma resolvent {x : ℝ} (hd : 0 < D) :
    P.R x * (1 + (I * σ * x) • T) = 1 := by
  let ι := (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
  let φ := cfcHom (R := ℂ) P.sa.isStarNormal
  have hid : φ ι = T := cfcHom_id P.sa.isStarNormal
  have he : (M.resol x).comp P.node * (1 + (I * σ * x) • ι) = 1 := by
    apply ContinuousMap.ext
    intro z
    change M.resol x (P.node z) * (1 + I * σ * x * z.val) = 1
    have hx : (x : ℂ) ∈ slit D := Or.inr (by simpa using hd)
    rw [M.resol_eval hx]
    have heq : 1 + I * σ * x * z.val = 1 + (x : ℂ) * (I * M.p (P.node z)) := by
      rw [P.invEnergy, ofReal_mul, ← P.sa.mem_spectrum_eq_re z.property]
      ring
    rw [heq, inv_mul_cancel₀ (no_pole (M.support _) hx)]
  have h := congrArg φ he
  rw [map_mul, map_add, map_one, map_smul, hid] at h
  exact h

omit [CompactSpace K] in
lemma identity (hd : 0 < D) (x : ℝ) (v : E) :
    P.R x v + (I * σ * x) • P.R x (T v) = v := by
  have h := congrArg (fun A : Op E => A v) (P.resolvent (x := x) hd)
  simpa [ContinuousLinearMap.mul_apply] using h
end Chart

def modulate (c : ℂ) (u : ℝ → E) (t : ℝ) : E := lap c t • u t

omit [CompleteSpace E] in
lemma primitive {R : Op E} {c : ℂ} {u : ℝ → E} {t : ℝ}
    (hi : ∀ v, R v + c • R (T v) = v)
    (hd : HasDerivAt (fun y => T (u y)) (-(u t)) t) :
    HasDerivAt (fun y => R (T (modulate c u y))) (-(modulate c u t)) t := by
  have h := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have h' : HasDerivAt (fun y => R (T (u y))) (-R (u t)) t := by
    rw [← map_neg]
    exact h
  simp only [modulate, map_smul]
  convert (lap_deriv c t).smul h' using 1
  rw [mul_smul, neg_smul, smul_neg, smul_neg, ← neg_add, ← smul_add, hi]

/-- No Fourier-space assumption. T is the bounded inverse of the energy
    generator on the subspace carrying the orbit. -/
structure Orbit (T : Op E) (u : ℝ → E) : Prop where
  cont : Continuous u
  deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun y => T (u y)) (-(u t)) t
  int0 : IntegrableOn u (Ioi 0)
  int1 : IntegrableOn (fun t : ℝ => t • u t) (Ioi 0)
  lim0 : Tendsto u atTop (𝓝 0)
  lim1 : Tendsto (fun t : ℝ => t • u t) atTop (𝓝 0)

omit [CompleteSpace E] in
lemma oscillation {c : ℂ} (hc : c.re = 0) (u : ℝ → E) (t : ℝ) :
    ‖modulate c u t‖ = ‖u t‖ := by
  rw [modulate,norm_smul, norm_eq_abs,lap,Complex.abs_exp]
  simp [mul_re,hc]

omit [CompleteSpace E] in
lemma mod_cont (c : ℂ) {u : ℝ → E} (hu : Continuous u) :
    Continuous (modulate c u) :=
  (continuous_iff_continuousAt.mpr fun t => (lap_deriv c t).continuousAt).smul hu

omit [CompleteSpace E] in
lemma mod_int {c : ℂ} (hc : c.re = 0) {u : ℝ → E} (hu : Continuous u)
    (hi : IntegrableOn u (Ioi 0)) : IntegrableOn (modulate c u) (Ioi 0) :=
  hi.norm.mono' (mod_cont c hu).aestronglyMeasurable
    (ae_of_all _ fun t => (oscillation hc u t).le)

omit [CompleteSpace E] in
lemma mod_lim {c : ℂ} (hc : c.re = 0) {u : ℝ → E} (hl : Tendsto u atTop (𝓝 0)) :
    Tendsto (modulate c u) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [oscillation hc]
  exact tendsto_zero_iff_norm_tendsto_zero.mp hl

lemma moments {u : ℝ → E} {R : Op E} {c : ℂ} (hc : c.re = 0)
    (hi : ∀ v, R v + c • R (T v) = v) (h : Orbit T u) :
    (∫ t in Ioi (0:ℝ), modulate c u t) = R (T (u 0)) ∧
    (∫ t in Ioi (0:ℝ), t • modulate c u t) = R (T (R (T (u 0)))) := by
  let S := R.comp T
  let w := modulate c u
  have h0 : w 0 = u 0 := by simp [w,modulate,lap]
  have h1 : (fun t : ℝ => t • w t) = modulate c (fun t : ℝ => t • u t) := by
    funext t
    exact smul_comm t (lap c t) (u t)
  have hder (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun y => S (w y)) (-w t) t := primitive hi (h.deriv t ht)
  have hw := mod_cont c h.cont
  have hw0 : IntegrableOn w (Ioi 0) := mod_int hc h.cont h.int0
  have hw1 : IntegrableOn (fun t : ℝ => t • w t) (Ioi 0) := by
    rw [h1]
    exact mod_int hc (continuous_id.smul h.cont) h.int1
  have hl0 : Tendsto (fun t => S (w t)) atTop (𝓝 0) := by
    simpa using (S.continuous.tendsto 0).comp (mod_lim hc h.lim0)
  have hl1 : Tendsto (fun t : ℝ => t • S (w t)) atTop (𝓝 0) := by
    have hlt : Tendsto (fun t : ℝ => t • w t) atTop (𝓝 0) := by
      rw [h1]
      exact mod_lim hc h.lim1
    simpa [Function.comp_def] using (S.continuous.tendsto 0).comp hlt
  have eq0 : (∫ t in Ioi (0:ℝ), w t) = S (u 0) := by
    have he := integral_Ioi_of_hasDerivAt_of_tendsto
      (S.continuous.comp hw).continuousWithinAt hder hw0.neg hl0
    rw [integral_neg,zero_sub,Function.comp_apply] at he
    rw [← h0]
    exact neg_injective he
  refine ⟨eq0,?_⟩
  have hf : Continuous (fun t : ℝ => t • S (w t)) :=
    continuous_id.smul (S.continuous.comp hw)
  have hsi := S.integrable_comp hw0
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hf.continuousWithinAt
    (f' := fun t : ℝ => S (w t) - t • w t)
    (fun t ht => by
      simpa [sub_eq_add_neg,add_comm] using (hasDerivAt_id' t).smul (hder t ht))
    (hsi.sub hw1) hl1
  rw [integral_sub hsi hw1, S.integral_comp_comm hw0,eq0,zero_smul,sub_zero] at he
  exact (sub_eq_zero.mp he).symm

#print axioms moments

namespace Chart
variable {ω : ℝ} (P : Chart T M σ ω)

def pull : C(K,ℂ) →L[ℂ] C(spectrum ℂ T, ℂ) where
  toFun g := g.comp P.node
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := P.node.continuous_comp_left

def read0 : Modes.Triple K →L[ℂ] Op E :=
  P.calcOp.comp (P.pull.comp ((ContinuousLinearMap.fst ℂ _ _).comp
    (ContinuousLinearMap.snd ℂ _ _)))

def read1 : Modes.Triple K →L[ℂ] Op E :=
  P.calcOp.comp (P.pull.comp ((ContinuousLinearMap.snd ℂ _ _).comp
    (ContinuousLinearMap.snd ℂ _ _)))

def phase (ω x : ℝ) := Complex.exp ((x : ℂ) * (-I * ω))

lemma read0_kernel (x : ℝ) :
    P.read0 (M.kernel x) = phase ω x • P.R x := by
  change P.calcOp ((M.wave x * M.resol x).comp P.node) = _
  unfold R
  rw [← map_smul]
  apply congrArg P.calcOp
  apply ContinuousMap.ext
  intro z
  change M.wave x (P.node z) * _ = phase ω x * _
  rw [M.wave_eval,P.freq]
  rfl

lemma read1_kernel (x : ℝ) :
    P.read1 (M.kernel x) = phase ω x • (P.R x * P.R x) := by
  let f := (M.resol x).comp P.node
  have h : (M.wave x * M.resol x ^ 2).comp P.node = phase ω x • (f * f) := by
    rw [sq]
    apply ContinuousMap.ext
    intro z
    change M.wave x (P.node z) * _ = phase ω x * _
    rw [M.wave_eval,P.freq]
    rfl
  change P.calcOp ((M.wave x * M.resol x ^ 2).comp P.node) = _
  rw [h,map_smul]
  exact congrArg (fun y : Op E => phase ω x • y)
    (map_mul (cfcHom (R := ℂ) P.sa.isStarNormal) f f)

omit [CompactSpace K] in
lemma commute (x : ℝ) : T * P.R x = P.R x * T := by
  let ι := (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
  let f := (M.resol x).comp P.node
  let φ := cfcHom (R := ℂ) P.sa.isStarNormal
  have h := congrArg φ (mul_comm ι f)
  have hid : φ ι = T := cfcHom_id P.sa.isStarNormal
  rw [map_mul,map_mul,hid] at h
  exact h

/-- A momentum-independent bounded functional on the three mode functions. -/
def coeff (A B C : E) : Modes.Coeff K :=
  (innerSL ℂ A).comp
    (((ContinuousLinearMap.apply ℂ E (T B)).comp P.read0) +
      ((ContinuousLinearMap.apply ℂ E (T (T C))).comp P.read1))

lemma coeff_kernel (A B C : E) (x : ℝ) :
    P.coeff A B C (M.kernel x) =
      phase ω x * (innerSL ℂ A)
        (P.R x (T B) + P.R x (T (P.R x (T C)))) := by
  change innerSL ℂ A (P.read0 (M.kernel x) (T B) + P.read1 (M.kernel x) (T (T C))) = _
  have he := congrArg (fun U : Op E => U (T C)) (P.commute x)
  change T (P.R x (T C)) = P.R x (T (T C)) at he
  rw [P.read0_kernel,P.read1_kernel,he]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,← smul_add,
    map_smul,smul_eq_mul]

def ray (ω σ x : ℝ) (A : E) (u v : ℝ → E) :=
  phase ω x * (innerSL ℂ A)
    ((∫ t in Ioi (0:ℝ), modulate (I * σ * x) u t) +
      (∫ t in Ioi (0:ℝ), t • modulate (I * σ * x) v t))

lemma coeff_ray (hd : 0 < D) (x : ℝ) (A : E) {u v : ℝ → E}
    (hu : Orbit T u) (hv : Orbit T v) :
    P.coeff A (u 0) (v 0) (M.kernel x) = ray ω σ x A u v := by
  have hc : (I * σ * x).re = 0 := by simp [mul_re,mul_im]
  rw [coeff_kernel,ray,(moments hc (P.identity hd x) hu).1,
    (moments hc (P.identity hd x) hv).2]
end Chart

#print axioms Chart.coeff_ray

/-- The semigroup hypotheses used on either half-line. -/
structure Heat (T : Op E) (u : ℝ → E) : Prop where
  cont : Continuous u
  deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun y => T (u y)) (-(u t)) t
  decay : ∃ C d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → ‖u t‖ ≤ C * Real.exp (-(d*t))

omit [CompleteSpace E] in
lemma Heat.orbit {u : ℝ → E} (h : Heat T u) : Orbit T u := by
  obtain ⟨C,d,hd,hu⟩ := h.decay
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-(d*t))) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x => Real.exp (-x)) 0 hd).mpr
      (by rw [mul_zero]; exact real_moments.1)
  have h1 : IntegrableOn (fun t : ℝ => d*t*Real.exp (-(d*t))) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x => x*Real.exp (-x)) 0 hd).mpr
      (by rw [mul_zero]; exact real_moments.2)
  have hdt : Tendsto (fun t : ℝ => d*t) atTop atTop :=
    Tendsto.const_mul_atTop hd tendsto_id
  have h2 (t : ℝ) (ht : 0 < t) :
      ‖t • u t‖ ≤ C/d * (d*t*Real.exp (-(d*t))) := by
    rw [norm_smul, Real.norm_eq_abs, _root_.abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left (hu t ht) ht.le).trans
    exact le_of_eq (by field_simp; ring)
  refine ⟨h.cont,h.deriv,?_,?_,?_,?_⟩
  · apply (Integrable.const_mul h0 C).mono' h.cont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hu t ht
  · apply (Integrable.const_mul h1 (C/d)).mono'
      (continuous_id.smul h.cont).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h2 t ht
  · apply squeeze_zero_norm' ((eventually_gt_atTop 0).mono hu)
    simpa [Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdt).const_mul C
  · apply squeeze_zero_norm' ((eventually_gt_atTop 0).mono h2)
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdt).const_mul (C/d)

open Modes

/-- Two vector heat orbits account for the constant and linear terms in
    the longitudinal coordinate on one side of the slab. -/
structure Branch (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Modes D K) (σ ω : ℝ) where
  T : Op E
  chart : Chart T M σ ω
  A : ℝ → E
  u : ℝ → Plane → ℝ → E
  v : ℝ → Plane → ℝ → E
  heat : ∀ᶠ s in atTop, ∀ y ∈ square s, Heat T (u s y) ∧ Heat T (v s y)
  cont : ∀ᶠ s in atTop, Continuous (fun y => u s y 0) ∧ Continuous (fun y => v s y 0)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop, ‖A s‖ ≤ B ∧
    ∀ y ∈ square s, ‖u s y 0‖ ≤ B*(1+‖y‖) ∧ ‖v s y 0‖ ≤ B*(1+‖y‖)

namespace Branch
variable {ω : ℝ} (b : Branch E M σ ω)

def L (s : ℝ) (y : Plane) : Coeff K :=
  b.chart.coeff (b.A s) (b.u s y 0) (b.v s y 0)

def signal (s : ℝ) (y : Plane) (x : ℝ) :=
  Chart.ray ω σ x (b.A s) (b.u s y) (b.v s y)

lemma local_int : ∀ᶠ s in atTop, IntegrableOn (b.L s) (square s) du := by
  filter_upwards [b.cont] with s hc
  have h : Continuous (b.L s) := by
    unfold L Chart.coeff
    exact continuous_const.clm_comp
      ((((ContinuousLinearMap.apply ℂ E).continuous.comp
        (b.T.continuous.comp hc.1)).clm_comp continuous_const).add
        (((ContinuousLinearMap.apply ℂ E).continuous.comp
          (b.T.continuous.comp (b.T.continuous.comp hc.2))).clm_comp continuous_const))
  exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) h.continuousOn

lemma local_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop,
    ∀ y ∈ square s, ‖b.L s y‖ ≤ C * (1+‖y‖) := by
  obtain ⟨B,hB,h⟩ := b.bound
  let C := B * (‖b.chart.read0‖ * ‖b.T‖ * B + ‖b.chart.read1‖ * ‖b.T‖ * ‖b.T‖ * B)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [h] with s hs y hy
  obtain ⟨hu,hv⟩ := hs.2 y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [C]; positivity)
  intro g
  change ‖innerSL ℂ (b.A s) (b.chart.read0 g (b.T (b.u s y 0)) +
    b.chart.read1 g (b.T (b.T (b.v s y 0))))‖ ≤ _
  have ha : ‖innerSL ℂ (b.A s)‖ ≤ B :=
    ((innerSL ℂ).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℂ)).trans hs.1)
  apply ((innerSL ℂ (b.A s)).le_opNorm _).trans
  apply le_trans (mul_le_mul ha (norm_add_le _ _) (norm_nonneg _) hB)
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add ((b.chart.read0 g).le_opNorm _) ((b.chart.read1 g).le_opNorm _)) hB)
  have h1 := (b.T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have h2 := (b.T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have h3 := (b.T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (b.chart.read0.le_opNorm _) h1 (norm_nonneg _) (by positivity))
    (mul_le_mul (b.chart.read1.le_opNorm _) h3 (norm_nonneg _) (by positivity))) hB)
  dsimp [C]
  exact le_of_eq (by ring)

end Branch

/-- A compact central Fourier contribution and a heat orbit on each side.
    Only the first (pure phase) component enters the central contribution. -/
structure Split (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Modes D K) (a : ℝ → Space3 → ℂ) where
  radius : ℝ
  pos : 0 < radius
  plus : Branch E M 1 radius
  minus : Branch E M (-1) (-radius)
  core : ℝ → Plane → (C(K,ℂ) →L[ℂ] ℂ)
  cont : ∀ᶠ s in atTop, Continuous (core s)
  bound : ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ s in atTop,
    ∀ y ∈ square s, ‖core s y‖ ≤ B*s^n
  split : ∀ᶠ s in atTop, ∀ x : ℝ, ∀ᵐ y ∂du.restrict (square s),
    core s y (M.wave x) + plus.signal s y x + minus.signal s y x =
      ∫ t : ℝ, oscillate (a s) x (t,y)

namespace Split
variable {a : ℝ → Space3 → ℂ} (d : Split E M a)

def center (s : ℝ) (y : Plane) : Coeff K :=
  (d.core s y).comp (ContinuousLinearMap.fst ℂ _ _)

def combined (s : ℝ) (y : Plane) :=
  d.center s y + d.plus.L s y + d.minus.L s y

lemma lines (hd : 0 < D) : M.Lines a d.combined := by
  constructor
  · filter_upwards [d.cont,d.plus.local_int,d.minus.local_int] with s h hp hn
    have h1 : Continuous (d.center s) := h.clm_comp continuous_const
    have h2 : IntegrableOn (d.center s) (square s) du :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) h1.continuousOn
    exact (h2.add hp).add hn
  · obtain ⟨B,n,hb,hc⟩ := d.bound
    obtain ⟨P,hp,h1⟩ := d.plus.local_bound
    obtain ⟨N,hn,h2⟩ := d.minus.local_bound
    refine ⟨B+P+N,n,by positivity,?_⟩
    filter_upwards [hc,h1,h2,eventually_ge_atTop (0:ℝ)] with s h hP hN hs y hy
    have h0 : ‖d.center s y‖ ≤ B*s^n := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro g
      exact ((d.core s y).le_opNorm g.1).trans
        (mul_le_mul (h y hy) (le_max_left _ _) (norm_nonneg _) (by positivity))
    unfold combined
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h0 (hP y hy))) (hN y hy))
    nlinarith [mul_nonneg hb (norm_nonneg y), mul_nonneg hp (pow_nonneg hs n),
      mul_nonneg hn (pow_nonneg hs n)]
  · filter_upwards [d.split,d.plus.heat,d.minus.heat] with s h hs ht x
    refine ⟨M.kernel x,?_,?_⟩
    · intro k
      have hz : (1 + (x : ℂ) * (I * M.p k)).re = 1 := by simp [mul_re,mul_im]
      have hx : (x : ℂ) ∈ slit D := Or.inr (by simpa using hd)
      simp only [Modes.kernel,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
        Modes.wave_eval,M.resol_eval hx,moment_zero hz,moment_one hz,true_and]
    filter_upwards [h x,ae_restrict_mem (square_meas s)] with y he hy
    change d.core s y (M.wave x) + d.plus.L s y (M.kernel x) +
      d.minus.L s y (M.kernel x) = _
    unfold Branch.L
    rw [d.plus.chart.coeff_ray hd x _ (hs y hy).1.orbit (hs y hy).2.orbit,
      d.minus.chart.coeff_ray hd x _ (ht y hy).1.orbit (ht y hy).2.orbit]
    exact he
end Split

theorem operator_gap {m : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → Space3 → ℂ) (M : Modes D K),
      b < m + δ ∧ Spatial D a ∧ Nonempty (Split E M a) ∧ Rates m b a) :
    D/2 ≤ m := by
  apply spectral_gap (K := K) hm hd
  intro δ hδ
  obtain ⟨b,a,M,hb,ha,⟨d⟩,hr⟩ := words δ hδ
  exact ⟨b,a,M,d.combined,hb,ha,d.lines hd,hr⟩

#print axioms Split.lines
#print axioms operator_gap

/-- A common compact parameter space for all choices of splitting radius. -/
abbrev Band := Icc (-1 : ℝ) 1
abbrev Box := Band × Band

def rectangular (hd : 0 < D) (L : ℝ) : Modes D Box where
  freq := ⟨fun k => L * k.1.val, continuous_const.mul
    (continuous_subtype_val.comp continuous_fst)⟩
  p := ⟨fun k => k.2.val / D,
    (continuous_subtype_val.comp continuous_snd).div_const D⟩
  support k := by
    change |k.2.val / D| * D ≤ 1
    rw [abs_div, _root_.abs_of_pos hd,div_mul_cancel₀ _ hd.ne']
    exact abs_le.mpr k.2.property

def from_bound [Nontrivial E] (hd : 0 < D) (L : ℝ) (hσ : |σ| = 1)
    (hT : IsSelfAdjoint T) (hb : ‖T‖ * D ≤ 1) :
    Chart T (rectangular hd L) σ (σ*L) := by
  let fst : Band := ⟨σ,abs_le.mp hσ.le⟩
  have hin (z : spectrum ℂ T) : σ * z.val.re * D ∈ Band := by
    apply abs_le.mp
    rw [abs_mul,abs_mul,hσ,one_mul,_root_.abs_of_pos hd]
    have hz : |z.val.re| ≤ ‖T‖ :=
      (Complex.abs_re_le_abs _).trans (spectrum.norm_le_norm_of_mem z.property)
    exact (mul_le_mul_of_nonneg_right hz hd.le).trans hb
  let j : C(spectrum ℂ T,Box) :=
    ⟨fun z => (fst,⟨_,hin z⟩),continuous_const.prod_mk
      (((continuous_const.mul (continuous_re.comp continuous_subtype_val)).mul
        continuous_const).subtype_mk hin)⟩
  refine ⟨hT,j,?_,?_⟩
  · intro _
    exact mul_comm L σ
  · intro z
    exact mul_div_cancel_right₀ _ hd.ne'

#print axioms from_bound
end Operator
end
end SpinGap
