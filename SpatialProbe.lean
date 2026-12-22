import BoxProbe

/-! Read the spin edge in a bounded spatial region, using a single stress
component, interval averages and endpoint differences. No pointwise
momentum density is needed as an experimental input. -/
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate
namespace SpinGap.Shear.Box
open Pairing
noncomputable section
variable {τ ν : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ν]
  {a t D : ℝ} {f G : Space3 → ℂ}

/-- True means the endpoint difference, false the interval average. -/
def step (a : ℝ) (i : Bool) (u : Space3) (G : Space3 → ℂ) (x : Space3) : ℂ :=
  if i then (G (x + a • u) - G (x + (-a) • u)) / (2*(a:ℂ))
  else (∫ y in (-a)..a, G (x + y • u)) / (2*(a:ℂ))

def symbol (a : ℝ) (i : Bool) (u k : Space3) :=
  if i then diff a (dot k u) else mean a (dot k u)

def phase (k x : Space3) : ℂ := Complex.exp (↑(dot k x) * Complex.I)

def block (a : ℝ) (i : Bool) (G : Space3 → ℂ) :=
  step a false (1,0,0) (step a (!i) (1,0,0)
    (step a false (0,1,0) (step a false (0,1,0)
      (step a i (0,0,1) (step a true (0,0,1) G)))))

def mirror (G : Space3 → ℂ) (x : Space3) := conj (G (-x))

def channel (a : ℝ) (i : Bool) (G : Space3 → ℂ) :=
  (block a i (mirror (block a i G)) 0).re

def localSignal (a : ℝ) (G : ℝ → Space3 → ℂ) (t : ℝ) :=
  2 * (channel a true (G t) - channel a false (G t))

lemma phase_norm (k x : Space3) : ‖phase k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_shift (k x u : Space3) (y : ℝ) :
    phase k (x + y • u) = phase k x * wave (dot k u) y := by
  have h : dot k (x + y • u) = dot k x + dot k u * y := by
    simp [dot]
    ring
  rw [phase,phase,wave,h,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma symbol_cont (a : ℝ) (i : Bool) (u : Space3) : Continuous (symbol a i u) := by
  have hc := mean_cont a
  cases i <;> unfold symbol <;> simp only [Bool.false_eq_true,if_false,if_true,diff_mean,dot] <;>
    fun_prop

lemma symbol_bound (ha : 0 < a) (i : Bool) (u k : Space3) :
    ‖symbol a i u k‖ ≤ max 1 a⁻¹ := by
  cases i
  · exact (mean_norm ha _).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    simp only [symbol,if_true,diff,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ha]
    rw [div_le_iff₀ (by positivity : 0 < 2*a)]
    apply le_trans (norm_sub_le _ _)
    rw [wave_norm,wave_norm,mul_left_comm,inv_mul_cancel₀ ha.ne']
    norm_num

/-- Spatial Fourier representation with Lebesgue measure in momentum. -/
structure Represents (G f : Space3 → ℂ) : Prop where
  cont : Continuous f
  int : Integrable f dx
  eq : ∀ x : Space3, G x = ∫ k, f k * phase k x ∂dx

namespace Represents
variable (h : Represents G f)
include h

lemma integrable (x : Space3) : Integrable (fun k => f k * phase k x) dx := by
  apply h.int.mono
  · have hc := h.cont
    apply Continuous.aestronglyMeasurable
    unfold phase dot
    fun_prop
  · filter_upwards with k
    rw [norm_mul,phase_norm,mul_one]

lemma interval (ha : 0 < a) (u x : Space3) :
    step a false u G x = ∫ k, (mean a (dot k u) * f k) * phase k x ∂dx := by
  let m := (volume : Measure ℝ).restrict (Ioc (-a) a)
  let F := fun (y : ℝ) (k : Space3) => f k * phase k (x + y • u)
  have hc := h.cont
  have hm : Integrable (fun _ : ℝ => (1:ℂ)) m := by
    dsimp [m]
    exact continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh : Integrable (Function.uncurry F) (m.prod dx) := by
    apply (hm.prod_mul h.int).mono
    · apply Continuous.aestronglyMeasurable
      dsimp only [Function.uncurry,F,phase,dot]
      fun_prop
    · filter_upwards with p
      simp only [Function.uncurry,F,one_mul,norm_mul,phase_norm,mul_one,le_refl]
  have hle : -a ≤ a := by linarith
  simp only [step,Bool.false_eq_true,if_false,h.eq,intervalIntegral.integral_of_le hle]
  change (∫ y, ∫ k, F y k ∂dx ∂m) / _ = _
  rw [integral_integral_swap hh,← integral_div]
  apply integral_congr_ae
  filter_upwards with k
  have he : (∫ y, F y k ∂m) = f k * phase k x * ∫ y, wave (dot k u) y ∂m := by
    rw [← integral_mul_left]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [F]
    rw [phase_shift,mul_assoc]
  rw [he,mean,intervalIntegral.integral_of_le hle]
  dsimp only [m]
  ring

theorem move (ha : 0 < a) (i : Bool) (u : Space3) :
    Represents (step a i u G) (fun k => symbol a i u k * f k) := by
  have hc := (symbol_cont a i u).mul h.cont
  refine ⟨hc,?_,?_⟩
  · apply (h.int.norm.const_mul (max 1 a⁻¹)).mono' hc.aestronglyMeasurable
    filter_upwards with k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (symbol_bound ha i u k) (norm_nonneg _)
  intro x
  cases i
  · exact h.interval ha u x
  · simp only [step,if_true,h.eq,symbol,diff]
    rw [← integral_sub (h.integrable _) (h.integrable _),← integral_div]
    apply integral_congr_ae
    filter_upwards with k
    rw [phase_shift,phase_shift]
    ring

theorem reflect : Represents (mirror G) (fun k => conj (f k)) := by
  have hc := Complex.continuous_conj.comp h.cont
  refine ⟨hc,?_,?_⟩
  · apply h.int.mono hc.aestronglyMeasurable
    filter_upwards with k
    simp
  intro x
  rw [mirror,h.eq,← integral_conj]
  apply integral_congr_ae
  filter_upwards with k
  have he : dot k (-x) = -dot k x := by simp [dot]; ring
  simp [phase,he,← Complex.exp_conj]

theorem apply_block (ha : 0 < a) (i : Bool) :
    Represents (block a i G) (fun k => probe a i k * f k) := by
  have hs := (((((h.move ha true (0,0,1)).move ha i (0,0,1)).move ha false
    (0,1,0)).move ha false (0,1,0)).move ha (!i) (1,0,0)).move ha false (1,0,0)
  unfold block
  convert hs using 1
  funext k
  cases i <;> simp [symbol,dot,probe] <;> ring

end Represents

lemma part_int (spin : Bool) (ν : Measure ℝ) [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    Integrable (part spin ν t) dx := by
  have hc := part_cont spin ν ht
  have hi := fourth_moment spin ν ht
  have hb : IntegrableOn (part spin ν t) (closedBall (0:Space3) 1) dx :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply (((integrable_indicator_iff measurableSet_closedBall).mpr hb).norm.add hi.norm).mono' hc.aestronglyMeasurable
  filter_upwards with k
  simp only [Pi.add_apply]
  by_cases hk : k ∈ closedBall (0:Space3) 1
  · rw [indicator_of_mem hk]
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [indicator_of_not_mem hk,norm_zero,zero_add,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖^4)]
  simp [mem_closedBall] at hk
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow_of_one_le hk.le 4)


/-- Spatial form of the shear law. The damped two-point function
is evaluated only at noncoincident times. -/
def spatial (τ ν : Measure ℝ) (t : ℝ) (x : Space3) :=
  ∫ k, (↑(density τ ν t k) : ℂ) * phase k x ∂dx

lemma represents (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν] (ht : 0 ≤ t) :
    Represents (spatial τ ν t) (fun k => ↑(density τ ν t k)) := by
  have hc : Continuous (density τ ν t) := (part_cont false τ ht).add (part_cont true ν ht)
  have hi : Integrable (density τ ν t) dx := (part_int false τ ht).add (part_int true ν ht)
  exact ⟨Complex.continuous_ofReal.comp hc,hi.ofReal,fun _ => rfl⟩

theorem channel_eq (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (ha : 0 < a) (i : Bool) (ht : 0 ≤ t) :
    channel a i (spatial τ ν t) = ∫ k, ‖probe a i k‖^2 * density τ ν t k ∂dx := by
  have he := (((represents τ ν ht).apply_block ha i).reflect.apply_block ha i).eq 0
  have hi : (∫ k, (↑(‖probe a i k‖^2 * density τ ν t k) : ℂ) ∂dx) =
      ↑(∫ k, ‖probe a i k‖^2 * density τ ν t k ∂dx) := integral_ofReal
  rw [channel,he]
  apply congrArg Complex.re _ |>.trans (Complex.ofReal_re _)
  rw [← hi]
  apply integral_congr_ae
  filter_upwards with k
  simp only [map_mul,Complex.conj_ofReal,← mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  simp [phase,dot]

theorem signal_eq (τ ν : Measure ℝ) [IsFiniteMeasure τ] [IsFiniteMeasure ν]
    (ha : 0 < a) (ht : 0 ≤ t) :
    localSignal a (spatial τ ν) t = reading τ ν a t := by
  rw [localSignal,channel_eq τ ν ha true ht,channel_eq τ ν ha false ht]
  rfl

theorem spatial_sharp (τ : Measure ℝ) [IsFiniteMeasure τ] (ha : 0 < a)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0)
    (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) : Sharp (localSignal a (spatial τ ν)) D := by
  have he := sharp τ ha hp hz hc
  constructor
  · obtain ⟨c,hc',hc''⟩ := he.upper
    refine ⟨c,hc',?_⟩
    filter_upwards [hc'',eventually_ge_atTop (0:ℝ)] with t h ht
    rw [signal_eq τ ν ha ht]
    exact h
  · intro b hb
    obtain ⟨c,hc',hc''⟩ := he.lower b hb
    refine ⟨c,hc',fun t ht => ?_⟩
    rw [signal_eq τ ν ha ht]
    exact hc'' t ht


variable {H : Space3 → ℂ} {x u : Space3} {i : Bool}

lemma step_congr (ha : 0 < a)
    (h : ∀ y ∈ Icc (-a) a, G (x + y • u) = H (x + y • u)) :
    step a i u G x = step a i u H x := by
  have he : -a ≤ a := by linarith
  cases i
  · simp only [step,Bool.false_eq_true,if_false]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le he]
    exact h
  · simp only [step,if_true,h a ⟨he,le_rfl⟩,h (-a) ⟨le_rfl,he⟩]

lemma block_congr (ha : 0 < a)
    (h : ∀ y : Space3, ‖y‖ ≤ 2*a → G (x+y) = H (x+y)) :
    block a i G x = block a i H x := by
  unfold block
  apply step_congr ha
  rintro p ⟨hp,hp'⟩
  apply step_congr ha
  rintro p' ⟨hq,hq'⟩
  apply step_congr ha
  rintro r ⟨hr,hr'⟩
  apply step_congr ha
  rintro r' ⟨hs,hs'⟩
  apply step_congr ha
  rintro y ⟨hy,hy'⟩
  apply step_congr ha
  rintro y' ⟨hz,hz'⟩
  simp only [add_assoc]
  apply h
  simp only [Prod.norm_def,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_one,mul_zero,add_zero,zero_add,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Each matrix element only uses the two-point function for spatial
displacements in the cube of radius 4a. -/
theorem locality (ha : 0 < a) (h : ∀ x : Space3, ‖x‖ ≤ 4*a → G x = H x) :
    channel a i G = channel a i H := by
  unfold channel
  apply congrArg Complex.re
  apply block_congr ha
  intro y hy
  rw [zero_add,mirror,mirror]
  apply congrArg (starRingEnd ℂ)
  apply block_congr ha
  intro z hz
  apply h
  apply le_trans (norm_add_le _ _)
  rw [norm_neg]
  linarith

theorem measured_sharp (τ : Measure ℝ) [IsFiniteMeasure τ] (ha : 0 < a)
    {G : ℝ → Space3 → ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → ∀ k : Space3, ‖k‖ ≤ 4*a → G t k = spatial τ ν t k)
    (hp : ∀ᵐ M ∂ν, 0 < M) (hz : ν (Ioo 0 D) = 0)
    (hc : ∀ b : ℝ, D < b → ν (Ioo 0 b) ≠ 0) :
    Sharp (localSignal a G) D := by
  have hs := spatial_sharp τ ha hp hz hc
  have he (s : ℝ) (ht : 0 ≤ s) : localSignal a G s = localSignal a (spatial τ ν) s := by
    simp only [localSignal,locality ha (h s ht)]
  constructor
  · obtain ⟨c,hc',hc''⟩ := hs.upper
    refine ⟨c,hc',?_⟩
    filter_upwards [hc'',eventually_ge_atTop (0:ℝ)] with t h' ht
    rw [he t ht]
    exact h'
  · intro b hb
    obtain ⟨c,hc',hc''⟩ := hs.lower b hb
    refine ⟨c,hc',fun t ht => ?_⟩
    rw [he t ht]
    exact hc'' t ht

end
end SpinGap.Shear.Box
#print axioms SpinGap.Shear.Box.Represents.interval
#print axioms SpinGap.Shear.Box.Represents.move
#print axioms SpinGap.Shear.Box.Represents.reflect
#print axioms SpinGap.Shear.Box.Represents.apply_block
#print axioms SpinGap.Shear.Box.part_int
#print axioms SpinGap.Shear.Box.channel_eq
#print axioms SpinGap.Shear.Box.signal_eq
#print axioms SpinGap.Shear.Box.spatial_sharp
#print axioms SpinGap.Shear.Box.locality
#print axioms SpinGap.Shear.Box.measured_sharp
