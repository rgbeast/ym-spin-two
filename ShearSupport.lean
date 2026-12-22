import Packet

/-! The auxiliary heat-damped shear law makes both reweighted measures
finite. It also puts the scalar law above the actual Hamiltonian gap.
This step includes the longitudinal massless contribution. -/
open Set Filter Topology MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SpinGap.Shear
open FreeScalar Diagonal
noncomputable section

def patch : Set Space3 := {k | 1 < k.1 ∧ 1 < k.2.1 ∧ Spectrum.sq k < 9}

lemma patch_open : IsOpen patch := by
  have hs : Continuous Spectrum.sq := by unfold Spectrum.sq Pairing.dot; fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt hs continuous_const))

lemma patch_pos : 0 < dx patch :=
  patch_open.measure_pos _ ⟨(3/2,3/2,0),by norm_num [patch,Spectrum.sq,Pairing.dot]⟩

/-- At separation 1/2 rather than 2 the kernel controls both measures
from below on one spatial patch. -/
lemma patch_bound (spin : Bool) {M : ℝ} (hm : 0 ≤ M) {k : Space3} (hk : k ∈ patch) :
    Real.exp (-3) / 8 ≤ kernel spin (-(3/2)) k M := by
  obtain ⟨hx,hy,hz⟩ := hk
  have hx' : 1 ≤ k.1^2 := by nlinarith
  have hy' : 1 ≤ k.2.1^2 := by nlinarith
  have hp : 1 ≤ k.1^2*k.2.1^2 := one_le_mul_of_one_le_of_one_le hx' hy'
  have hn : 1/2 ≤ numerator spin M k := by
    unfold numerator
    split
    · have h : 0 ≤ M^2 * (k.1^2 + k.2.1^2) := by positivity
      linarith [show 0 ≤ M^4 by positivity]
    · linarith
  have he : 0 < energy M k := by
    apply Real.sqrt_pos.mpr
    unfold Spectrum.sq Pairing.dot
    nlinarith [sq_nonneg M,sq_nonneg k.2.2]
  have hu : energy M k ≤ M + 3 := by
    rw [energy,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have hlow : Real.exp (-3) * (energy M k/2) ≤ Real.exp (M - (-(3/2)+2)*energy M k) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (show energy M k/2 ≤ Real.exp (energy M k/2) by linarith [Real.add_one_le_exp (energy M k/2)])
      (Real.exp_pos (-3)).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [kernel,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2 * energy M k)]
  exact le_trans (le_of_eq (show Real.exp (-3) / 8 * (2*energy M k) =
    Real.exp (-3) * (energy M k/2) * (1/2) by ring))
    (mul_le_mul hlow hn (by norm_num) (Real.exp_pos _).le)

def floorMass := ENNReal.ofReal (Real.exp (-3)/8) * dx patch
def halfTime (spin : Bool) (M : ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal (kernel spin (-(3/2)) k M) ∂dx

lemma floor_pos : 0 < floorMass :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' patch_pos.ne'

lemma halfTime_floor (spin : Bool) {M : ℝ} (hm : 0 ≤ M) : floorMass ≤ halfTime spin M := by
  rw [floorMass,← setLIntegral_const]
  apply le_trans _ (setLIntegral_le_lintegral patch _)
  exact setLIntegral_mono' patch_open.measurableSet
    (fun _ hk => ENNReal.ofReal_le_ofReal (patch_bound spin hm hk))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Resolution E}
  {τ ν : Measure ℝ} {I : Set ℝ}

/-- Positive-energy mass marginal at time separation 1/2. -/
def marginal (A : Resolution E) (v : E) (I : Set ℝ) :=
  ∫⁻ x in A.mass ⁻¹' I ∩ {x | 0 < A.energy x}, A.density v x ∂A.μ

/-- A single auxiliary spectral reading, with heat damping of 1/4 on
each side. This is the ordinary, unnormalized T₁₂ mass marginal, where
the momentum integration is over all of ℝ³. No support threshold occurs. -/
structure Realization (A : Resolution E) (τ ν : Measure ℝ) where
  v : E
  probe : KL.ShearPoint A (1/4) v
  scalar : ∀ᵐ M ∂τ, 0 ≤ M
  spin : ∀ᵐ M ∂ν, 0 < M
  law : ∀ I : Set ℝ, MeasurableSet I →
    marginal A v I = (∫⁻ M in I, halfTime false M ∂τ) + ∫⁻ M in I, halfTime true M ∂ν

lemma marginal_finite (A : Resolution E) (v : E) (I : Set ℝ) : marginal A v I < ⊤ := by
  apply lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
  unfold Resolution.density
  rw [← ofReal_integral_eq_lintegral_ofReal (A.square v) (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

lemma lower_mass (spin : Bool) (h : ∀ᵐ M ∂ν, 0 ≤ M) (I : Set ℝ) :
    floorMass * ν I ≤ ∫⁻ M in I, halfTime spin M ∂ν := by
  rw [← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_of_ae h).mono fun _ he => halfTime_floor _ he)

lemma finite_of_floor {μ : Measure ℝ} (h : floorMass * μ univ < ⊤) : IsFiniteMeasure μ := by
  constructor
  by_contra! hn
  rw [top_le_iff.mp hn,ENNReal.mul_top floor_pos.ne'] at h
  exact (lt_irrefl _) h

namespace Realization
variable (R : Realization A τ ν)
include R

lemma controls (hI : MeasurableSet I) :
    floorMass * τ I + floorMass * ν I ≤ marginal A R.v I := by
  rw [R.law I hI]
  exact add_le_add (lower_mass _ R.scalar I)
    (lower_mass _ (R.spin.mono fun _ h => h.le) I)

theorem finite : IsFiniteMeasure τ ∧ IsFiniteMeasure ν := by
  have h := lt_of_le_of_lt (R.controls MeasurableSet.univ) (marginal_finite A R.v univ)
  exact ⟨finite_of_floor (lt_of_le_of_lt le_self_add h),
         finite_of_floor (lt_of_le_of_lt le_add_self h)⟩

theorem lower (hb : A.Boosts) {m : ℝ} (hm : 0 ≤ m)
    (hg : ∀ p ∈ A.states, m ≤ p.1) : ∀ᵐ M ∂τ, m ≤ M := by
  have hz : marginal A R.v (Iio m) = 0 := by
    refine le_antisymm ?_ bot_le
    rw [marginal]
    have he : ∀ᵐ x ∂A.μ.restrict (A.mass ⁻¹' Iio m ∩ {x | 0 < A.energy x}),
        A.density R.v x ≤ 0 := by
      filter_upwards [ae_restrict_of_ae (A.supported R.v),
        ae_restrict_mem ((A.mass_meas measurableSet_Iio).inter
          (measurableSet_lt measurable_const (A.momentum_meas 0)))] with x hx hx'
      have hv : A.ψ R.v x = 0 := by
        by_contra hn
        have hs := A.mass_at hm ⟨A.states,hg,hb⟩ (hx hx'.2 hn)
        exact not_le.mpr (show A.mass x < m from hx'.1) (Real.le_sqrt_of_sq_le hs)
      simp [Resolution.density,hv]
    simpa using (lintegral_mono_ae (g := fun _ => 0) he)
  have ha := R.controls (measurableSet_Iio (a := m))
  rw [hz,nonpos_iff_eq_zero,add_eq_zero,mul_eq_zero] at ha
  have hu := ha.1.resolve_left floor_pos.ne'
  rw [ae_iff]
  simpa [Iio] using hu

end Realization
end
end SpinGap.Shear

#print axioms SpinGap.Shear.patch_bound
#print axioms SpinGap.Shear.halfTime_floor
#print axioms SpinGap.Shear.Realization.finite
#print axioms SpinGap.Shear.Realization.lower

/-! Exponentially narrowing windows of the ordinary shear density.
The quartic scalar factor combines with the physical mass floor. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Shear
open FreeScalar
noncomputable section

def resolution (β t : ℝ) := Real.exp (-(t*β))
def mixed (k : Space3) := k.1^2 * k.2.1^2

variable {τ ν : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure ν]
  {ω : Measure Space3} [IsProbabilityMeasure ω] {t r β D b b' M : ℝ}

lemma resolution_zero (hb : 0 < β) : Tendsto (resolution β) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hb)

lemma fourth_time (t β b : ℝ) :
    resolution β t ^ 4 * Real.exp (-(t*b)) = Real.exp (-(t*(b+4*β))) := by
  rw [resolution,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  push_cast
  ring

lemma mixed_bounds {k : Space3} (hk : ‖k‖ ≤ 1) : 0 ≤ mixed k ∧ mixed k ≤ 1 := by
  have h : |k.1| ≤ 1 ∧ |k.2.1| ≤ 1 ∧ |k.2.2| ≤ 1 := by
    simpa using coord_bounds hk 1
  unfold mixed
  refine ⟨by positivity,?_⟩
  rw [← sq_abs,← sq_abs k.2.1]
  simpa using mul_le_mul (pow_le_pow_left (abs_nonneg _) h.1 2)
    (pow_le_pow_left (abs_nonneg _) h.2.1 2) (sq_nonneg _) (by norm_num)

lemma mixed_int (hw : InCube ω) : Integrable mixed ω := by
  have hc : Continuous mixed := by unfold mixed; fun_prop
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  filter_upwards [hw] with k hk
  rw [Real.norm_eq_abs,abs_of_nonneg (mixed_bounds hk).1]
  exact (mixed_bounds hk).2

lemma fourth_factor (r M : ℝ) (k : Space3) :
    numerator false M (r • k) = r^4 * mixed k := by
  simp [numerator,mixed]
  ring

lemma scalar_quartic {k : Space3} (hk : ‖k‖ ≤ 1) (ht : 0 ≤ t) (hD : 0 < D)
    (hM : D/2 ≤ M) (hc : D ≤ M + 4*β) :
    kernel false t (resolution β t • k) M ≤ (1/D) * Real.exp (-(t*D)) := by
  let y := resolution β t • k
  let e := energy M y
  have he : M ≤ e := energy_floor _ _
  have he' : 0 < e := by linarith
  have he₀ : Real.exp (M - (0+2)*e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hn : kernel false 0 y M ≤ resolution β t ^ 4 / D := by
    unfold kernel
    rw [show numerator false M y = _ from fourth_factor _ M k]
    apply le_trans (mul_le_of_le_one_left (by have := (mixed_bounds hk).1; positivity) he₀)
    rw [div_le_div₀ (by positivity) hD]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (mul_le_of_le_one_left hD.le
        (mixed_bounds hk).2) (by linarith)) (by positivity)
  rw [split_time]
  apply le_trans (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
  rw [show resolution β t ^ 4 / D = 1/D * resolution β t ^ 4 by ring, mul_assoc, fourth_time]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (by change D ≤ e + 4*β; linarith) ht)))
      (by positivity)

/-- A lower scalar mass floor D/2 and a shifted floor M + 4β ≥ D
give a uniform endpoint bound, without excluding continuous spectra. -/
theorem rate_physical (hw : InCube ω) (hp : ∀ᵐ M ∂ν, 0 < M)
    (hz : ν (Ioo 0 D) = 0) (hD : 0 < D)
    (hf : ∀ᵐ M ∂τ, D/2 ≤ M) (hc : ∀ᵐ M ∂τ, D ≤ M + 4*β) :
    Exponential (measured τ ν ω (resolution β)) D := by
  refine ⟨(τ univ).toReal/D + 27*(ν univ).toReal + 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  let r := resolution β t
  let B := (τ univ).toReal * ((1/D) * Real.exp (-(t*D)))
  have hs : average τ ν ω t r ≤ B + average 0 ν ω t r := by
    have he : (∫ _ : Space3, B ∂ω) = B := by simp
    rw [← he,average,average,← integral_add (integrable_const _) (density_int 0 ν ω ht r)]
    apply integral_mono_ae (density_int τ ν ω ht r)
      ((integrable_const B).add (density_int 0 ν ω ht r))
    filter_upwards [hw] with k hk
    have hz' : part false 0 t (r • k) = 0 := by simp [part]
    simp only [Pi.add_apply,density,hz',zero_add]
    apply add_le_add_right
    dsimp only [B]
    rw [← smul_eq_mul,← integral_const]
    apply integral_mono_ae (kernel_int false τ ht _) (integrable_const _)
    filter_upwards [hf,hc] with M hM hm
    exact scalar_quartic hk ht hD hM hm
  have hu := packet_upper 0 hw hp hz ht r
  simp at hu
  apply le_trans (hs.trans (add_le_add_left hu B))
  simp only [B,div_eq_mul_inv]
  linarith [Real.exp_pos (-(t*D))]


def prefactor (b : ℝ) := Real.exp (-(2*b)) / (2*b)

/-- A scalar interval contributes with an exponential cost 4β in addition
to its energy. A mixed moment ensures that the profile sees this channel. -/
lemma scalar_retain {k : Space3} (hk : ‖k‖ ≤ 1) (ht : 0 ≤ t)
    (hM : M ∈ Ioo 0 b') (hb : b' < b) (hr : |resolution β t| ≤ (b-b')/2) :
    prefactor b * Real.exp (-(t*(b+4*β))) * mixed k ≤
      kernel false t (resolution β t • k) M := by
  let r := resolution β t
  let e := energy M (r • k)
  have he : 0 < e := hM.1.trans_le (energy_floor _ _)
  have he' : e ≤ b := in_range hk hM hb hr
  have hb' := he.trans_le he'
  have hm := hM.1
  have hp : prefactor b ≤ Real.exp (M - (0+2)*e) / (2*e) := by
    rw [prefactor,div_le_div₀ (by positivity) (by positivity)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith)
      (by positivity) (Real.exp_pos _).le
  rw [split_time]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left he' ht))) (kernel_pos _ _ _ _))
  rw [kernel,fourth_factor,← fourth_time]
  calc
    _ = prefactor b * (r^4 * mixed k) * Real.exp (-(t*b)) := by dsimp [r]; ring
    _ ≤ (Real.exp (M - (0+2)*e) / (2*e)) * (r^4 * mixed k) * Real.exp (-(t*b)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (mul_nonneg (by positivity) (mixed_bounds hk).1))
        (Real.exp_pos _).le
    _ = _ := by dsimp [e,r]; ring

theorem mixed_lower (ν : Measure ℝ) [IsFiniteMeasure ν] (hw : InCube ω)
    (hm : 0 < ∫ k, mixed k ∂ω) (hl : τ (Ioo 0 b') ≠ 0)
    (hb : b' < b) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
      c * Real.exp (-(t*(b+4*β))) ≤ measured τ ν ω (resolution β) t := by
  have hb' : 0 < b' := by
    by_contra! h
    exact hl (by rw [Ioo_eq_empty (not_lt.mpr h),measure_empty])
  have hp : 0 < prefactor b := by have := hb'.trans hb; unfold prefactor; positivity
  have hc := ENNReal.toReal_pos hl (measure_ne_top _ _)
  have hr : ∀ᶠ t in atTop, |resolution β t| < (b-b')/2 :=
    (resolution_zero hβ).abs.eventually (gt_mem_nhds (by rw [abs_zero]; linarith))
  let a := (τ (Ioo 0 b')).toReal
  refine ⟨a * prefactor b * (∫ k, mixed k ∂ω),mul_pos (mul_pos hc hp) hm,?_⟩
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with t hr ht
  let B := prefactor b * Real.exp (-(t*(b+4*β)))
  have hs : a * prefactor b * (∫ k, mixed k ∂ω) * Real.exp (-(t*(b+4*β))) =
      ∫ k, a * (B * mixed k) ∂ω := by rw [integral_mul_left,integral_mul_left]; dsimp [B]; ring
  rw [hs]
  refine integral_mono_ae (((mixed_int hw).const_mul B).const_mul a)
    (density_int τ ν ω ht (resolution β t)) ?_
  filter_upwards [hw] with k hk
  let y := resolution β t • k
  have hv : 0 ≤ part true ν t y := integral_nonneg fun M => kernel_pos _ _ _ _
  apply le_trans _ (le_add_of_nonneg_right hv)
  apply le_trans _ (setIntegral_le_integral (s := Ioo 0 b')
    (kernel_int false τ ht y) (ae_of_all _ fun M => kernel_pos _ _ _ _))
  dsimp only [a]
  rw [← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrable_const _) (kernel_int false _ ht _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with M hM
  exact scalar_retain hk ht hM hb hr.le

lemma mixed_exclusion (hw : InCube ω) (hm : 0 < ∫ k, mixed k ∂ω)
    (hβ : 0 < β) (he : Exponential (measured τ ν ω (resolution β)) D)
    (hb : b' + 4*β < D) : τ (Ioo 0 b') = 0 := by
  by_contra hl
  obtain ⟨b,hb',hb''⟩ := exists_between (show b' < D-4*β by linarith)
  obtain ⟨c,hc,hc'⟩ := mixed_lower ν hw hm hl hb' hβ
  obtain ⟨C,hC,hC'⟩ := he
  obtain ⟨t,hlo,hhi,hlarge⟩ := (hc'.and (hC'.and
      (eventually_gt_atTop ((Real.log C - Real.log c)/(D-(b+4*β)))))).exists
  have ha := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hlo.trans hhi)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at ha
  linarith [(div_lt_iff (by linarith : 0 < D-(b+4*β))).mp hlarge]

lemma shifted_floor (hw : InCube ω) (hm : 0 < ∫ k, mixed k ∂ω)
    (hβ : 0 < β) (he : Exponential (measured τ ν ω (resolution β)) D)
    (hp : ∀ᵐ M ∂τ, 0 < M) : ∀ᵐ M ∂τ, D ≤ M + 4*β := by
  have hu : ∀ᵐ M ∂τ, ∀ q : ℚ, (q:ℝ) + 4*β < D → M ∉ Ioo (0:ℝ) q := by
    apply ae_all_iff.mpr
    intro q
    by_cases h : (q:ℝ) + 4*β < D
    · have hz := mixed_exclusion hw hm hβ he h
      have hv : ∀ᵐ M ∂τ, M ∉ Ioo (0:ℝ) q := by simpa [ae_iff] using hz
      exact hv.mono fun _ hh _ => hh
    · exact ae_of_all _ fun _ hh => (h hh).elim
  filter_upwards [hu,hp] with M h hM
  by_contra! hl
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show M < D-4*β by linarith)
  exact h q (by linarith) ⟨hM,hq⟩

/-- A scalar atom at mass M prevents any rate strictly larger than
M + 4β, independently of the spin measure. This includes the improved
free field when M is half the first spin-two mass. -/
theorem atom_obstruction (ν : Measure ℝ) [IsFiniteMeasure ν] (hw : InCube ω)
    (hm : 0 < ∫ k, mixed k ∂ω) (hβ : 0 < β) (hM : 0 < M) (ha : τ {M} ≠ 0)
    (hl : M + 4*β < D) : ¬ Exponential (measured τ ν ω (resolution β)) D := by
  intro he
  obtain ⟨b,hb,hb'⟩ := exists_between (show M < D-4*β by linarith)
  have hz := mixed_exclusion hw hm hβ he (show b+4*β < D by linarith)
  exact ha (measure_mono_null (singleton_subset_iff.mpr (show M ∈ Ioo 0 b from ⟨hM,hb⟩)) hz)

end
end SpinGap.Shear

#print axioms SpinGap.Shear.resolution_zero
#print axioms SpinGap.Shear.fourth_time
#print axioms SpinGap.Shear.scalar_quartic
#print axioms SpinGap.Shear.rate_physical
#print axioms SpinGap.Shear.scalar_retain
#print axioms SpinGap.Shear.mixed_lower
#print axioms SpinGap.Shear.mixed_exclusion
#print axioms SpinGap.Shear.shifted_floor
#print axioms SpinGap.Shear.atom_obstruction
