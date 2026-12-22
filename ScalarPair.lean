import SpinMeasure
import Channels
import Spectrum

/-! Free scalar spectral example. This module checks the on-shell
kinematics and the positive two-particle law of the 012 probe.
The Fock representation and its local Ward identity are treated in the paper. -/
open Set MeasureTheory Filter Topology
namespace SpinGap.FreeScalar
open Flux Polarization Spectrum Pairing
noncomputable section

abbrev Pair := Space3 × Space3
local instance pairHaar : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure dx dx
def energy (M : ℝ) (k : Space3) := Real.sqrt (M^2 + Spectrum.sq k)
def line (M : ℝ) (k : Space3) : Momentum := ![energy M k,k.1,k.2.1,k.2.2]
def total (M : ℝ) (x : Pair) : Momentum := line M x.1 + line M x.2
def sumE (M : ℝ) (x : Pair) := energy M x.1 + energy M x.2
def restMass (M : ℝ) (x : Pair) := Real.sqrt (mass2 (total M x))
def product (M : ℝ) (k l : Space3) := energy M k * energy M l - dot k l

/-- Two assignments of the external lines to the Wick stress vertex.
The common Fourier constant and phase are left out. -/
def vertex (M : ℝ) (k l : Space3) : Tensor :=
  fun i j => ↑(metric i j * (product M k l + M^2) -
    line M k i * line M l j - line M l i * line M k j : ℝ)

def signal (M : ℝ) (x : Pair) : ℝ :=
  (energy M x.1 * x.2.1 - energy M x.2 * x.1.1) * (x.2.2.1 - x.1.2.1)

lemma vertex_signal (M : ℝ) (x : Pair) :
    curl (total M x) (vertex M x.1 x.2) 0 1 2 = ↑(signal M x) := by
  simp [curl,vertex,metric,total,line,signal]
  ring

lemma energy_sq (M : ℝ) (k : Space3) : energy M k ^ 2 = M^2 + Spectrum.sq k :=
  Real.sq_sqrt (add_nonneg (_root_.sq_nonneg M) (Spectrum.sq_nonneg _))

lemma energy_floor (M : ℝ) (k : Space3) : M ≤ energy M k :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Spectrum.sq_nonneg _))

lemma rest (M : ℝ) (x : Pair) :
    mass2 (total M x) = 2 * M^2 + 2 * product M x.1 x.2 := by
  rw [mass2_eq]
  simp [total,line,product,dot]
  have h := energy_sq M x.1
  have h' := energy_sq M x.2
  unfold Spectrum.sq dot at h h'
  linarith

lemma lagrange (M : ℝ) (k l : Space3) :
    (M^2+dot k l)^2 ≤ (energy M k * energy M l)^2 := by
  rw [mul_pow,energy_sq,energy_sq]
  have he : (M^2 + Spectrum.sq k) * (M^2 + Spectrum.sq l) - (M^2 + dot k l)^2 =
      M^2 * Spectrum.sq (k-l) +
      (k.1*l.2.1-k.2.1*l.1)^2 + (k.1*l.2.2-k.2.2*l.1)^2 +
      (k.2.1*l.2.2-k.2.2*l.2.1)^2 := by
    simp only [Spectrum.sq,dot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [← sub_nonneg,he]
  have := Spectrum.sq_nonneg (k-l)
  positivity

theorem invariant_floor (M : ℝ) (x : Pair) : 2 * M ≤ restMass M x := by
  apply Real.le_sqrt_of_sq_le
  rw [rest,product]
  have hp : 0 ≤ energy M x.1 * energy M x.2 :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith [(abs_le_of_sq_le_sq' (lagrange M x.1 x.2) hp).2]

variable {M b a : ℝ}

lemma below_energy (M : ℝ) (x : Pair) : restMass M x ≤ sumE M x := by
  have h : 0 ≤ sumE M x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨h,?_⟩
  rw [mass2_eq]
  have he : total M x 0 = sumE M x := rfl
  rw [he]
  linarith [_root_.sq_nonneg (total M x 1), _root_.sq_nonneg (total M x 2),
    _root_.sq_nonneg (total M x 3)]

lemma energy_cont (M : ℝ) : Continuous (energy M) := by
  unfold energy Spectrum.sq dot
  fun_prop

lemma sum_cont (M : ℝ) : Continuous (sumE M) :=
  ((energy_cont _).comp continuous_fst).add ((energy_cont _).comp continuous_snd)

lemma mass_cont (M : ℝ) : Continuous (restMass M) := by
  unfold restMass
  simp_rw [rest,product,energy,dot,Spectrum.sq,dot]
  fun_prop

lemma signal_cont (M : ℝ) : Continuous (signal M) := by
  unfold signal energy Spectrum.sq dot
  fun_prop

/-- Back-to-back momentum with two nonzero spatial components. -/
def pair (r : ℝ) : Pair := ((r,r,0),(-r,-r,0))

lemma pair_values (M r : ℝ) :
    sumE M (pair r) = 2 * Real.sqrt (M^2 + 2*r^2) ∧
    signal M (pair r) = 4 * Real.sqrt (M^2 + 2*r^2) * r^2 := by
  have hk : energy M (pair r).1 = Real.sqrt (M^2 + 2*r^2) := by
    simp [pair,energy,Spectrum.sq,dot]
    congr 1
    ring
  have hl : energy M (pair r).2 = Real.sqrt (M^2 + 2*r^2) := by
    simp [pair,energy,Spectrum.sq,dot]
    congr 1
    ring
  unfold sumE signal
  rw [hk,hl]
  unfold pair
  constructor <;> dsimp <;> ring

lemma active (hM : 0 < M) (hb : 2*M < b) :
    ∃ x, sumE M x < b ∧ signal M x ≠ 0 := by
  let r := Real.sqrt (((b/2)^2-M^2)/4)
  have hh : 0 < ((b/2)^2-M^2)/4 := by nlinarith
  refine ⟨pair r,?_,?_⟩
  · rw [(pair_values M r).1]
    have he : Real.sqrt (M^2 + 2*r^2) < b/2 := by
      rw [Real.sqrt_lt' (by linarith : 0 < b/2),show r^2 = _ from Real.sq_sqrt hh.le]
      nlinarith
    linarith
  · rw [(pair_values M r).2]
    positivity

/-- The normalization of the pair measure is immaterial here. -/
def density (M a : ℝ) (x : Pair) :=
  ENNReal.ofReal (Real.exp (-(2*a*sumE M x)) * signal M x ^ 2 /
    (4 * energy M x.1 * energy M x.2))

def law (M a : ℝ) (f : Pair → ℝ) :=
  ((dx.prod dx).withDensity (density M a)).map f

lemma density_meas (M a : ℝ) : Measurable (density M a) := by
  apply Measurable.ennreal_ofReal
  apply Measurable.div
  · exact (measurable_const.mul (sum_cont M).measurable).neg.exp.mul
      ((signal_cont M).measurable.pow_const 2)
  · exact (measurable_const.mul ((energy_cont M).measurable.comp measurable_fst)).mul
      ((energy_cont M).measurable.comp measurable_snd)

lemma weight_pos (hM : 0 < M) {x : Pair} (hx : signal M x ≠ 0) : 0 < density M a x := by
  have hl := hM.trans_le (energy_floor M x.1)
  have hr := hM.trans_le (energy_floor M x.2)
  apply ENNReal.ofReal_pos.mpr
  positivity

lemma low_iff (hM : 0 < M) (a : ℝ) {f : Pair → ℝ} (hf : Continuous f)
    (hlo : ∀ x, 2*M ≤ f x) (hhi : ∀ x, f x ≤ sumE M x) (b : ℝ) :
    law M a f (Iio b) = 0 ↔ b ≤ 2*M := by
  rw [law,Measure.map_apply hf.measurable measurableSet_Iio,
    withDensity_apply _ (hf.measurable measurableSet_Iio),
    setLIntegral_eq_zero_iff (hf.measurable measurableSet_Iio) (density_meas _ _)]
  constructor
  · intro hz
    by_contra! hb
    obtain ⟨x,hx,hx'⟩ := active hM hb
    let U := {z | f z < b} ∩ {z | signal M z ≠ 0}
    have ho : IsOpen U := (isOpen_lt hf continuous_const).inter
      (isOpen_ne_fun (signal_cont _) continuous_const)
    have hv := ho.measure_pos (dx.prod dx) ⟨x,(hhi x).trans_lt hx,hx'⟩
    rw [ae_iff] at hz
    apply hv.ne'
    apply measure_mono_null _ hz
    intro z hz' hh
    exact (weight_pos (a := a) hM hz'.2).ne' (hh hz'.1)
  · intro hb
    exact Eventually.of_forall fun x h => ((not_lt.mpr (hb.trans (hlo x))) h).elim

theorem energy_cut (hM : 0 < M) (a b : ℝ) :
    law M a (sumE M) (Iio b) = 0 ↔ b ≤ 2*M :=
  low_iff hM a (sum_cont _) (fun x => (invariant_floor M x).trans (below_energy M x))
    (fun _ => le_rfl) b

theorem mass_cut (hM : 0 < M) (a b : ℝ) :
    law M a (restMass M) (Iio b) = 0 ↔ b ≤ 2*M :=
  low_iff hM a (mass_cont _) (invariant_floor M) (below_energy M) b


lemma contraction (M : ℝ) (k l : Space3) :
    (∑ i, (↑(sign i) * ↑(total M (k,l) i) : ℂ) * ↑(line M k i)) =
      ↑(product M k l + M^2 : ℝ) := by
  have he : (∑ i, sign i * total M (k,l) i * line M k i) = product M k l + M^2 := by
    simp [sign,total,line,Fin.sum_univ_four,product,dot]
    have hk := energy_sq M k
    unfold Spectrum.sq dot at hk
    linarith
  exact_mod_cast he

lemma vertex_conserved (M : ℝ) (x : Pair) (j : Ix) :
    trans (total M x) (vertex M x.1 x.2) j = 0 := by
  have he : trans (total M x) (vertex M x.1 x.2) j =
      (∑ i, (↑(sign i) * ↑(total M x i) : ℂ) * ↑(metric i j)) * ↑(product M x.1 x.2 + M^2 : ℝ)
      - (∑ i, (↑(sign i) * ↑(total M x i) : ℂ) * ↑(line M x.1 i)) * ↑(line M x.2 j)
      - (∑ i, (↑(sign i) * ↑(total M x i) : ℂ) * ↑(line M x.2 i)) * ↑(line M x.1 j) := by
    simp only [Polarization.trans,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [vertex]
    push_cast
    ring
  rw [he,contract_metric]
  have hleft := contraction M x.1 x.2
  have hright := contraction M x.2 x.1
  have heq : total M (x.2,x.1) = total M x := add_comm _ _
  have hc : product M x.2 x.1 = product M x.1 x.2 := by
    unfold product dot
    ring
  rw [heq,hc] at hright
  rw [hright]
  change (↑(total M x j) : ℂ) * _ -
    (∑ i, (↑(sign i) * ↑(total M (x.1,x.2) i) : ℂ) * ↑(line M x.1 i)) * _ - _ = _
  rw [hleft]
  simp [total]
  ring

lemma vertex_physical (hM : 0 < M) (x : Pair) :
    Physical (total M x) (vertex M x.1 x.2) := by
  have hp : 0 < mass2 (total M x) :=
    Real.sqrt_pos.mp ((mul_pos two_pos hM).trans_le (invariant_floor M x))
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),hp.le,?_,
    vertex_conserved M x,fun hz _ => (hp.ne' hz).elim⟩
  intro i j
  have hs : metric i j = metric j i := by
    by_cases he : i = j <;> simp [metric,he,Ne.symm]
  simp only [vertex,hs]
  congr 1
  ring

lemma active_spin (hM : 0 < M) {x : Pair} (hx : signal M x ≠ 0) :
    SpinTwo (total M x) (vertex M x.1 x.2) := by
  apply spin_iff.mpr
  refine ⟨Real.sqrt_pos.mp ((mul_pos two_pos hM).trans_le (invariant_floor M x)),?_⟩
  rintro ⟨z,hz⟩
  have he := vertex_signal M x
  rw [hz,curl_scalar] at he
  exact hx (by exact_mod_cast he.symm)

/-- Free Fock energies on all sectors of positive particle number. -/
def energies (M : ℝ) : Set ℝ :=
  {e | ∃ k : Space3, ∃ p : List Space3, e = energy M k + (p.map (energy M)).sum}

theorem minimum (hM : 0 < M) : IsLeast (energies M) M := by
  constructor
  · refine ⟨0,[],?_⟩
    simp [energy,Spectrum.sq,dot,Real.sqrt_sq hM.le]
  · rintro _ ⟨k,p,rfl⟩
    apply (energy_floor M k).trans
    apply le_add_of_nonneg_right
    apply List.sum_nonneg
    intro y hy
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
    exact Real.sqrt_nonneg _

theorem saturation (hM : 0 < M) (a : ℝ) :
    IsLeast (energies M) M ∧
    (∀ b : ℝ, law M a (restMass M) (Iio b) = 0 ↔ b ≤ 2*M) ∧
    (∀ b : ℝ, law M a (sumE M) (Iio b) = 0 ↔ b ≤ 2*M) :=
  ⟨minimum hM,mass_cut hM a,energy_cut hM a⟩

end
end SpinGap.FreeScalar

#print axioms SpinGap.FreeScalar.vertex_signal
#print axioms SpinGap.FreeScalar.invariant_floor
#print axioms SpinGap.FreeScalar.active
#print axioms SpinGap.FreeScalar.vertex_physical
#print axioms SpinGap.FreeScalar.active_spin
#print axioms SpinGap.FreeScalar.energy_cut
#print axioms SpinGap.FreeScalar.mass_cut
#print axioms SpinGap.FreeScalar.saturation
