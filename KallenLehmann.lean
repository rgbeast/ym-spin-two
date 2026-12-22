import SpinMeasure
import Detector

/-! The conventional Källén–Lehmann coefficient on timelike four-momenta.
The diagonal law on real tensor tests a ⊗ b suffices. In particular no
rest-frame density with respect to Lebesgue measure is required. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace
namespace SpinGap
open Flux Polarization Diagonal Profile
noncomputable section

namespace KL

/-- Convert a physical momentum to its four covariant components. -/
def lower (q : Four) : Momentum := ![q.1, -q.2.1, -q.2.2.1, -q.2.2.2]
def mass (q : Four) : ℝ := Real.sqrt (mass2 (lower q))

lemma lower_continuous : Continuous lower := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [lower] <;> fun_prop

lemma invariant_continuous : Continuous (fun q => mass2 (lower q)) := by
  simp_rw [mass2_eq]
  simp [lower]
  fun_prop

lemma mass_continuous : Continuous mass :=
  Real.continuous_sqrt.comp invariant_continuous

/-- Contravariant test vectors and covariant stress components. -/
def pairing (p a : Momentum) : ℝ := ∑ i, p i * a i
def mink (a b : Momentum) : ℝ := ∑ i, sign i * a i * b i
def proj (p a b : Momentum) : ℝ := pairing p a * pairing p b / mass2 p - mink a b

def read (t : Tensor) (a b : Momentum) : ℂ := ∑ i, ∑ j, ↑(a i) * ↑(b j) * t i j

/-- The spin-two projector on a real rank-one tensor. Symmetrization
and trace subtraction give 1/2 and 1/2 - 1/3 respectively. -/
def coefficient (p a b : Momentum) : ℝ :=
  proj p a a * proj p b b / 2 + proj p a b ^ 2 / 6

def unit (i : Ix) : Momentum := fun j => if j = i then 1 else 0
def leg (i : Ix) (p : Momentum) : Momentum := p 0 • unit i - p i • unit 0

lemma leg_cont (i : Ix) : Continuous (leg i) :=
  ((continuous_apply 0).smul continuous_const).sub ((continuous_apply i).smul continuous_const)

lemma pair_leg (p : Momentum) (i : Ix) : pairing p (leg i p) = 0 := by
  simp [pairing,leg,unit,mul_sub,Finset.sum_sub_distrib,mul_ite]
  ring

lemma mink_leg (p : Momentum) (i j : Ix) (_hi : i ≠ 0) (hj : j ≠ 0) :
    mink (leg i p) (unit j) = if j = i then -(p 0) else 0 := by
  simp [mink,leg,unit,mul_ite,sign,hj]
  split <;> simp_all

lemma proj_off (p : Momentum) (i j : Ix) (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) :
    proj p (leg i p) (unit j) = 0 := by
  simp [proj,pair_leg,mink_leg p i j hi hj,hne.symm]

lemma proj_tilt (p : Momentum) (i j : Ix) (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) :
    proj p (leg i p + leg j p) (unit i - unit j) = 0 := by
  have hpa : pairing p (leg i p + leg j p) = 0 := by
    rw [show pairing p (leg i p + leg j p) = pairing p (leg i p) + pairing p (leg j p) from
      by simp [pairing,mul_add,Finset.sum_add_distrib],pair_leg,pair_leg,add_zero]
  have hm : mink (leg i p + leg j p) (unit i - unit j) =
      (mink (leg i p) (unit i) + mink (leg j p) (unit i)) -
      (mink (leg i p) (unit j) + mink (leg j p) (unit j)) := by
    simp [mink,mul_add,add_mul,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [proj,hpa,hm,mink_leg p i i hi hi,mink_leg p j i hj hi,
    mink_leg p i j hi hj,mink_leg p j j hj hj,hne,hne.symm]

lemma read_leg (p : Momentum) (t : Tensor) (i j : Ix) :
    read t (leg i p) (unit j) = ↑(p 0) * t i j - ↑(p i) * t 0 j := by
  have cast (h : Prop) [Decidable h] (x : ℝ) :
      (↑(if h then x else 0 : ℝ) : ℂ) = if h then ↑x else 0 := by
    split <;> simp
  simp [read,leg,unit,mul_ite,ite_mul,sub_mul,cast,Finset.sum_sub_distrib]

lemma read_off (p : Momentum) (t : Tensor) (i j : Ix) (hj : j ≠ 0) (hne : i ≠ j) :
    read t (leg i p) (unit j) = curl p t 0 i j := by
  simp [read_leg,curl,metric,hne,hj.symm]

lemma read_tilt (p : Momentum) (t : Tensor) (i j : Ix) (hi : i ≠ 0) (hj : j ≠ 0)
    (hne : i ≠ j) :
    read t (leg i p + leg j p) (unit i - unit j) = 2 * tilted p t i j := by
  have he : read t (leg i p + leg j p) (unit i - unit j) =
      (read t (leg i p) (unit i) + read t (leg j p) (unit i)) -
      (read t (leg i p) (unit j) + read t (leg j p) (unit j)) := by
    simp [read,mul_add,add_mul,mul_sub,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [he, read_leg,tilted,curl,metric,sign,hi,hj,hi.symm,hj.symm,hne,hne.symm]
  ring

/-- The 012 component is a strictly positive test of every timelike
spin-two shell, even at a fixed nonzero spatial momentum. -/
theorem coefficient012 (p : Momentum) :
    coefficient p (leg 1 p) (unit 2) =
      ((p 0)^2 - (p 1)^2) * (1 + (p 2)^2 / mass2 p) / 2 := by
  rw [coefficient,proj_off p 1 2 (by decide) (by decide) (by decide)]
  simp [proj,pair_leg,pairing,mink,leg,unit,Fin.sum_univ_four,sign]
  ring

lemma coefficient_pos (p : Momentum) (hp : 0 < mass2 p) :
    0 < coefficient p (leg 1 p) (unit 2) := by
  have hi : 0 < (p 0)^2 - (p 1)^2 := by
    rw [mass2_eq] at hp
    nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]
  rw [coefficient012]
  exact half_pos (mul_pos hi (by positivity))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Resolution E} {ρ σ : Measure Four} {B : Set Four}

lemma lower_at (A : Resolution E) (x : A.X) : lower (A.momentum x) = A.p x := by
  funext i
  fin_cases i <;> simp [lower, Resolution.momentum, Resolution.energy]

lemma joint_meas (A : Resolution E) : Measurable A.momentum :=
  (A.momentum_meas 0).prod_mk ((A.momentum_meas 1).neg.prod_mk
    ((A.momentum_meas 2).neg.prod_mk (A.momentum_meas 3).neg))

def strength (A : Resolution E) (B : Set Four) (v : A.X → ℂ) : ℝ≥0∞ :=
  ∫⁻ x in A.momentum ⁻¹' B ∩ {x | 0 < mass2 (A.p x)}, ENNReal.ofReal (‖v x‖^2) ∂A.μ

/-- Conventional scalar and spin-two coefficients of the timelike part
of the matrix measure. The scalar normalization uses π ⊗ π, with no 1/3.
We need just a continuous first leg and a constant second leg. -/
structure Law (A : Resolution E) (ρ σ : Measure Four) : Prop where
  timelike : ∀ᵐ q ∂σ, 0 < mass2 (lower q)
  diagonal : ∀ (a : Momentum → Momentum), Continuous a → ∀ b : Momentum,
    ∀ B : Set Four, MeasurableSet B →
    strength A B (fun x => read (A.t x) (a (A.p x)) b) =
      (∫⁻ q in B, ENNReal.ofReal ((proj (lower q) (a (lower q)) b)^2) ∂ρ) +
      (∫⁻ q in B, ENNReal.ofReal (coefficient (lower q) (a (lower q)) b) ∂σ)

lemma strength_zero (hB : MeasurableSet B) {v : A.X → ℂ} (hv : Measurable v) :
    strength A B v = 0 ↔
      ∀ᵐ x ∂A.μ, A.momentum x ∈ B → 0 < mass2 (A.p x) → v x = 0 := by
  have iff_zero {a : ℝ} (ha : 0 ≤ a) : a ≤ 0 ↔ a = 0 :=
    ⟨fun h => le_antisymm h ha,fun h => h.le⟩
  rw [strength,setLIntegral_eq_zero_iff
    ((joint_meas A hB).inter (measurableSet_lt measurable_const A.mass2_meas))
    (hv.norm.pow_const 2).ennreal_ofReal]
  simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,and_imp,ENNReal.ofReal_eq_zero,
    iff_zero (sq_nonneg _),sq_eq_zero_iff,norm_eq_zero]

lemma read_meas {a : Momentum → Momentum} (ha : Continuous a) (b : Momentum) :
    Measurable (fun x => read (A.t x) (a (A.p x)) b) := by
  have hm : Measurable A.p := measurable_pi_lambda _ A.momentum_meas
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact ((Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply i).comp (ha.measurable.comp hm))).mul measurable_const).mul
    (A.tensor_meas i j)

lemma coeff_meas : Measurable (fun q =>
    ENNReal.ofReal (coefficient (lower q) (leg 1 (lower q)) (unit 2))) := by
  have hm (i) := (continuous_apply i |>.comp lower_continuous).measurable
  simp_rw [coefficient012]
  exact (((((hm 0).pow_const 2).sub ((hm 1).pow_const 2)).mul
    (measurable_const.add (((hm 2).pow_const 2).div invariant_continuous.measurable))).div
      measurable_const).ennreal_ofReal

namespace Law
variable (L : Law A ρ σ)
include L

lemma transverse_zero (hB : MeasurableSet B) (hz : σ B = 0)
    {a : Momentum → Momentum} (ha : Continuous a) (b : Momentum)
    (h : ∀ p, proj p (a p) b = 0) :
    ∀ᵐ x ∂A.μ, A.momentum x ∈ B → 0 < mass2 (A.p x) → read (A.t x) (a (A.p x)) b = 0 := by
  apply (strength_zero hB (read_meas ha b)).mp
  rw [L.diagonal _ ha b B hB,Measure.restrict_eq_zero.mpr hz]
  simp [h]

/-- Exact undamped momentum law for the 012 curl on timelike momenta. -/
theorem signal (hB : MeasurableSet B) :
    strength A B (fun x => curl (A.p x) (A.t x) 0 1 2) =
    ∫⁻ q in B, ENNReal.ofReal (coefficient (lower q) (leg 1 (lower q)) (unit 2)) ∂σ := by
  have h := L.diagonal _ (leg_cont 1) (unit 2) B hB
  simpa [read_off _ _ 1 2 (by decide) (by decide),
    proj_off _ 1 2 (by decide) (by decide) (by decide)] using h

lemma off_zero (hB : MeasurableSet B) (hz : σ B = 0) (i j : Ix) (hi : i ≠ 0)
    (hj : j ≠ 0) (hne : i ≠ j) :
    ∀ᵐ x ∂A.μ, A.momentum x ∈ B → 0 < mass2 (A.p x) → curl (A.p x) (A.t x) 0 i j = 0 := by
  simpa [read_off _ _ i j hj hne] using
    L.transverse_zero hB hz (leg_cont i) (unit j) (fun p => proj_off p i j hi hj hne)

lemma tilted_zero (hB : MeasurableSet B) (hz : σ B = 0) (i j : Ix) (hi : i ≠ 0)
    (hj : j ≠ 0) (hne : i ≠ j) :
    ∀ᵐ x ∂A.μ, A.momentum x ∈ B → 0 < mass2 (A.p x) → tilted (A.p x) (A.t x) i j = 0 := by
  have h := L.transverse_zero hB hz ((leg_cont i).add (leg_cont j)) (unit i - unit j)
    (fun p => proj_tilt p i j hi hj hne)
  filter_upwards [h] with x hx hb hp
  have hm := hx hb hp
  rw [read_tilt _ _ i j hi hj hne] at hm
  exact (mul_eq_zero.mp hm).resolve_left (by norm_num)

lemma absent (hB : MeasurableSet B) (hz : σ B = 0) : A.SpinAbsent B := by
  have hrot : ∀ᵐ x ∂A.μ, ∀ i j : Ix, i ≠ 0 → j ≠ 0 → i ≠ j →
      A.momentum x ∈ B → 0 < mass2 (A.p x) →
      curl (A.p x) (A.t x) 0 i j = 0 ∧ tilted (A.p x) (A.t x) i j = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j
    · filter_upwards [L.off_zero hB hz i j hij.1 hij.2.1 hij.2.2,
        L.tilted_zero hB hz i j hij.1 hij.2.1 hij.2.2] with x hx hy _ _ _ hb hp
      exact ⟨hx hb hp,hy hb hp⟩
    · exact Eventually.of_forall fun _ hi hj hn => (hij ⟨hi,hj,hn⟩).elim
  filter_upwards [A.physical,hrot] with x hp hx hs hb
  exact hs.2 (detects hp (hs.energy_pos hp).ne'
    (fun i j hi hj hn => (hx i j hi hj hn hb hs.1).1)
    (fun i j hi hj hn => (hx i j hi hj hn hb hs.1).2))

lemma of_signal_zero (hB : MeasurableSet B)
    (h : ∀ᵐ x ∂A.μ, A.momentum x ∈ B → curl (A.p x) (A.t x) 0 1 2 = 0) : σ B = 0 := by
  have hm : Measurable (fun x => curl (A.p x) (A.t x) 0 1 2) := by
    simpa [read_off _ _ 1 2 (by decide) (by decide)] using
      (read_meas (A := A) (leg_cont 1) (unit 2))
  have hz := (strength_zero hB hm).mpr (h.mono fun _ hx hb _ => hx hb)
  rw [L.signal hB,setLIntegral_eq_zero_iff hB coeff_meas] at hz
  have hn : ∀ᵐ q ∂σ, q ∉ B := by
    filter_upwards [L.timelike,hz] with q hq he hb
    exact (ENNReal.ofReal_pos.mpr (coefficient_pos _ hq)).ne' (he hb)
  simpa [ae_iff] using hn

theorem signal_zero (hB : MeasurableSet B) :
    σ B = 0 ↔ ∀ᵐ x ∂A.μ, A.momentum x ∈ B → curl (A.p x) (A.t x) 0 1 2 = 0 := by
  refine ⟨fun hz => ?_,L.of_signal_zero hB⟩
  filter_upwards [L.absent hB hz,A.physical] with x hx hp hb
  exact hp.edge (D := A.p x 0 + 1) (by linarith [hp.future])
    (fun hs => (hx hs hb).elim) (by linarith) 0 1 2

theorem spin_zero (hB : MeasurableSet B) : σ B = 0 ↔ A.SpinAbsent B := by
  refine ⟨L.absent hB,fun ha => L.of_signal_zero hB ?_⟩
  filter_upwards [ha,A.physical] with x hx hp hb
  exact hp.edge (D := A.p x 0 + 1) (by linarith [hp.future])
    (fun hs => (hx hs hb).elim) (by linarith) 0 1 2

/-- The finite mass representative and the conventional Lorentz-invariant
momentum measure have exactly the same null mass sets. -/
theorem mass_zero {I : Set ℝ} (hI : MeasurableSet I) :
    A.σ₂ I = 0 ↔ σ (mass ⁻¹' I) = 0 := by
  rw [A.spin_null hI,L.spin_zero (mass_continuous.measurable hI)]
  simp only [Resolution.SpinAbsent,mem_preimage,mass,lower_at,Resolution.mass]

theorem condition {d : ℝ} (hd : 0 < d) :
    A.σ₂ (Ioo 0 d) = 0 ↔ σ {q | 0 < mass2 (lower q) ∧ mass2 (lower q) < d^2} = 0 := by
  rw [L.mass_zero measurableSet_Ioo]
  have he : mass ⁻¹' Ioo 0 d = {q | 0 < mass2 (lower q) ∧ mass2 (lower q) < d^2} := by
    ext q
    simp only [mem_preimage,mem_Ioo,mass,Real.sqrt_pos,mem_setOf_eq]
    exact and_congr_right fun hu => Real.sqrt_lt hu.le hd.le
  rw [he]

end Law

/-- Only invariance of the momentum coefficient on open sets is used.
The map f may be the ordinary Lorentz boost with velocity
u / √(r² + |u|²). -/
def Covariant (σ : Measure Four) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ u : Space3, ∃ f : C(Four,Four),
    (∀ p, (f p).1 = (Real.sqrt (r^2 + Spectrum.sq u) * p.1 - Pairing.dot u p.2) / r) ∧
    ∀ V, IsOpen V → σ (f ⁻¹' V) = σ V

theorem Law.boosts (L : Law A ρ σ) (hc : Covariant σ) : A.SpinBoosts := by
  intro p hp r hr u
  obtain ⟨f,he,hf⟩ := hc r hr u
  refine ⟨f p,?_,he _⟩
  intro h
  obtain ⟨V,hV⟩ := mem_iUnion.mp h
  have ho := V.property.1.preimage f.continuous
  have hz := (L.spin_zero V.property.1.measurableSet).mpr V.property.2
  have ha := (L.spin_zero ho.measurableSet).mp ((hf _ V.property.1).trans hz)
  exact hp (mem_iUnion.mpr ⟨⟨_,ho,ha⟩,hV⟩)


/-- A single heat-damped curl, with the common phase dropped. -/
structure Damped (A : Resolution E) (a : ℝ) (v : E) : Prop where
  time : 0 < a
  amplitude : ∀ᵐ x ∂A.μ, A.ψ v x =
    Real.exp (-(a*A.energy x)) • curl (A.p x) (A.t x) 0 1 2

variable {v : E} {a d : ℝ}

lemma Law.high_iff (L : Law A ρ σ) (P : Damped A a v) (d : ℝ) :
    A.High d v ↔ σ {q | q.1 < d} = 0 := by
  rw [L.signal_zero (isOpen_lt continuous_fst continuous_const).measurableSet]
  constructor
  · intro hv
    filter_upwards [P.amplitude,hv] with x hp hx he
    have hz := hx he
    rw [hp] at hz
    exact (smul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
  · intro h
    filter_upwards [P.amplitude,h] with x hp hx he
    rw [hp,hx he,smul_zero]

lemma Law.curl_floor (L : Law A ρ σ) (P : Damped A a v) (hd : 0 < d)
    (h : Exponential (A.correlator v) d) : A.CurlFloor d := by
  have hz := (L.high_iff P d).mp ((Resolution.exponential_high (A.momentum_meas 0) v d).mp h)
  have ha := L.absent (isOpen_lt continuous_fst continuous_const).measurableSet hz
  filter_upwards [ha,A.physical] with x hx hp he
  exact hp.edge hd (fun hs => (hx hs he).elim) he

lemma Law.threshold (L : Law A ρ σ) (hc : Covariant σ) (P : Damped A a v) (hd : 0 ≤ d) :
    A.High d v ↔ A.Threshold d := by
  constructor
  · intro hv
    have hz := (L.high_iff P d).mp hv
    have ha := L.absent (isOpen_lt continuous_fst continuous_const).measurableSet hz
    apply A.from_energy (L.boosts hc) hd
    filter_upwards [ha] with x hx hs
    exact le_of_not_gt (hx hs)
  · intro hs
    filter_upwards [hs,P.amplitude,A.physical] with x hx he hp hl
    rw [he,hp.edge (hp.future.trans_lt hl) hx hl,smul_zero]

lemma Law.sharp [CompleteSpace E] [Nontrivial E] (L : Law A ρ σ) (hc : Covariant σ)
    (T : Theory A) (hne : A.states.Nonempty) (P : Damped A a v) :
    Sharp (A.correlator v) A.spinEdge := by
  have he := T.attained hne
  have hz := he.1.1
  apply Resolution.sharp (A.momentum_meas 0) ((L.threshold hc P hz).mpr he.1.2)
  intro b hb hv
  exact (not_le.mpr hb) (he.2 ⟨hz.trans hb.le,(L.threshold hc P (hz.trans hb.le)).mp hv⟩)

end KL
end
end SpinGap

#print axioms SpinGap.KL.coefficient012
#print axioms SpinGap.KL.coefficient_pos
#print axioms SpinGap.KL.Law.signal
#print axioms SpinGap.KL.Law.signal_zero
#print axioms SpinGap.KL.Law.spin_zero
#print axioms SpinGap.KL.Law.mass_zero
#print axioms SpinGap.KL.Law.condition
#print axioms SpinGap.KL.Law.boosts
#print axioms SpinGap.KL.Law.curl_floor
#print axioms SpinGap.KL.Law.threshold
#print axioms SpinGap.KL.Law.sharp
