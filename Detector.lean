import Edge
import Rate
import Channels

/-! The single-component version uses only covariance facts about the
stress spectrum, independent of any proposed gap. Overall Fourier phases
are removed from the probe and its rotations. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace SpinGap
open Flux Polarization Diagonal Profile
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : Resolution E} {v : E} {a d : ℝ}

namespace Diagonal.Resolution
variable (A)

def SpinAbsent (V : Set Four) : Prop :=
  ∀ᵐ x ∂A.μ, SpinTwo (A.p x) (A.t x) → A.momentum x ∉ V

def spinSupport : Set Four :=
  (⋃ V : {V : Set Four // IsOpen V ∧ A.SpinAbsent V}, V.val)ᶜ

def SpinBoosts : Prop := ∀ p ∈ A.spinSupport, ∀ r : ℝ, 0 < r → ∀ u : Space3,
  ∃ q ∈ A.spinSupport, q.1 = (Real.sqrt (r^2 + Spectrum.sq u) * p.1 - Pairing.dot u p.2) / r

lemma spin_support :
    ∀ᵐ x ∂A.μ, SpinTwo (A.p x) (A.t x) → A.momentum x ∈ A.spinSupport := by
  let I := {V : Set Four // IsOpen V ∧ A.SpinAbsent V}
  obtain ⟨B,hB,h⟩ := TopologicalSpace.isOpen_iUnion_countable (fun V : I => V.val)
    (fun V => V.property.1)
  have he : ∀ᵐ x ∂A.μ, ∀ V ∈ B, SpinTwo (A.p x) (A.t x) → A.momentum x ∉ V.val :=
    (ae_ball_iff hB).mpr fun V _ => V.property.2
  filter_upwards [he] with x hx hs
  rw [spinSupport,← h]
  intro hm
  obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.mp hm
  exact hx V hV hs hxV

lemma from_energy (hc : A.SpinBoosts) (hd : 0 ≤ d)
    (he : ∀ᵐ x ∂A.μ, SpinTwo (A.p x) (A.t x) → d ≤ A.energy x) :
    A.Threshold d := by
  have ha : A.SpinAbsent {p | p.1 < d} := by
    filter_upwards [he] with x hx hs
    exact not_lt.mpr (hx hs)
  let S : Spectrum.Sector d :=
    ⟨A.spinSupport,fun p hp => le_of_not_gt fun h =>
      hp (mem_iUnion.mpr ⟨⟨{q | q.1 < d},isOpen_lt continuous_fst continuous_const,ha⟩,h⟩),
      hc⟩
  filter_upwards [A.spin_support] with x hx hs
  exact A.mass_at hd S (hx hs)

end Diagonal.Resolution

/-- The amplitude of a damped component and equality of its energy
law with the measured one. -/
def Rotated (A : Resolution E) (v : E) (a : ℝ) (C : A.X → ℂ) : Prop :=
  ∃ w : E, A.law w = A.law v ∧
    ∀ᵐ x ∂A.μ, A.ψ w x = Real.exp (-(a*A.energy x)) • C x

/-- Finite consequences of spatial covariance for the damped 012 probe.
An ordered orthonormal pair of spatial directions extends to a proper rotation. -/
structure Probe (A : Resolution E) (a : ℝ) (v : E) : Prop where
  damping : 0 < a
  original : ∀ᵐ x ∂A.μ, A.ψ v x =
    Real.exp (-(a*A.energy x)) • curl (A.p x) (A.t x) 0 1 2
  rotations : ∀ i j : Ix, i ≠ 0 → j ≠ 0 → i ≠ j →
    Rotated A v a (fun x => curl (A.p x) (A.t x) 0 i j) ∧
    Rotated A v a (fun x => tilted (A.p x) (A.t x) i j)

lemma Rotated.zero {C : A.X → ℂ} (h : Rotated A v a C)
    (hmeas : Measurable A.energy) (hv : A.High d v) :
    ∀ᵐ x ∂A.μ, A.energy x < d → C x = 0 := by
  obtain ⟨w,he,hw⟩ := h
  have hi : A.High d w := (Resolution.law_zero hmeas w d).mp (by
    rw [he]; exact (Resolution.law_zero hmeas v d).mpr hv)
  filter_upwards [hw,hi] with x hx hh hl
  by_contra hn
  exact smul_ne_zero (Real.exp_pos _).ne' hn (hx.symm.trans (hh hl))

namespace Probe
variable (P : Probe A a v)
include P

lemma energy (hmeas : Measurable A.energy) (hv : A.High d v) :
    ∀ᵐ x ∂A.μ, SpinTwo (A.p x) (A.t x) → d ≤ A.energy x := by
  have hrot : ∀ᵐ x ∂A.μ, ∀ i j : Ix, i ≠ 0 → j ≠ 0 → i ≠ j → A.energy x < d →
      curl (A.p x) (A.t x) 0 i j = 0 ∧ tilted (A.p x) (A.t x) i j = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j
    · obtain ⟨h₁,h₂⟩ := P.rotations i j hij.1 hij.2.1 hij.2.2
      filter_upwards [h₁.zero hmeas hv,h₂.zero hmeas hv] with x hx hy _ _ _ he
      exact ⟨hx he,hy he⟩
    · exact Eventually.of_forall fun _ hi hj hn => (hij ⟨hi,hj,hn⟩).elim
  filter_upwards [A.physical,hrot] with x hp hx hs
  by_contra! he
  exact hs.2 (detects hp (hs.energy_pos hp).ne'
    (fun i j hi hj hn => (hx i j hi hj hn he).1)
    (fun i j hi hj hn => (hx i j hi hj hn he).2))

/-- A direct route to the curl floor, without any boost hypothesis
on the support of the spin-two matrix measure. -/
theorem curl_floor (hd : 0 < d) (hv : Exponential (A.correlator v) d) :
    A.CurlFloor d := by
  have he := P.energy (A.momentum_meas 0)
    ((Resolution.exponential_high (A.momentum_meas 0) v d).mp hv)
  filter_upwards [he,A.physical] with x hx hp hl
  exact hp.edge hd (fun hs => ((not_lt.mpr (hx hs)) hl).elim) hl

theorem iff_high (hmeas : Measurable A.energy) (hc : A.SpinBoosts) (hd : 0 ≤ d) :
    A.High d v ↔ A.Threshold d := by
  refine ⟨fun hv => A.from_energy hc hd (P.energy hmeas hv),?_⟩
  intro hs
  filter_upwards [hs,A.physical,P.original] with x hx hp he hlt
  have hd' := lt_of_le_of_lt hp.future hlt
  rw [he,hp.edge hd' hx hlt,smul_zero]

end Probe

namespace Theory
variable [CompleteSpace E] [Nontrivial E] (T : Theory A) (hne : A.states.Nonempty)
  (hc : A.SpinBoosts) (P : Probe A a v)
/-- The half-gap conclusion needs no separate covariance assumption
for the spin support and covers a trivial excitation space. -/
theorem direct_probe (hd : 0 < d) (hv : Exponential (A.correlator v) d)
    (probe : Probe A a v) :
    (A.states.Nonempty → d/2 ≤ A.gap) ∧ A.projections.cut (d/2) = 0 ∧
    (∀ u : E, ⟪T.vacuum.Ω,u⟫_ℂ = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖A.U 0 t u‖ ≤ Real.exp (-(d/2*t)) * ‖u‖) := by
  have hg := T.curl_gap hd (probe.curl_floor hd hv)
  have hs : ∀ p ∈ A.states, d/2 ≤ p.1 := fun p hp => (hg ⟨p,hp⟩).trans (A.gap_le hp)
  refine ⟨hg,?_,fun _ hu _ ht => Resolution.estimate T.unique hs hu ht⟩
  apply (A.projections.zero_iff _).mpr
  intro u
  filter_upwards [A.supported u] with x hx hp hl
  by_contra hn
  exact (not_lt.mpr (hs _ (hx hp hn))) hl

include T hne hc P

theorem sharp_probe : Sharp (A.correlator v) A.spinEdge := by
  have he := T.attained hne
  have hz := he.1.1
  apply Resolution.sharp (A.momentum_meas 0)
    ((P.iff_high (A.momentum_meas 0) hc hz).mpr he.1.2)
  intro b hb hv
  have hn := hz.trans hb.le
  exact (not_le.mpr hb) (he.2 ⟨hn,(P.iff_high (A.momentum_meas 0) hc hn).mp hv⟩)

theorem probe_limit :
    Tendsto (fun t => -Real.log ‖⟪v,A.U 0 t v⟫_ℂ‖ / t) atTop (𝓝 A.spinEdge) :=
  (T.sharp_probe hne hc P).limit

theorem probe_iff (hd : 0 ≤ d) :
    Exponential (A.correlator v) d ↔ A.Threshold d := by
  rw [(T.sharp_probe hne hc P).best]
  constructor
  · intro h
    filter_upwards [(T.attained hne).1.2] with x hx hs
    exact (pow_le_pow_left hd h 2).trans (hx hs)
  · exact fun h => (T.attained hne).2 ⟨hd,h⟩

theorem probe_gap (h : Exponential (A.correlator v) d) : d / 2 ≤ A.gap := by
  have he := (T.sharp_probe hne hc P).best.mp h
  linarith [(T.edges hne).2]

end Theory
end
end SpinGap

#print axioms SpinGap.Diagonal.Resolution.from_energy
#print axioms SpinGap.Probe.curl_floor
#print axioms SpinGap.Theory.direct_probe
#print axioms SpinGap.Probe.iff_high
#print axioms SpinGap.Theory.sharp_probe
#print axioms SpinGap.Theory.probe_limit
#print axioms SpinGap.Theory.probe_iff
#print axioms SpinGap.Theory.probe_gap
