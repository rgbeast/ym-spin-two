import Waves
open Filter Topology Set
namespace SpinGap.Spectrum
noncomputable section
open Pairing Profile

def sq (p : Space3) := dot p p
lemma sq_nonneg (p : Space3) : 0 ≤ sq p := by
  simp only [sq,dot,← pow_two]
  positivity

/-- The temporal row of a boost is (sqrt(r²+|u|²), -u)/r for r > 0. -/
structure Sector (m : ℝ) where
  states : Set Four
  lower : ∀ p ∈ states, m ≤ p.1
  boost : ∀ p ∈ states, ∀ (r : ℝ), 0 < r → ∀ u : Space3,
    ∃ q ∈ states, q.1 = (Real.sqrt (r^2 + sq u) * p.1 - dot u p.2) / r

variable {m : ℝ} (S : Sector m) (hm : 0 ≤ m)
include hm

lemma boost_bound {p : Four} (hp : p ∈ S.states) (u : Space3) :
    m^2 + dot u p.2 ≤ Real.sqrt (m^2 + sq u) * p.1 := by
  let g := fun r : ℝ => Real.sqrt (r^2 + sq u) * p.1 - dot u p.2 - m*r
  have hc : Continuous g := by dsimp only [g]; fun_prop
  have h : 0 ≤ g m := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi m) (x := m))
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hm.trans_lt hr
    obtain ⟨q,hq,he⟩ := S.boost p hp r hr' u
    exact sub_nonneg.mpr ((le_div_iff₀ hr').mp ((S.lower q hq).trans_eq he))
  dsimp only [g] at h
  linarith

omit hm in
lemma root_le {t E : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E)
    (h : t ≤ Real.sqrt t * E) : Real.sqrt t ≤ E := by
  rcases ht.eq_or_lt with hz|hp
  · simpa [← hz] using hE
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  rwa [← pow_two,Real.sq_sqrt ht]

lemma mass {p : Four} (hp : p ∈ S.states) :
    m^2 + sq p.2 ≤ p.1^2 := by
  have h : 0 ≤ m^2 + sq p.2 := add_nonneg (_root_.sq_nonneg m) (sq_nonneg p.2)
  have hl := root_le h (hm.trans (S.lower p hp)) (boost_bound S hm hp p.2)
  exact (Real.sq_sqrt h).symm.trans_le (pow_le_pow_left (Real.sqrt_nonneg _) hl 2)

lemma one_side {p : Four} (hp : p ∈ S.states) :
    ‖p.2‖ ≤ p.1 ∧ m^2 + p.2.1^2 ≤ p.1^2 := by
  have h := mass S hm hp
  have he := hm.trans (S.lower p hp)
  simp only [sq,dot] at h
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  simp only [Real.norm_eq_abs,abs_le]
  constructor
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith [_root_.sq_nonneg m,_root_.sq_nonneg p.2.1,_root_.sq_nonneg p.2.2.1,_root_.sq_nonneg p.2.2.2]
  · nlinarith [_root_.sq_nonneg p.2.2.1,_root_.sq_nonneg p.2.2.2]

lemma in_shell {z : Momenta} (hl : z.1 ∈ S.states) (hr : z.2 ∈ S.states) :
    z ∈ shell m :=
  ⟨(one_side S hm hl).1,(one_side S hm hr).1,(one_side S hm hl).2,(one_side S hm hr).2⟩

lemma transfer_bound {p q : Four} (hp : p ∈ S.states) (hq : q ∈ S.states) :
    2 * Real.sqrt (m^2 + sq (p.2-q.2)/4) ≤ p.1 + q.1 := by
  let u := (1/2:ℝ) • (p.2-q.2)
  have e : sq u = sq (p.2-q.2)/4 := by simp [sq,dot,u]; ring
  have en : sq (-u) = sq u := by simp [sq,dot]
  have ed : dot u p.2 + dot (-u) q.2 = 2 * sq u := by simp [sq,dot,u]; ring
  have h₁ := boost_bound S hm hp u
  have h₂ := boost_bound S hm hq (-u)
  rw [en] at h₂
  rw [← e]
  have ha := hm.trans (S.lower p hp)
  have hb := hm.trans (S.lower q hq)
  have ht := add_nonneg (_root_.sq_nonneg m) (sq_nonneg u)
  have h := root_le ht (show 0 ≤ (p.1+q.1)/2 by positivity) (by linarith)
  linarith

end
end SpinGap.Spectrum

#print axioms SpinGap.Spectrum.boost_bound
#print axioms SpinGap.Spectrum.mass
#print axioms SpinGap.Spectrum.one_side
#print axioms SpinGap.Spectrum.in_shell
#print axioms SpinGap.Spectrum.transfer_bound
