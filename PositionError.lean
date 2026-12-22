import TwoPositions

/-! Uniform error for the two-position measurement, allowing even
piecewise constant observations on the two time windows. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Planar.Paths
noncomputable section
variable {P Q : Paths} {a r s ε : ℝ}

def segment (P : Paths) (a s : ℝ) :=
  (s+1)*P.axis (s+1) - s*P.axis s - ∫ u in s..(s+1), P.trace a u

def Sampleable (P : Paths) (a r : ℝ) :=
  IntervalIntegrable (P.trace a) volume r (r+1) ∧
  IntervalIntegrable (P.trace a) volume (r+1) (r+2)

lemma sampleable (h : ContinuousOn (P.trace a) (Icc r (r+2))) : P.Sampleable a r := by
  constructor
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : r ≤ r+1)]
    exact h.mono (Icc_subset_Icc_right (by linarith))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith : r+1 ≤ r+2)]
    exact h.mono (Icc_subset_Icc_left (by linarith))

lemma segments (h : P.Sampleable a r) :
    P.reading a r = (P.segment a (r+1) - P.segment a r) / (r+2)^2 := by
  unfold reading potential segment
  rw [show r+1+1 = r+2 by ring,intervalIntegral.integral_same,
    ← intervalIntegral.integral_add_adjacent_intervals h.1 h.2]
  ring

/-- The only error hypothesis. The two trajectories are compared
at matched Euclidean radii for a window of length two. -/
def Close (P Q : Paths) (r ε : ℝ) :=
  ∀ u ∈ Icc r (r+2), |P.axis u - Q.axis u| ≤ ε ∧ |P.offset u - Q.offset u| ≤ ε

lemma Close.nonneg (h : P.Close Q r ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (h r ⟨le_rfl,by linarith⟩).1

lemma trace_bound (ha : 0 < a) (hr : a ≤ r) (h : P.Close Q r ε) {u : ℝ}
    (hu : u ∈ Icc r (r+2)) : |P.trace a u - Q.trace a u| ≤ 2*(r+2)^2*ε/a^2 := by
  have hx := ha.trans_le (hr.trans hu.1)
  have hy : 1 ≤ u^2/a^2 := (one_le_div (by positivity : 0 < a^2)).mpr
    (pow_le_pow_left ha.le (hr.trans hu.1) _)
  have hz : u^2/a^2 ≤ (r+2)^2/a^2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left hx.le hu.2 _) (sq_nonneg _)
  have he : P.trace a u - Q.trace a u =
      u^2/a^2 * (P.offset u - Q.offset u) -
      (u^2/a^2 - 1)*(P.axis u - Q.axis u) := by unfold trace; ring
  rw [he]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans hy),abs_of_nonneg (sub_nonneg.mpr hy)]
  apply le_trans (add_le_add (mul_le_mul hz (h _ hu).2 (abs_nonneg _) (by positivity))
    (mul_le_mul ((sub_le_self _ zero_le_one).trans hz) (h _ hu).1 (abs_nonneg _) (by positivity)))
  exact le_of_eq (by ring)

theorem segment_bound (ha : 0 < a) (hr : a ≤ r) (h : P.Close Q r ε)
    (hp : IntervalIntegrable (P.trace a) volume s (s+1))
    (hq : IntervalIntegrable (Q.trace a) volume s (s+1))
    (hs : r ≤ s) (hs' : s+1 ≤ r+2) :
    |P.segment a s - Q.segment a s| ≤ (2*s+1)*ε + 2*(r+2)^2*ε/a^2 := by
  have ht := ha.trans_le (hr.trans hs)
  have hint : |∫ u in s..(s+1), P.trace a u - Q.trace a u| ≤ 2*(r+2)^2*ε/a^2 := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := s+1) (C := 2*(r+2)^2*ε/a^2) (f := fun u => P.trace a u - Q.trace a u)
      (fun u hu => by
        rw [uIoc_of_le (by linarith : s ≤ s+1)] at hu
        rw [Real.norm_eq_abs]
        exact trace_bound ha hr h ⟨hs.trans hu.1.le,hu.2.trans hs'⟩)
    simpa [Real.norm_eq_abs] using he
  rw [segment,segment,sub_sub_sub_comm,← intervalIntegral.integral_sub hp hq]
  apply le_trans (abs_sub _ _)
  apply add_le_add _ hint
  rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < s+1),abs_of_pos ht]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (h (s+1) ⟨by linarith,hs'⟩).1
    (by positivity)) (mul_le_mul_of_nonneg_left (h s ⟨hs,by linarith⟩).1 ht.le))
  exact le_of_eq (by ring)

theorem stability (ha : 0 < a) (hr : a ≤ r) (h : P.Close Q r ε)
    (hp : P.Sampleable a r) (hq : Q.Sampleable a r) :
    |P.reading a r - Q.reading a r| ≤ (1+4/a^2)*ε := by
  have h₁ := segment_bound ha hr h hp.1 hq.1 le_rfl (by linarith)
  have h₂ := segment_bound (s := r+1) ha hr h
    (by rw [show r+1+1 = r+2 by ring]; exact hp.2)
    (by rw [show r+1+1 = r+2 by ring]; exact hq.2) (by linarith) (by linarith)
  have hr' := ha.trans_le hr
  rw [segments hp,segments hq,← sub_div,sub_sub_sub_comm,abs_div,abs_of_nonneg (sq_nonneg (r+2)),
    div_le_iff₀ (by positivity : 0 < (r+2)^2)]
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add h₂ h₁)
  apply sub_nonneg.mp
  convert mul_nonneg (sq_nonneg r) h.nonneg using 1
  ring

end
end SpinGap.Planar.Paths

#print axioms SpinGap.Planar.Paths.segments
#print axioms SpinGap.Planar.Paths.trace_bound
#print axioms SpinGap.Planar.Paths.segment_bound
#print axioms SpinGap.Planar.Paths.stability
