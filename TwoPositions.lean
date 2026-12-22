import PlanarShear

/-! A compact time integral and three endpoint readings suffice to
recover the sharp rate. The spatial displacements are fixed at 0 and a.
The denominator is chosen to keep the response to errors bounded. -/
open MeasureTheory Set Filter Topology
namespace SpinGap.Planar
noncomputable section

structure Paths where
  axis : ℝ → ℝ
  offset : ℝ → ℝ

def paths (a : ℝ) (G : ℝ → ℝ → ℝ) : Paths :=
  ⟨fun s => G s 0, fun s => G (Real.sqrt (s^2-a^2)) a⟩

namespace Paths
variable {a r s : ℝ}

def trace (P : Paths) (a s : ℝ) :=
  P.axis s + s^2 * ((P.offset s - P.axis s) / a^2)

def potential (P : Paths) (a r s : ℝ) :=
  s * P.axis s - ∫ u in r..s, P.trace a u

def reading (P : Paths) (a r : ℝ) :=
  ((P.potential a r (r+2) - P.potential a r (r+1)) -
    (P.potential a r (r+1) - P.potential a r r)) / (r+2)^2

def signal (P : Paths) (a c t : ℝ) := P.reading a (t+c)

lemma mean_step {f g : ℝ → ℝ} {x : ℝ}
    (h : ∀ u ∈ Icc x (x+1), HasDerivAt f (g u) u) :
    ∃ y ∈ Ioo x (x+1), g y = f (x+1) - f x := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g (show x < x+1 by linarith)
    (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    (fun u hu => h u (Ioo_subset_Icc_self hu))
  exact ⟨y,hy,by simpa using he⟩

theorem twice {f g h : ℝ → ℝ}
    (h₁ : ∀ u ∈ Icc r (r+2), HasDerivAt f (g u) u)
    (h₂ : ∀ u ∈ Icc r (r+2), HasDerivAt g (h u) u) :
    ∃ y ∈ Ioo r (r+2), h y = (f (r+2) - f (r+1)) - (f (r+1) - f r) := by
  have hx : ∀ u ∈ Icc r (r+1), HasDerivAt (fun v => f (v+1) - f v) (g (u+1) - g u) u := by
    rintro u ⟨hu,hu'⟩
    have hs := (h₁ (u+1) ⟨by linarith,by linarith⟩).comp
      (h := fun v : ℝ => v+1) u ((hasDerivAt_id' u).add_const 1)
    simpa only [Function.comp_def,mul_one] using hs.sub (h₁ u ⟨hu,by linarith⟩)
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := mean_step hx
  obtain ⟨y,⟨hy,hy'⟩,hy''⟩ := mean_step (x := x) (f := g) (g := h)
    (fun u hu => h₂ u ⟨hx.le.trans hu.1,hu.2.trans (by linarith)⟩)
  refine ⟨y,⟨hx.trans hy,by linarith⟩,hy''.trans ?_⟩
  rwa [show r+1+1 = r+2 by ring] at he

end Paths

namespace Matrix.Law
variable {W : Matrix} (L : Law W) {a r s : ℝ}

theorem offset (ha : 0 < a) (hs : a < s) :
    (paths a W.shear).offset s = L.f (s^2) + a^2 * L.g (s^2) := by
  have h : 0 < s^2-a^2 := by nlinarith
  have he := (L.radial (Real.sqrt_pos.mpr h) a).2.1
  rwa [Real.sq_sqrt h.le,sub_add_cancel] at he

theorem trace_eq (ha : 0 < a) (hs : a < s) :
    (paths a W.shear).trace a s = L.f (s^2) + s^2 * L.g (s^2) := by
  have hx : (paths a W.shear).axis s = L.f (s^2) := L.transverse s (ha.trans hs)
  rw [Paths.trace,hx,L.offset ha hs]
  field_simp

include L in
theorem trace_cont (ha : 0 < a) :
    ContinuousOn ((paths a W.shear).trace a) (Ioi a) := by
  intro s hs
  have hq : 0 < s^2 := sq_pos_of_pos (ha.trans hs)
  have hc := (hasDerivAt_id' s).pow 2
  have hd := (L.der _ hq).comp (h := fun u : ℝ => u^2) s hc
  have hg := (L.derG _ hq).comp (h := fun u : ℝ => u^2) s hc
  apply (hd.add (hc.mul hg)).continuousAt.continuousWithinAt.congr
  · exact fun _ h => L.trace_eq ha h
  · exact L.trace_eq ha hs

theorem potential_deriv (ha : 0 < a) (hr : a < r) (hs : a < s) :
    HasDerivAt ((paths a W.shear).potential a r) (L.primitive s) s := by
  have h := L.trace_cont ha
  have hu : uIcc r s ⊆ Ioi a := fun _ hx =>
    (lt_min hr hs).trans_le hx.1
  have hi := intervalIntegral.integral_hasDerivAt_right
    (a := r) (b := s) (h.mono hu).intervalIntegrable
    (h.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (h.continuousAt (isOpen_Ioi.mem_nhds hs))
  have hh := ha.trans hs
  have hd := (L.der _ (by positivity : 0 < s^2)).comp
    (h := fun u : ℝ => u^2) s ((hasDerivAt_id' s).pow 2)
  have ht := hd.congr_of_eventuallyEq (f₁ := (paths a W.shear).axis) (by
    filter_upwards [Ioi_mem_nhds hh] with u hu
    exact L.transverse u hu)
  convert ((hasDerivAt_id' s).mul ht).sub hi using 1
  rw [L.trace_eq ha hs,show (paths a W.shear).axis s = L.f (s^2) from L.transverse _ hh]
  unfold primitive b
  ring

include L in
/-- Exact equality with a positive multiple of the reflected curl
correlator at an intermediate time. -/
theorem intermediate (ha : 0 < a) (hr : a < r) :
    ∃ s ∈ Ioo r (r+2), (paths a W.shear).reading a r = s * W.reflected s / (r+2)^2 := by
  obtain ⟨s,hs,he⟩ := Paths.twice (r := r) (f := (paths a W.shear).potential a r)
    (g := L.primitive) (h := fun u => u * W.reflected u)
    (fun _ hu => L.potential_deriv ha hr (hr.trans_le hu.1))
    (fun _ hu => L.primitive_deriv ((ha.trans hr).trans_le hu.1))
  exact ⟨s,hs,congrArg (fun v => v / (r+2)^2) he.symm⟩

end Matrix.Law
end
end SpinGap.Planar

#print axioms SpinGap.Planar.Paths.twice
#print axioms SpinGap.Planar.Matrix.Law.offset
#print axioms SpinGap.Planar.Matrix.Law.trace_eq
#print axioms SpinGap.Planar.Matrix.Law.potential_deriv
#print axioms SpinGap.Planar.Matrix.Law.intermediate
