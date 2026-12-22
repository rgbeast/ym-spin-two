import Flux

/-! Momentum-space symbol of the trace-adjusted curl in four dimensions.
Indices are covariant, with sign convention (+---). -/
namespace SpinGap.Polarization
noncomputable section
open Flux
abbrev Momentum := Ix → ℝ
abbrev Tensor := Ix → Ix → ℂ

def sign (a : Ix) : ℝ := if a = 0 then 1 else -1
def metric (a b : Ix) : ℝ := if a = b then sign a else 0
def mass2 (p : Momentum) : ℝ := ∑ a, sign a * (p a)^2
def trace (t : Tensor) : ℂ := ∑ a, ↑(sign a) * t a a
def scalar (p : Momentum) (z : ℂ) : Tensor :=
  fun a b => z * (↑(p a) * ↑(p b) - ↑(mass2 p) * ↑(metric a b))

/-- An overall factor of i in the Fourier derivative is immaterial. -/
def curl (p : Momentum) (t : Tensor) (a b c : Ix) : ℂ :=
  ↑(p a) * t b c - ↑(p b) * t a c -
    (↑(metric b c) * ↑(p a) - ↑(metric a c) * ↑(p b)) * trace t / 3

lemma mass2_eq (p : Momentum) :
    mass2 p = (p 0)^2 - (p 1)^2 - (p 2)^2 - (p 3)^2 := by
  simp [mass2, Fin.sum_univ_four, sign]
  ring

lemma trace_scalar (p : Momentum) (z : ℂ) :
    trace (scalar p z) = -3 * z * ↑(mass2 p) := by
  simp [trace, scalar, metric, mass2_eq, Fin.sum_univ_four, sign]
  ring

lemma curl_scalar (p : Momentum) (z : ℂ) (a b c : Ix) :
    curl p (scalar p z) a b c = 0 := by
  rw [curl, trace_scalar]
  simp only [scalar]
  ring

lemma curl_vacuum (t : Tensor) (a b c : Ix) : curl 0 t a b c = 0 := by
  simp [curl]

/-- The timelike scalar subspace and the pure null longitudinal line
are both defined without division by invariant mass. -/
def Scalar (p : Momentum) (t : Tensor) := ∃ z, t = scalar p z

/-- Three times p² times the transverse traceless part of a conserved tensor.
This polynomial expression never divides by p². -/
def TT (p : Momentum) (t : Tensor) : Tensor :=
  fun a b => 3 * ↑(mass2 p) * t a b + scalar p (trace t) a b

def trans (p : Momentum) (t : Tensor) (b : Ix) : ℂ :=
  ∑ a, (↑(sign a) * ↑(p a)) * t a b

lemma TT_trace (p : Momentum) (t : Tensor) : trace (TT p t) = 0 := by
  have h : trace (TT p t) = 3 * ↑(mass2 p) * trace t + trace (scalar p (trace t)) := by
    unfold trace TT
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h,trace_scalar]
  ring

lemma scalar_trans (p : Momentum) (z : ℂ) (b : Ix) : trans p (scalar p z) b = 0 := by
  fin_cases b <;> simp [trans,scalar,metric,mass2_eq,Fin.sum_univ_four,sign] <;> ring

lemma TT_trans {p : Momentum} {t : Tensor} (ht : ∀ b, trans p t b = 0) (b : Ix) :
    trans p (TT p t) b = 0 := by
  have h : trans p (TT p t) b = 3 * ↑(mass2 p) * trans p t b + trans p (scalar p (trace t)) b := by
    unfold trans TT
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h,ht b,scalar_trans,mul_zero,add_zero]

lemma TT_zero {p : Momentum} {t : Tensor} (hp : 0 < mass2 p) :
    TT p t = 0 ↔ Scalar p t := by
  constructor
  · intro h
    refine ⟨-trace t / (3 * ↑(mass2 p)), ?_⟩
    funext a b
    have hz : (↑(mass2 p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have he : TT p t a b = 0 := congrFun (congrFun h a) b
    simp only [TT,scalar] at he ⊢
    field_simp
    linear_combination he
  · rintro ⟨z,rfl⟩
    funext a b
    simp only [TT,trace_scalar,Pi.zero_apply,scalar]
    ring

def SpinTwo (p : Momentum) (t : Tensor) : Prop := 0 < mass2 p ∧ TT p t ≠ 0

lemma spin_iff {p : Momentum} {t : Tensor} :
    SpinTwo p t ↔ 0 < mass2 p ∧ ¬ Scalar p t :=
  ⟨fun h => ⟨h.1,fun hs => h.2 ((TT_zero h.1).mpr hs)⟩,
   fun h => ⟨h.1,fun hz => h.2 ((TT_zero h.1).mp hz)⟩⟩

section
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

omit [NormedSpace ℝ L] in
lemma bounded_ray {b : L} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ r : ℝ, 1 ≤ r → r * ‖b‖ ≤ A) : b = 0 := by
  by_contra hn
  have hb := norm_pos_iff.mpr hn
  have ht := h (1 + A / ‖b‖) (le_add_of_nonneg_right (div_nonneg ha hb.le))
  rw [add_mul,one_mul,div_mul_cancel₀ A hb.ne'] at ht
  linarith

/-- The pp coefficient under a one-parameter null rotation is a bounded
quadratic vector polynomial. Both other coefficients vanish, including
in a polarization space of dimension greater than one. -/
theorem null_rotation (a b c : L) {M : ℝ}
    (h : ∀ r : ℝ, ‖a + r • b + (r^2) • c‖ ≤ M) : b = 0 ∧ c = 0 := by
  have ha : ‖a‖ ≤ M := by simpa using h 0
  have hm := (norm_nonneg _).trans ha
  have hb : b = 0 := by
    apply bounded_ray hm
    intro r hr
    have hh := (norm_sub_le _ _).trans (add_le_add (h r) (h (-r)))
    rw [neg_smul,neg_sq,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,
      sub_neg_eq_add, ← add_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at hh
    linarith
  refine ⟨hb, bounded_ray (A := M + ‖a‖) (by positivity) ?_⟩
  intro r hr
  have hh := (norm_sub_le _ _).trans (add_le_add (h r) (le_refl ‖a‖))
  rw [hb,smul_zero,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hh
  exact (mul_le_mul_of_nonneg_right (by nlinarith : r ≤ r^2) (norm_nonneg _)).trans hh
end

/-- Coordinates in the symmetric square of a null orthogonal plane.
The coefficient in front of pp stays bounded under the two null shears.
This only uses boundedness for each polarization coordinate separately. -/
def NullOrbit (p : Momentum) (t : Tensor) : Prop :=
  ∃ (e f : Momentum) (a b c d g h : ℂ) (M : ℝ),
    (∀ i j, t i j = a * ↑(p i) * ↑(p j) +
      b * (↑(p i)*↑(e j) + ↑(e i)*↑(p j))/2 +
      c * (↑(p i)*↑(f j) + ↑(f i)*↑(p j))/2 +
      d * ↑(e i)*↑(e j) + g * (↑(e i)*↑(f j) + ↑(f i)*↑(e j))/2 +
      h * ↑(f i)*↑(f j)) ∧
    ∀ r s : ℝ, ‖a + r • b + s • c + r^2 • d + (r*s) • g + s^2 • h‖ ≤ M

lemma NullOrbit.scalar_of_zero {p : Momentum} {t : Tensor}
    (H : NullOrbit p t) (hp : mass2 p = 0) : Scalar p t := by
  obtain ⟨e,f,a,b,c,d,g,h,M,hT,ho⟩ := H
  obtain ⟨hb,hd⟩ := null_rotation a b d (M := M) (fun r => by simpa using ho r 0)
  obtain ⟨hc,hh⟩ := null_rotation a c h (M := M) (fun r => by simpa using ho 0 r)
  have hg := (null_rotation a 0 g (M := M) (fun r => by
    simpa [hb,hc,hd,hh,pow_two] using ho r r)).2
  refine ⟨a,?_⟩
  funext i j
  simp [hT,hb,hc,hd,hg,hh,hp,scalar,mul_assoc]

/-- The pp entry of the covariance identity for the null-shell matrix
density. A finite family of columns factors that density. A null rotation
substitutes e ↦ e+r p and f ↦ f+s p in the transverse basis. -/
def NullGram (p : Momentum) (t : Tensor) : Prop :=
  ∃ (n : ℕ) (j : Fin n) (e f : Momentum) (a b c d g h : Fin n → ℂ),
    (∀ i k, t i k = a j * ↑(p i) * ↑(p k) +
      b j * (↑(p i)*↑(e k) + ↑(e i)*↑(p k))/2 +
      c j * (↑(p i)*↑(f k) + ↑(f i)*↑(p k))/2 +
      d j * ↑(e i)*↑(e k) + g j * (↑(e i)*↑(f k) + ↑(f i)*↑(e k))/2 +
      h j * ↑(f i)*↑(f k)) ∧
    ∀ r s : ℝ, (∑ i, ‖a i + r • b i + s • c i + r^2 • d i +
      (r*s) • g i + s^2 • h i‖^2) = ∑ i, ‖a i‖^2

lemma NullGram.orbit {p : Momentum} {t : Tensor} (H : NullGram p t) : NullOrbit p t := by
  obtain ⟨n,j,e,f,a,b,c,d,g,h,he,hcov⟩ := H
  refine ⟨e,f,a j,b j,c j,d j,g j,h j,Real.sqrt (∑ i, ‖a i‖^2),he,?_⟩
  intro r s
  apply Real.le_sqrt_of_sq_le
  rw [← hcov r s]
  exact Finset.single_le_sum (f := fun i => ‖a i + r • b i + s • c i + r^2 • d i +
    (r*s) • g i + s^2 • h i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- A convenient pointwise form of the spectral condition and of the
null little-group restriction. The vacuum tensor can be arbitrary. -/
structure Physical (p : Momentum) (t : Tensor) : Prop where
  future : 0 ≤ p 0
  cone : 0 ≤ mass2 p
  symmetry : ∀ a b, t a b = t b a
  conservation : ∀ b, trans p t b = 0
  null : mass2 p = 0 → p ≠ 0 → NullGram p t

lemma Physical.edge {p : Momentum} {t : Tensor} (h : Physical p t)
    {D : ℝ} (hd : 0 < D) (hs : SpinTwo p t → D^2 ≤ mass2 p)
    (hl : p 0 < D) (a b c : Ix) : curl p t a b c = 0 := by
  by_cases hz : p = 0
  · subst p
    exact curl_vacuum _ _ _ _
  have he : mass2 p < D^2 := by
    rw [mass2_eq]
    nlinarith [h.future, sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have hsc : Scalar p t := by
    rcases h.cone.eq_or_lt with heq|hp
    · exact (h.null heq.symm hz).orbit.scalar_of_zero heq.symm
    exact Classical.byContradiction fun hn => (not_le.mpr he) (hs (spin_iff.mpr ⟨hp,hn⟩))
  obtain ⟨z,rfl⟩ := hsc
  exact curl_scalar _ _ _ _ _

/-- At rest one off-diagonal component detects a nonzero spin-two mode. -/
lemma rest {p : Momentum} (h : p 1 = 0) (t : Tensor) :
    curl p t 0 1 2 = ↑(p 0) * t 1 2 := by simp [curl,metric,h]

end
end SpinGap.Polarization

#print axioms SpinGap.Polarization.curl_scalar
#print axioms SpinGap.Polarization.Physical.edge
#print axioms SpinGap.Polarization.rest

#print axioms SpinGap.Polarization.TT_trace
#print axioms SpinGap.Polarization.TT_trans
#print axioms SpinGap.Polarization.TT_zero
#print axioms SpinGap.Polarization.null_rotation
#print axioms SpinGap.Polarization.NullOrbit.scalar_of_zero

#print axioms SpinGap.Polarization.NullGram.orbit
