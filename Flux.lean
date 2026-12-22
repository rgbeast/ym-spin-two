import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
A local flux identity in four dimensions. The test space is on the complement
of the external insertions. The gradient of a Ward cutoff belongs there even
though the cutoff itself in general does not.
-/
namespace SpinGap.Flux
noncomputable section
open Finset

abbrev Ix := Fin 4

/-- Test derivatives and coordinate multiplication. Only the product rule is needed. -/
structure Calculus (V : Type) [AddCommGroup V] where
  X : Ix → V →+ V
  D : Ix → V →+ V
  leibniz : ∀ i j f, D i (X j f) = X j (D i f) + if i = j then f else 0

variable {V : Type} [AddCommGroup V]

/-- The weak symmetric conserved stress tensor, locally on the test space. -/
structure Stress (P : Calculus V) where
  T : Ix → Ix → V →+ ℂ
  symm : ∀ b c f, T b c f = T c b f
  conserved : ∀ b f, ∑ a, T b a (P.D a f) = 0

namespace Stress
variable {P : Calculus V} (S : Stress P)

def tr (f : V) := ∑ i, S.T i i f

def K (a b c : Ix) (f : V) :=
  -S.T b c (P.D a f) + S.T a c (P.D b f) +
  ((if b = c then S.tr (P.D a f) else 0) -
   (if a = c then S.tr (P.D b f) else 0)) / 3

/-- The superpotential with antisymmetric first two indices. -/
def U (a c b : Ix) (f : V) :=
  S.T b c (P.X a f) - S.T b a (P.X c f) +
  (if b = c then ∑ d, S.T d a (P.X d f) else 0) -
  (if b = a then ∑ d, S.T d c (P.X d f) else 0) -
  ((if b = c then S.tr (P.X a f) else 0) -
   (if b = a then S.tr (P.X c f) else 0)) / 3

lemma anti (a c b : Ix) (f : V) : S.U a c b f = -S.U c a b f := by
  unfold U
  ring

lemma tr_DX (a c : Ix) (f : V) :
    S.tr (P.D a (P.X c f)) = S.tr (P.X c (P.D a f)) +
      if a = c then S.tr f else 0 := by
  by_cases h : a = c <;> simp [P.leibniz, tr, h, sum_add_distrib]

lemma contract (b c : Ix) (f : V) :
    ∑ a, S.T b a (P.X c (P.D a f)) = -S.T b c f := by
  have h := S.conserved b (P.X c f)
  simp only [P.leibniz, map_add, apply_ite (S.T _ _), map_zero, sum_add_distrib] at h
  simpa using eq_neg_of_add_eq_zero_left h

lemma contract_trace (f : V) :
    ∑ a, ∑ d, S.T d a (P.X d (P.D a f)) = -S.tr f := by
  rw [sum_comm]
  simp only [S.contract, sum_neg_distrib, tr]

lemma div (b c : Ix) (f : V) :
    (∑ a, S.K a b c (P.X a f)) + (∑ a, S.U a c b (P.D a f)) =
      -2 * S.T b c f := by
  simp only [K, U, S.tr_DX]
  simp only [P.leibniz, map_add, if_true, apply_ite (S.T _ _), map_zero,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← sum_div, sum_ite_irrel, sum_ite_eq, sum_ite_eq',
    mem_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    S.contract, S.contract_trace, Nat.cast_ofNat]
  split_ifs <;> ring

def flux (b : Ix) (g : Ix → V) : ℂ := ∑ c, S.T b c (g c)
def moment (b : Ix) (g : Ix → V) : ℂ := ∑ c, ∑ a, S.K a b c (P.X a (g c))

/-- A closed gradient on the support of the Ward test kills the superpotential. -/
theorem compact_flux (b : Ix) (g : Ix → V) (closed : ∀ a c, P.D a (g c) = P.D c (g a)) :
    S.moment b g = -2 * S.flux b g := by
  have hz : ∑ c, ∑ a, S.U a c b (P.D a (g c)) = 0 := by
    have h : ∑ c, ∑ a, S.U a c b (P.D a (g c)) =
        -(∑ c, ∑ a, S.U a c b (P.D a (g c))) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro a _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro c _
      rw [closed a c]
      exact S.anti a c b _
    linear_combination h / 2
  unfold moment flux
  rw [← add_zero (∑ c, ∑ a, S.K a b c (P.X a (g c))), ← hz, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun c _ => S.div b c (g c)

lemma add_K (a b c : Ix) (f g : V) :
    S.K a b c (f+g) = S.K a b c f + S.K a b c g := by
  simp only [K, tr, map_add, Finset.sum_add_distrib]
  split_ifs <;> ring
lemma zero_K (a b c : Ix) : S.K a b c 0 = 0 := by simp [K, tr]
lemma diag_K (a b : Ix) (f : V) : S.K a a b f = 0 := by simp [K]

lemma split_moment (f : V) (u : Ix → V) :
    S.moment 0 (fun c => (if c = 0 then f else 0) + u c) =
      (∑ j : Fin 3, S.K j.succ 0 0 (P.X j.succ f)) + S.moment 0 u := by
  simp only [moment, map_add, S.add_K, sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, if_false, if_true, map_zero, S.zero_K, sum_const_zero,
    add_zero]
  rw [Fin.sum_univ_succ, S.diag_K, zero_add]

end Stress
end
end SpinGap.Flux
#print axioms SpinGap.Flux.Stress.compact_flux
#print axioms SpinGap.Flux.Stress.split_moment
