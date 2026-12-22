import Slab
import Diagonal

/-! Quantization in each spatial direction. Both reflected norms and
insertions are read with the unmodified physical time evolution. -/
namespace SpinGap.Operator
noncomputable section
open Filter Topology Diagonal Modes
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Resolution E} {D : ℝ} {a : ℝ → C(Space3,ℂ)}

structure Mirror (A : Resolution E) where
  pair : ℝ → E
  fixed : E
  norm : ∀ᶠ s in atTop,
    innerSL ℂ (pair s) (pair s) = innerSL ℂ fixed (A.U 0 s fixed)
  B : C(Plane,E)
  C : C(Plane,E)
  created : ∀ y, A.Created (B y) ∧ A.Created (C y)
  growth : ∃ F : ℝ, 0 ≤ F ∧ ∀ y, ‖B y‖ ≤ F*(1+‖y‖) ∧ ‖C y‖ ≤ F

def Mirror.read (P : Mirror A) (s : ℝ) (y : Plane) (t : ℝ) :=
  innerSL ℂ (P.pair s) (A.U 0 t (P.B y) + t • A.U 0 t (P.C y))

def Mirror.face (P : Mirror A) (hd : 0 < D) : Face E D where
  T := A.T D
  sa := A.sa (Resolution.inv_ok hd)
  bound := A.bound hd
  U := A.U D
  init := A.init hd.le
  cont := A.cont hd.le
  deriv := fun b _ ht => A.derivative hd b ht
  decay := fun _ ht => A.decay hd ht
  A := P.pair
  W := P.fixed
  V := A.U 0
  reflect := by
    filter_upwards [P.norm] with s he
    exact ⟨A.op_bound (Resolution.heat_ok le_rfl s).1 zero_le_one (fun _ =>
      Resolution.clipped le_rfl),le_of_eq (congrArg (fun z : ℂ => ‖z‖) he)⟩
  B := P.B
  C := P.C
  coef := P.growth

lemma Mirror.matching (P : Mirror A) (hd : 0 < D) (hs : A.CurlFloor D)
    (s : ℝ) (y : Plane) (t : ℝ) : (P.face hd).value s y t = P.read s y t := by
  simp only [Face.value,face,read,A.unchanged hd hs (P.created y).1,
    A.unchanged hd hs (P.created y).2]

/-- No threshold occurs in the Euclidean data. -/
structure Rotation (A : Resolution E) (a : ℝ → C(Space3,ℂ)) where
  radius : ℝ
  pos : 0 < radius
  side : Direction → Mirror A
  insert : ∀ᶠ s in atTop, ∀ d : Direction, ∀ y : Plane, ∀ t : ℝ, 0 ≤ t →
    a s (position d (radius+t) y) = (side d).read s y t

def Rotation.reflected (P : Rotation A a) (hd : 0 < D) (hs : A.CurlFloor D)
    (hl : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ᶠ s in atTop,
      ∀ x : Space3, ‖x‖ ≤ P.radius → ‖a s x‖ ≤ C*s^n) : Reflected E D a where
  radius := P.radius
  pos := P.pos
  side := fun d => (P.side d).face hd
  local_bound := hl
  insert := by
    filter_upwards [P.insert] with s h d y t ht
    exact (h d y t ht).trans ((P.side d).matching hd hs s y t).symm

end
end SpinGap.Operator
#print axioms SpinGap.Operator.Mirror.face
#print axioms SpinGap.Operator.Mirror.matching
#print axioms SpinGap.Operator.Rotation.reflected
