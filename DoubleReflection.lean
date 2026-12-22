import Universal

/-! Spatial and temporal quantization of one Schwinger reading.
The inputs concern only matrix elements of ordered approximants. Existence
of the unordered vectors and the double-reflection identity follow. -/
open Filter Set Topology MeasureTheory
open scoped InnerProductSpace Classical
namespace SpinGap.Reflection
open Diagonal Operator Modes
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Resolution E}

/-- Convergence of the two-copy kernel on pairs of ordered approximants.
No norm convergence of those approximants is included in this condition. -/
def KernelLimit (v : ℕ → E) (z : ℂ) :=
  Tendsto (fun p : ℕ × ℕ => ⟪v p.1,v p.2⟫_ℂ) atTop (𝓝 z)

variable {v : ℕ → E} {z : ℂ}

omit [CompleteSpace E] in
theorem KernelLimit.cauchy (h : KernelLimit v z) : CauchySeq v := by
  have hr : Tendsto (fun p : ℕ × ℕ => (⟪v p.1,v p.2⟫_ℂ).re)
      atTop (𝓝 z.re) := Complex.continuous_re.continuousAt.tendsto.comp h
  have hd : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 z.re) := by
    exact (hr.comp tendsto_atTop_diagonal).congr'
      (Eventually.of_forall fun n => inner_self_eq_norm_sq (𝕜 := ℂ) (v n))
  rw [← prod_atTop_atTop_eq] at hr
  have h1 := hd.comp (tendsto_fst (g := atTop (α := ℕ)))
  have h2 := hd.comp (tendsto_snd (f := atTop (α := ℕ)))
  have hh := ((h1.sub (hr.const_mul 2)).add h2).sqrt
  rw [show z.re - 2 * z.re + z.re = 0 by ring,Real.sqrt_zero] at hh
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  rw [← prod_atTop_atTop_eq]
  apply hh.congr'
  filter_upwards with p
  change Real.sqrt (‖v p.1‖ ^ 2 - 2 * RCLike.re ⟪v p.1,v p.2⟫_ℂ + ‖v p.2‖ ^ 2) =
    dist (v p.1) (v p.2)
  rw [dist_eq_norm,← norm_sub_sq (𝕜 := ℂ),Real.sqrt_sq (norm_nonneg _)]

def limit (v : ℕ → E) : E :=
  if h : CauchySeq v then (cauchySeq_tendsto_of_complete h).choose else 0

theorem KernelLimit.tends (h : KernelLimit v z) : Tendsto v atTop (𝓝 (limit v)) := by
  rw [limit,dif_pos h.cauchy]
  exact (cauchySeq_tendsto_of_complete h.cauchy).choose_spec

theorem KernelLimit.norm (h : KernelLimit v z) : ⟪limit v,limit v⟫_ℂ = z := by
  apply tendsto_nhds_unique (h.tends.inner h.tends)
  exact (show Tendsto _ _ _ from h).comp tendsto_atTop_diagonal

/-- A block includes its smearing, its coefficient and its tensor labels.
Only the permutation-symmetric readings of four separated blocks will
be used. `θ` reverses time and `ρ` reflects the chosen spatial coordinate.
`shift s` translates by s/2 in the original Euclidean time. -/
structure Blocks where
  X : Type
  S : Multiset X → ℂ
  F : X
  θ : X → X
  ρ : X → X
  shift : ℝ → X → X
  commute : ∀ x, ρ (θ x) = θ (ρ x)
  parallel : ∀ s x, ρ (shift s x) = shift s (ρ x)

namespace Blocks
variable (B : Blocks) (s : ℝ)

def spatial : ℂ :=
  let f := B.shift s B.F
  B.S ({B.ρ (B.θ f)} + {B.ρ f} + {B.θ f} + {f})

def temporal : ℂ :=
  let f := B.shift s B.F
  let g := B.shift s (B.ρ B.F)
  B.S ({B.θ f} + {B.θ g} + {f} + {g})

/-- Regroup the four blocks without swapping any operator factors
in a real-time matrix element. -/
theorem regroup : B.spatial s = B.temporal s := by
  unfold spatial temporal
  dsimp only
  rw [B.commute,B.parallel]
  congr 1
  ac_rfl

end Blocks

/-- Ordered approximations in the spatial and the temporal half-spaces.
The original-time half gives a single fixed sequence. The spatial half
can have a separate approximating sequence for each large separation. -/
structure Face (A : Resolution E) where
  blocks : Blocks
  spatial : ℝ → ℕ → E
  temporal : ℕ → E
  spatial_read : ∀ᶠ s in atTop, KernelLimit (spatial s) (blocks.spatial s)
  temporal_read : ∀ s : ℝ, 0 ≤ s →
    Tendsto (fun p : ℕ × ℕ => ⟪temporal p.1,A.U 0 s (temporal p.2)⟫_ℂ)
      atTop (𝓝 (blocks.temporal s))
  Z : Fin 3 → Plane → E
  source : ∀ j, A.Created (Z j 0)
  parallel : ∀ j, ∃ b : C(Plane,Space3), ∀ y, A.Shift (b y) (Z j 0) (Z j y)

namespace Face
variable (P : Face A)

omit [CompleteSpace E] in
lemma fixed_limit : KernelLimit P.temporal (P.blocks.temporal 0) := by
  simpa [KernelLimit,A.init le_rfl] using P.temporal_read 0 le_rfl

theorem reflect : ∀ᶠ s in atTop,
    ⟪limit (P.spatial s),limit (P.spatial s)⟫_ℂ =
      ⟪limit P.temporal,A.U 0 s (limit P.temporal)⟫_ℂ := by
  filter_upwards [P.spatial_read,eventually_ge_atTop (0 : ℝ)] with s hs ht
  rw [hs.norm,P.blocks.regroup]
  have hv := P.fixed_limit.tends
  symm
  apply tendsto_nhds_unique (hv.inner (((A.U 0 s).continuous.tendsto _).comp hv))
  exact (P.temporal_read s ht).comp tendsto_atTop_diagonal

def face : SpatialFace A where
  pair s := limit (P.spatial s)
  fixed := limit P.temporal
  reflection := P.reflect
  Z := P.Z
  source := P.source
  parallel := P.parallel

end Face

/-- The six coordinate faces of one word. -/
structure Data (A : Resolution E) (v : Fin 3 → ℝ → Space3 → ℂ) where
  radius : ℝ
  pos : 0 < radius
  side : Direction → Face A
  insert : ∀ᶠ s in atTop, ∀ d : Direction, ∀ y : Plane, ∀ t : ℝ, 0 ≤ t → ∀ j,
    Tendsto (fun n => ⟪(side d).spatial s n,A.U 0 t ((side d).Z j y)⟫_ℂ) atTop
      (𝓝 (-Complex.I * v j s (position d (radius+t) y)))

variable {a : Fin 3 → ℝ → Space3 → ℂ}

def Data.spatial (P : Data A a) : Operator.Spatial A a where
  radius := P.radius
  pos := P.pos
  side d := (P.side d).face
  insert := by
    have h := eventually_all.mpr (fun d => (P.side d).spatial_read)
    filter_upwards [h,P.insert] with s hs hi d y t ht j
    exact tendsto_nhds_unique (hi d y t ht j) ((hs d).tends.inner tendsto_const_nhds)

end
end SpinGap.Reflection
#print axioms SpinGap.Reflection.KernelLimit.cauchy
#print axioms SpinGap.Reflection.KernelLimit.tends
#print axioms SpinGap.Reflection.KernelLimit.norm
#print axioms SpinGap.Reflection.Blocks.regroup
#print axioms SpinGap.Reflection.Face.reflect
#print axioms SpinGap.Reflection.Data.spatial
