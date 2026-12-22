import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Complex Set Filter Topology
namespace SpinGap
noncomputable section

def box (X l u : ℝ) : Set ℂ := {z | |z.re| ≤ X ∧ l ≤ z.im ∧ z.im ≤ u}

lemma box_closed (X l u : ℝ) : IsClosed (box X l u) :=
  (isClosed_le continuous_re.abs continuous_const).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_im continuous_const))

lemma edge {X l u : ℝ} {z : ℂ} (hz : z ∈ frontier (box X l u)) :
    |z.re| = X ∨ z.im = l ∨ z.im = u := by
  obtain ⟨a,b,c⟩ := (box_closed X l u).frontier_subset hz
  by_contra! h
  apply hz.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [continuous_re.abs.continuousAt.eventually
    (eventually_lt_nhds (lt_of_le_of_ne a h.1)),
    continuous_im.continuousAt.eventually (eventually_gt_nhds (lt_of_le_of_ne b (Ne.symm h.2.1))),
    continuous_im.continuousAt.eventually (eventually_lt_nhds (lt_of_le_of_ne c h.2.2))]
    with w ha hb hc using ⟨le_of_lt ha, le_of_lt hb, le_of_lt hc⟩

lemma comparison {m A : ℝ} (hm : 0 ≤ m) (ha : m ≤ A) (x : ℝ) :
    A * Real.cosh x - (A-m) ≤ Real.sqrt (m^2 + A^2 * Real.sinh x ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h := mul_nonneg (mul_nonneg (hm.trans ha) (sub_nonneg.mpr ha))
    (sub_nonneg.mpr (Real.one_le_cosh x))
  nlinarith [congrArg (fun t : ℝ => A^2 * t) (Real.cosh_sq x)]

lemma cre (z : ℂ) : (cosh z).re = Real.cosh z.re * Real.cos z.im := by
  simp [Complex.cosh, Complex.exp_re, Real.cosh_eq]
  ring

lemma sre (z : ℂ) : (sinh z).re = Real.sinh z.re * Real.cos z.im := by
  simp [Complex.sinh, Complex.exp_re, Real.sinh_eq]
  ring

lemma sim (z : ℂ) : (sinh z).im = Real.cosh z.re * Real.sin z.im := by
  simp [Complex.sinh, Complex.exp_im, Real.cosh_eq]
  ring

lemma bounded (X l u : ℝ) : Bornology.IsBounded (box X l u) := by
  apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := X + max (-l) u)).subset
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_eq_abs]
  exact (abs_le_abs_re_add_abs_im z).trans (add_le_add hz.1 (abs_le.mpr
    ⟨by linarith [hz.2.1, le_max_left (-l) u], hz.2.2.trans (le_max_right _ _)⟩))

lemma weighted {X l u s e : ℝ} {f W : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (box X l u)) (hw : Differentiable ℂ W)
    (he : ∀ z ∈ frontier (box X l u), ‖f z‖ ≤ Real.exp (s * (e - (W z).re))) :
    ∀ z ∈ box X l u, ‖f z‖ ≤ Real.exp (s * (e - (W z).re)) := by
  let g := fun z => f z * Complex.exp (s * W z)
  have equiv (z : ℂ) : ‖f z‖ ≤ Real.exp (s * (e - (W z).re)) ↔
      ‖g z‖ ≤ Real.exp (s*e) := by
    simp only [g, norm_mul, norm_eq_abs, Complex.abs_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      mul_sub, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have hg : DifferentiableOn ℂ g (closure (box X l u)) := by
    rw [(box_closed X l u).closure_eq]
    exact hf.mul ((Complex.differentiable_exp.comp
      ((differentiable_const (s : ℂ)).mul hw)).differentiableOn)
  intro z hz
  exact (equiv z).mpr (Complex.norm_le_of_forall_mem_frontier_norm_le
    (bounded X l u) hg.diffContOnCl (fun w h => (equiv w).mp (he w h)) (subset_closure hz))

def H : ℝ := Real.pi / 2

lemma h_one : 1 < H := by
  unfold H
  exact lt_of_le_of_ne (by linarith [Real.two_le_pi]) (fun h => by
    have h1 := Real.cos_one_pos
    rw [h, Real.cos_pi_div_two] at h1
    exact lt_irrefl _ h1)

def bar (z : ℂ) := (z - H * I) * sinh z

lemma bar_re (z : ℂ) : (bar z).re =
    z.re * Real.sinh z.re * Real.cos z.im +
    (H-z.im) * Real.cosh z.re * Real.sin z.im := by
  simp [bar, mul_re, sre, sim]
  ring

lemma lower_bar {z : ℂ} (hy : 0 ≤ z.im) (hy' : z.im ≤ H) :
    |z.re| * Real.sinh |z.re| * Real.cos z.im ≤ (bar z).re := by
  rw [bar_re, ← Real.abs_sinh, ← abs_mul, _root_.abs_of_nonneg]
  · exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hy') (Real.cosh_pos _).le)
      (Real.sin_nonneg_of_nonneg_of_le_pi hy (by unfold H at hy'; linarith)))
  · rcases le_total 0 z.re with hp|hp
    · exact mul_nonneg hp (Real.sinh_nonneg_iff.mpr hp)
    · exact mul_nonneg_of_nonpos_of_nonpos hp
        (by simpa using (Real.sinh_le_sinh.mpr hp))

lemma cpos {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ H) : 0 ≤ Real.cos y :=
  Real.cos_nonneg_of_mem_Icc ⟨by unfold H at hu; linarith, hu⟩

lemma bar_pos {z : ℂ} (hy : 0 ≤ z.im) (hu : z.im ≤ H) : 0 ≤ (bar z).re :=
  le_trans (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sinh_nonneg_iff.mpr
    (abs_nonneg _))) (cpos hy hu)) (lower_bar hy hu)

lemma side {X A t : ℝ} (hx : 1 ≤ X) (ha : 0 ≤ A) (ht : 0 ≤ t)
    (hX : 2*A ≤ t*X) {z : ℂ} (he : |z.re| = X)
    (hy : 0 ≤ z.im) (hu : z.im ≤ H) : A * (cosh z).re ≤ t * (bar z).re := by
  have hs := hx.trans (Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ X))
  have hc : Real.cosh X ≤ 2 * Real.sinh X := by
    nlinarith [Real.cosh_sq X]
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower_bar hy hu) ht)
  rw [cre, ← Real.cosh_abs z.re, he, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (cpos hy hu)
  nlinarith [mul_le_mul_of_nonneg_left hc ha,
    mul_le_mul_of_nonneg_right hX (by linarith : 0 ≤ Real.sinh X)]

def V (A d t : ℝ) (z : ℂ) : ℂ :=
  A * cosh z - d - (d/H : ℝ) * I * z - t * bar z

lemma v_re (A d t : ℝ) (z : ℂ) : (V A d t z).re =
    A * (cosh z).re - d + d/H * z.im - t * (bar z).re := by
  simp [V, mul_re, mul_im]

lemma dv (A d t : ℝ) : Differentiable ℂ (V A d t) := by
  unfold V bar
  exact ((((differentiable_const _).mul Complex.differentiable_cosh).sub
    (differentiable_const _)).sub ((differentiable_const _).mul differentiable_id)).sub
    ((differentiable_const _).mul ((differentiable_id.sub
      (differentiable_const _)).mul Complex.differentiable_sinh))

lemma choose_top {A X e : ℝ} (he : 0 < e) :
    ∃ u : ℝ, 1 < u ∧ u < H ∧ A * Real.cosh X * Real.cos u < e := by
  have h : Continuous (fun y => A * Real.cosh X * Real.cos y) :=
    continuous_const.mul Real.continuous_cos
  have h' : A * Real.cosh X * Real.cos H < e := by
    simpa [H, Real.cos_pi_div_two] using he
  have hevt : ∀ᶠ y in 𝓝[<] H, 1 < y ∧ A * Real.cosh X * Real.cos y < e :=
    ((eventually_gt_nhds h_one : ∀ᶠ y in 𝓝 H, 1 < y).and
      (h.continuousAt.eventually (eventually_lt_nhds h'))).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, ⟨hy, hy'⟩, hyH⟩ := (hevt.and self_mem_nhdsWithin).exists
  exact ⟨y,hy,hyH,hy'⟩

lemma upper {m A t e s X u : ℝ} {f : ℂ → ℂ}
    (hm : 0 ≤ m) (ha : m < A) (ht : 0 ≤ t) (he : 0 ≤ e) (hs : 0 ≤ s)
    (hx : 1 ≤ X) (hX : 2*A ≤ t*X) (hu : u < H)
    (htop : A * Real.cosh X * Real.cos u < e)
    (hf : DifferentiableOn ℂ f (box X 0 u))
    (hb : ∀ z ∈ box X 0 u, ‖f z‖ ≤ Real.exp (s*e))
    (hr : ∀ z ∈ box X 0 u, z.im = 0 →
      ‖f z‖ ≤ Real.exp (s*(e - Real.sqrt (m^2 + A^2 * Real.sinh z.re ^ 2)))) :
    ∀ z ∈ box X 0 u, ‖f z‖ ≤ Real.exp (s*(2*e - (V A (A-m) t z).re)) := by
  apply weighted hf (dv _ _ _)
  intro z hz
  have h := (box_closed X 0 u).frontier_subset hz
  have hy := h.2.2.trans hu.le
  have hn := mul_nonneg ht (bar_pos h.2.1 hy)
  have hd : (A-m)/H * z.im ≤ A-m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [h_one] : 0 < H)]
    exact mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha.le)
  rw [v_re]
  by_cases h0 : z.im = 0
  · apply (hr z h h0).trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hs
    rw [cre, h0, Real.cos_zero, mul_one, mul_zero]
    linarith [comparison hm ha.le z.re]
  apply (hb z h).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hs
  rcases edge hz with h1|h1|h1
  · linarith [side hx (hm.trans ha.le) ht hX h1 h.2.1 hy]
  · contradiction
  · have hc := Real.cosh_le_cosh.mpr (h.1.trans (le_abs_self X))
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (hm.trans ha.le)) (cpos h.2.1 hy)
    rw [cre, ← mul_assoc A]
    rw [← h1] at htop
    linarith

def W (A d c : ℝ) (z : ℂ) := A * cosh z - d - c * (z*z)

lemma w_re (A d c : ℝ) (z : ℂ) : (W A d c z).re =
    A * (cosh z).re - d - c * (z.re*z.re-z.im*z.im) := by
  simp [W, mul_re]

lemma dw (A d c : ℝ) : Differentiable ℂ (W A d c) :=
  (((differentiable_const _).mul Complex.differentiable_cosh).sub
    (differentiable_const _)).sub ((differentiable_const _).mul
      (differentiable_id.mul differentiable_id))

lemma gain {A d t c : ℝ} (hc : 0 ≤ c) (hd : d/H = 2*c)
    {z : ℂ} (hy : 0 ≤ z.im) (hu : z.im ≤ 1)
    (hedge : |z.re| = 1 ∨ z.im = 1) (hb : t*(bar z).re ≤ c/4) :
    (W A d c z).re + 3*c/4 ≤ (V A d t z).re := by
  rw [w_re, v_re, hd]
  rcases hedge with hx|hx
  · have hh : z.re*z.re = 1 := by
      rcases eq_or_eq_neg_of_abs_eq hx with hh|hh <;> rw [hh] <;> norm_num
    rw [hh]
    nlinarith [mul_nonneg hc (show 0 ≤ 2*z.im-z.im*z.im by nlinarith)]
  · rw [hx]
    nlinarith [mul_nonneg hc (mul_self_nonneg z.re)]

lemma small_bar {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ box 1 0 1, t*(bar z).re ≤ c/4 := by
  have hk : IsCompact (box 1 0 1) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨box_closed _ _ _, bounded _ _ _⟩
  have h : Continuous (fun z => (bar z).re) :=
    continuous_re.comp ((continuous_id.sub continuous_const).mul Complex.continuous_sinh)
  obtain ⟨B,hB⟩ := hk.bddAbove_image h.continuousOn
  have hpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(c/4)/max B 1, by positivity, ?_⟩
  intro z hz
  apply le_trans (mul_le_mul_of_nonneg_left
    (show (bar z).re ≤ max B 1 from (hB (mem_image_of_mem _ hz)).trans
      (le_max_left _ _)) (by positivity : 0 ≤ (c/4)/max B 1))
  exact (div_mul_cancel₀ _ hpos.ne').le

/-- A single scale on a closed rectangle, in the variable w with q = 2 A sinh w. -/
structure Sample (m A X u e s : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < s
  hol : DifferentiableOn ℂ f (box X (-u) u)
  small : ∀ z ∈ box X (-u) u, ‖f z‖ ≤ Real.exp (s*e)
  axis : ∀ z ∈ box X (-u) u, z.im = 0 →
    ‖f z‖ ≤ Real.exp (s*(e - Real.sqrt (m^2 + A^2 * Real.sinh z.re ^ 2)))

variable {m A X u e s : ℝ} {f : ℂ → ℂ}

lemma neg_box {z : ℂ} (hz : z ∈ box X (-u) u) : -z ∈ box X (-u) u := by
  simp only [box, mem_setOf_eq, neg_re, neg_im, abs_neg]
  exact ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩

lemma Sample.flip (h : Sample m A X u e s f) :
    Sample m A X u e s (fun z => f (-z)) := by
  refine ⟨h.pos, h.hol.comp differentiable_neg.differentiableOn
    (fun _ hz => neg_box hz), fun z hz => h.small _ (neg_box hz), ?_⟩
  intro z hz h0
  simpa only [neg_re, Real.sinh_neg, neg_sq] using
    h.axis _ (neg_box hz) (by simp [h0])

lemma half_edge {t c : ℝ} (hm : 0 ≤ m) (ha : m < A)
    (ht : 0 < t) (hc : 0 < c) (hd : (A-m)/H = 2*c)
    (htb : ∀ z ∈ box 1 0 1, t*(bar z).re ≤ c/4)
    (hx : 1 ≤ X) (hX : 2*A ≤ t*X) (hu : 1 < u) (hu' : u < H)
    (htop : A * Real.cosh X * Real.cos u < c/8)
    (h : Sample m A X u (c/8) s f)
    {z : ℂ} (hz : z ∈ box 1 0 1) (hedge : |z.re| = 1 ∨ z.im = 1) :
    ‖f z‖ ≤ Real.exp (s*(-c/2 - (W A (A-m) c z).re)) := by
  have sub : box X 0 u ⊆ box X (-u) u :=
    fun _ hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩
  apply (upper hm ha ht.le (by positivity) h.pos.le hx hX hu' htop (h.hol.mono sub)
    (fun w hw => h.small w (sub hw)) (fun w hw => h.axis w (sub hw)) z
    ⟨hz.1.trans hx, hz.2.1, hz.2.2.trans hu.le⟩).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  linarith [gain (A := A) hc.le hd hz.2.1 hz.2.2 hedge (htb z hz)]

/-- Uniform improvement at the origin on one finite rectangle. -/
theorem improvement (hm : 0 ≤ m) (ha : m < A) :
    ∃ X u c : ℝ, 1 ≤ X ∧ 1 < u ∧ u < H ∧ 0 < c ∧
      ∀ (s : ℝ) (f : ℂ → ℂ), Sample m A X u (c/8) s f →
        ‖f 0‖ ≤ Real.exp (s*(-m-c/2)) := by
  let c := (A-m)/H/2
  have hp : 0 < H := by linarith [h_one]
  have hc : 0 < c := by dsimp [c]; have := sub_pos.mpr ha; positivity
  have hd : (A-m)/H = 2*c := by dsimp [c]; ring
  obtain ⟨t,ht,htb⟩ := small_bar hc
  let X := max 1 (2*A/t)
  have hx : 1 ≤ X := le_max_left _ _
  have hX : 2*A ≤ t*X := by
    rw [mul_comm t]
    exact (div_le_iff₀ ht).mp (le_max_right _ _)
  obtain ⟨u,hu,hu',htop⟩ := choose_top (A := A) (X := X) (show 0 < c/8 by positivity)
  refine ⟨X,u,c,hx,hu,hu',hc,?_⟩
  intro s f h
  have hf : DifferentiableOn ℂ f (box 1 (-1) 1) := h.hol.mono
    (fun _ hz => ⟨hz.1.trans hx, by linarith [hz.2.1], hz.2.2.trans hu.le⟩)
  have he : ∀ z ∈ frontier (box 1 (-1) 1),
      ‖f z‖ ≤ Real.exp (s*(-c/2 - (W A (A-m) c z).re)) := by
    intro z hz
    obtain ⟨hh,hl,hr⟩ := (box_closed 1 (-1) 1).frontier_subset hz
    rcases le_total 0 z.im with hy|hy
    · apply half_edge hm ha ht hc hd htb hx hX hu hu' htop h ⟨hh,hy,hr⟩
      rcases edge hz with h1|h1|h1
      · exact Or.inl h1
      · linarith
      · exact Or.inr h1
    · have hb : -z ∈ box 1 0 1 := by
        simp only [box, mem_setOf_eq, neg_re, abs_neg, neg_im]
        exact ⟨hh,by linarith,by linarith⟩
      have he : |(-z).re| = 1 ∨ (-z).im = 1 := by
        simp only [neg_re, abs_neg, neg_im]
        rcases edge hz with h1|h1|h1
        · exact Or.inl h1
        · exact Or.inr (by linarith)
        · linarith
      simpa [W] using half_edge hm ha ht hc hd htb hx hX hu hu' htop h.flip hb he
  have h0 := weighted hf (dw _ _ _) he 0 (by norm_num [box])
  have eq : -c/2 - (W A (A-m) c 0).re = -m-c/2 := by
    simp [W]
    ring
  rwa [eq] at h0

/-- Uniform estimates on arbitrary compact subrectangles and sharpness at zero
    preclude a threshold larger than twice the mass. -/
theorem sharp_gap {D : ℝ} (hm : 0 ≤ m)
    (h : ∀ X u e : ℝ, 1 ≤ X → 1 < u → u < H → 0 < e →
      ∃ (s : ℝ) (f : ℂ → ℂ), Sample m (D/2) X u e s f ∧
        Real.exp (s*(-m-e)) ≤ ‖f 0‖) : D/2 ≤ m := by
  by_contra! ha
  obtain ⟨X,u,c,hx,hu,hu',hc,hi⟩ := improvement hm ha
  obtain ⟨s,f,hf,h0⟩ := h X u (c/8) hx hu hu' (by positivity)
  have hi' := Real.exp_le_exp.mp (h0.trans (hi s f hf))
  exact (not_lt.mpr hi') (mul_lt_mul_of_pos_left (by linarith) hf.pos)

#print axioms sharp_gap

/-- The plane minus the two closed imaginary rays starting at ±iD. -/
def slit (D : ℝ) : Set ℂ := {q | q.re ≠ 0 ∨ |q.im| < D}

def change (D : ℝ) (w : ℂ) := D * sinh w

lemma into_slit {D : ℝ} (hd : 0 < D) (hu : u < H) :
    MapsTo (change D) (box X (-u) u) (slit D) := by
  intro z hz
  have hcos : 0 < Real.cos z.im :=
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_neg hu) hz.2.1,
      lt_of_le_of_lt hz.2.2 hu⟩
  by_cases hr : z.re = 0
  · right
    have hy : |Real.sin z.im| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.sin_sq_add_cos_sq z.im, sq_pos_of_pos hcos]
    simpa [change, mul_im, sim, hr, abs_mul, _root_.abs_of_pos hd] using
      (mul_lt_mul_of_pos_left hy hd)
  · left
    simpa [change, mul_re, sre] using
      (mul_ne_zero hd.ne' (mul_ne_zero (mt Real.sinh_eq_zero.mp hr) hcos.ne'))

lemma along_axis {D : ℝ} {z : ℂ} (hz : z.im = 0) :
    (change D z).im = 0 ∧
    (change D z).re ^ 2 / 4 = (D/2)^2 * Real.sinh z.re ^ 2 := by
  simp [change, mul_re, mul_im, sre, sim, hz]
  ring

/-- Analytic input for one word. No logarithm of a possibly zero value is used.
    The constants in the eventual estimates may depend on the compact set and word. -/
structure SlitFamily (m D b : ℝ) (J : ℝ → ℂ → ℂ) : Prop where
  hol : ∀ᶠ r in atTop, DifferentiableOn ℂ (J r) (slit D)
  growth : ∀ K : Set ℂ, IsCompact K → K ⊆ slit D → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r in atTop, ∀ q ∈ K, ‖J r q‖ ≤ Real.exp (r*ε)
  decay : ∀ K : Set ℂ, IsCompact K → K ⊆ slit D → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r in atTop, ∀ q ∈ K, q.im = 0 →
      ‖J r q‖ ≤ Real.exp (r*(ε - Real.sqrt (m^2 + q.re^2/4)))
  origin : ∀ ε : ℝ, 0 < ε →
    ∃ᶠ r in atTop, Real.exp (r*(-b-ε)) ≤ ‖J r 0‖

/-- Words may approach the spectral infimum without attaining it. -/
theorem slit_gap {D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (J : ℝ → ℂ → ℂ),
      b < m + δ ∧ SlitFamily m D b J) : D/2 ≤ m := by
  apply sharp_gap hm
  intro X u ε _ _ hu he
  obtain ⟨b,J,hb,hj⟩ := words (ε/2) (by positivity)
  let K := change D '' box X (-u) u
  have diff : Differentiable ℂ (change D) :=
    (differentiable_const _).mul Complex.differentiable_sinh
  have hk : IsCompact K :=
    (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨box_closed _ _ _, bounded _ _ _⟩).image diff.continuous
  have sub : K ⊆ slit D := (into_slit hd hu).image_subset
  obtain ⟨r,hr,hh,hg,ha,h0⟩ := ((eventually_gt_atTop (0 : ℝ)).and_frequently
    (hj.hol.and_frequently ((hj.growth K hk sub ε he).and_frequently ((hj.decay K hk sub ε he).and_frequently
      (hj.origin (ε/2) (by positivity)))))).exists
  refine ⟨r,J r ∘ change D, ⟨hr,hh.comp diff.differentiableOn (into_slit hd hu),
    fun z hz => hg _ (mem_image_of_mem _ hz), ?_⟩, ?_⟩
  · intro z hz h0z
    obtain ⟨hi,heq⟩ := along_axis (D := D) h0z
    simpa only [Function.comp_apply, heq] using ha _ (mem_image_of_mem _ hz) hi
  · simp only [Function.comp_apply, change, Complex.sinh_zero, mul_zero]
    exact le_trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith) hr.le)) h0

#print axioms slit_gap

lemma absorb {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ a : ℝ,
      2 * Real.exp (r*a) ≤ Real.exp (r*(a+ε)) := by
  filter_upwards [eventually_ge_atTop (1/ε)] with r hr a
  rw [mul_add, Real.exp_add, mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith [(div_le_iff₀ he).mp hr, Real.add_one_le_exp (r*ε)]

lemma triangle (a b : ℂ) : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
  simpa only [sub_add_cancel] using norm_add_le (a-b) b

/-- G is the original transform on the real line. J is its approximation on
    the slit plane. Error is smaller than any fixed exponential on the real line. -/
structure Approximation (m D b : ℝ) (G : ℝ → ℝ → ℂ) (J : ℝ → ℂ → ℂ) : Prop where
  hol : ∀ᶠ r in atTop, DifferentiableOn ℂ (J r) (slit D)
  poly : ∀ K : Set ℂ, IsCompact K → K ⊆ slit D → ∃ (C : ℝ) (n : ℕ),
    ∀ᶠ r in atTop, ∀ q ∈ K, ‖J r q‖ ≤ C*r^n
  error : ∀ L : ℝ, ∀ᶠ r in atTop, ∀ x : ℝ, ‖J r x - G r x‖ ≤ Real.exp (r*(-L))
  axis : ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r in atTop, ∀ x ∈ K, ‖G r x‖ ≤ Real.exp (r*(ε - Real.sqrt (m^2 + x^2/4)))
  origin : ∀ ε : ℝ, 0 < ε →
    ∃ᶠ r in atTop, Real.exp (r*(-b-ε)) ≤ ‖G r 0‖

lemma polynomial (C : ℝ) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, C*r^n ≤ Real.exp (r*ε) := by
  have ht : Tendsto (fun r : ℝ => r*ε) atTop atTop :=
    Tendsto.atTop_mul_const he tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop n).comp ht).eventually
      (eventually_ge_atTop (C / ε^n))] with r hr h
  change C / ε^n ≤ Real.exp (r*ε) / (r*ε)^n at h
  have hh := (le_div_iff₀ (by positivity : 0 < (r*ε)^n)).mp h
  rw [mul_pow, mul_comm (r^n), ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hh
  exact hh

lemma Approximation.transfer {D b : ℝ} {G : ℝ → ℝ → ℂ} {J : ℝ → ℂ → ℂ}
    (h : Approximation m D b G J) : SlitFamily m D b J := by
  refine ⟨h.hol, ?_, ?_, ?_⟩
  · intro K hk hsub ε he
    obtain ⟨C,n,hp⟩ := h.poly K hk hsub
    filter_upwards [hp, polynomial C n he] with r hr hr' q hq using (hr q hq).trans hr'
  · intro K hk _ ε he
    have he' : 0 < ε/2 := half_pos he
    have hk' := hk.image Complex.continuous_re
    have hc : Continuous (fun x : ℝ => Real.sqrt (m^2 + x^2/4)) :=
      Real.continuous_sqrt.comp (continuous_const.add
        ((continuous_id.pow 2).div_const 4))
    obtain ⟨L,hL⟩ := hk'.bddAbove_image hc.continuousOn
    filter_upwards [h.axis _ hk' _ he', h.error L, absorb he',
      eventually_gt_atTop (0 : ℝ)] with r ha herr h2 hr q hq hqi
    have hi : q.re ∈ Complex.re '' K := mem_image_of_mem _ hq
    have hl : Real.sqrt (m^2 + q.re^2/4) ≤ L := hL (mem_image_of_mem _ hi)
    have hq' : (q.re : ℂ) = q := by apply Complex.ext <;> simp [hqi]
    have hh := herr q.re
    rw [hq'] at hh
    let a := ε/2 - Real.sqrt (m^2 + q.re^2/4)
    have hh' : ‖J r q - G r q.re‖ ≤ Real.exp (r*a) :=
      hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by dsimp [a]; linarith) hr.le))
    have hsum := (triangle (J r q) (G r q.re)).trans (add_le_add hh' (ha q.re hi))
    have eq : ε - Real.sqrt (m^2 + q.re^2/4) = a+ε/2 := by dsimp [a]; ring
    rw [eq]
    apply le_trans _ (h2 a)
    rw [two_mul]
    exact hsum
  · intro ε he
    have he' := half_pos he
    refine ((h.origin _ he').and_eventually ((h.error (b+ε)).and (absorb he'))).mono ?_
    rintro r ⟨h0,herr,h2⟩
    have ht := triangle (G r 0) (J r 0)
    rw [norm_sub_rev] at ht
    have hr := herr 0
    rw [ofReal_zero, show -(b+ε) = -b-ε by ring] at hr
    have hh := h2 (-b-ε)
    rw [show -b-ε+ε/2 = -b-ε/2 by ring] at hh
    linarith

theorem analytic_gap {D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (G : ℝ → ℝ → ℂ) (J : ℝ → ℂ → ℂ),
      b < m + δ ∧ Approximation m D b G J) : D/2 ≤ m := by
  apply slit_gap hm hd
  intro δ hδ
  obtain ⟨b,G,J,hb,h⟩ := words δ hδ
  exact ⟨b,J,hb,h.transfer⟩

#print axioms analytic_gap
end
end SpinGap
