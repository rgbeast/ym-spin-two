import Ward

open Set Filter Topology
namespace SpinGap
noncomputable section

/-- Dyadic evaluation of a Taylor polynomial with the base radius absorbed
into its coefficients. -/
def sample (n : ℕ) (c : ℕ → ℂ) (j : ℕ) :=
  ∑ k ∈ Finset.range (n+1), c k * ((2:ℂ)^j)^k

lemma cancel_top (n : ℕ) (c : ℕ → ℂ) (j : ℕ) :
    sample n (fun k => ((2:ℂ)^(n+1) - 2^k) * c k) j =
      (2:ℂ)^(n+1) * sample (n+1) c j - sample (n+1) c (j+1) := by
  unfold sample
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ _ (n+1)]
  simp only [pow_succ (2:ℂ) j, mul_pow]
  rw [show (2:ℂ)^(n+1) * (c (n+1) * (2^j)^(n+1)) -
    c (n+1)*((2^j)^(n+1)*2^(n+1)) = 0 by ring, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma dyadic_control (n : ℕ) (c : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ≤ n, ‖sample n c j‖ ≤ B) : ‖c 0‖ ≤ 3^n * B := by
  induction n generalizing c B with
  | zero => simpa [sample] using h 0 le_rfl
  | succ n ih =>
    let d := fun k : ℕ => ((2:ℂ)^(n+1) - 2^k) * c k
    have hd : ∀ j ≤ n, ‖sample n d j‖ ≤ ((2:ℝ)^(n+1)+1)*B := by
      intro j hj
      dsimp only [d]
      rw [cancel_top]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_pow, Complex.norm_ofNat, add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h j (by omega)) (by positivity))
        (h (j+1) (by omega))
    have hi := ih d (by positivity) hd
    have ht : (2:ℝ) ≤ 2^(n+1) := by
      simpa using (pow_le_pow_right (show (1:ℝ) ≤ 2 by norm_num)
        (show 1 ≤ n+1 by omega))
    have he : (2:ℂ)^(n+1) - 2^(0:ℕ) = ↑((2:ℝ)^(n+1)-1) := by push_cast; ring
    dsimp only [d] at hi
    rw [norm_mul, he, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hi
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(n+1)-1 by linarith)
    apply hi.trans
    have hh := mul_le_mul_of_nonneg_right
      (show (2:ℝ)^(n+1)+1 ≤ (2^(n+1)-1)*3 by linarith)
      (show 0 ≤ 3^n*B by positivity)
    rw [pow_succ (3:ℝ)]
    linarith

def edgeR (m q : ℝ) := Real.sqrt (m^2+q^2/4)

def radius (s δ : ℝ) (j : ℕ) := 2^j * Real.exp (-(s*δ))

/-- A single family of normalized averages. At fixed dyadic offsets the
Taylor coefficients are common to all offsets. The derivative loss N in
the distribution estimate must be independent of the Taylor order. -/
structure Averages (m : ℝ) (a : ℝ → Space3 → ℂ) where
  avg : ℝ → ℝ → ℝ → ℂ
  expansion : ∀ S : Set ℝ, IsCompact S → ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∀ n : ℕ, ∀ᶠ s in atTop, ∀ q ∈ S, ∃ c : ℕ → ℂ, c 0 = full a s q ∧
      ∀ j ≤ n, ‖sample n c j - avg s q (radius s δ j)‖ ≤
        Real.exp (s*(η-(n+1:ℝ)*δ))
  smeared : ∀ S : Set ℝ, IsCompact S → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∀ᶠ s in atTop, ∀ q ∈ S, ∀ j ≤ n,
      ‖avg s q (radius s δ j)‖ ≤ Real.exp (s*(η+N*δ-edgeR m q))

variable {m : ℝ} {a : ℝ → Space3 → ℂ}

theorem Averages.axis (A : Averages m a) (S : Set ℝ) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ q ∈ S, ‖full a s q‖ ≤ Real.exp (s*(ε-edgeR m q)) := by
  have hη : 0 < ε/4 := by positivity
  obtain ⟨N,hN⟩ := A.smeared S hS _ hη
  let δ := ε/4 / (N+1:ℝ)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : (N+1:ℝ)*δ = ε/4 := mul_div_cancel₀ _ (by positivity)
  have hc : Continuous (edgeR m) := by unfold edgeR; fun_prop
  obtain ⟨R,hR⟩ := (hS.image hc).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (R/δ)
  have hn' := (div_lt_iff hd).mp hn
  filter_upwards [A.expansion S hS _ _ hη hd n, hN δ hd n,
    polynomial (3^n*2) 0 (half_pos hε), eventually_ge_atTop (0:ℝ)] with s ht hs hp hs0
  intro q hq
  obtain ⟨c,hc0,hh⟩ := ht q hq
  have hqR : edgeR m q ≤ R := hR (mem_image_of_mem _ hq)
  let B := Real.exp (s*(ε/2-edgeR m q))
  have hb : ∀ j ≤ n, ‖sample n c j‖ ≤ 2*B := by
    intro j hj
    have h1 : ‖sample n c j - A.avg s q (radius s δ j)‖ ≤ B :=
      (hh j hj).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs0))
    have h2 : ‖A.avg s q (radius s δ j)‖ ≤ B :=
      (hs q hq j hj).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs0))
    rw [two_mul]
    simpa only [sub_add_cancel] using (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [← hc0]
  apply (dyadic_control n c (by dsimp [B]; positivity) hb).trans
  simp only [pow_zero, mul_one] at hp
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hp (show 0 ≤ B from (Real.exp_pos _).le)).trans
  dsimp only [B]
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

open MeasureTheory

/-- Average the Fourier transform over momenta q e₁ + r y. -/
def smooth (a : ℝ → Space3 → ℂ) (φ : Space3 → ℝ) (s q r : ℝ) : ℂ :=
  ∫ y, φ y • (∫ x, oscillate (a s) q x *
    Complex.exp (-Complex.I * r * ↑(y.1*x.1 + y.2.1*x.2.1 + y.2.2*x.2.2)) ∂dx) ∂dx

lemma smooth_zero (φ : Space3 → ℝ) (h : (∫ y, φ y ∂dx) = 1) (s q : ℝ) :
    smooth a φ s q 0 = full a s q := by
  simp only [smooth, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, integral_smul_const, h, one_smul, full]

structure Smearing (m : ℝ) (a : ℝ → Space3 → ℂ) where
  φ : Space3 → ℝ
  regular : ContDiff ℝ ⊤ φ
  support : ∀ y, 1 < ‖y‖ → φ y = 0
  mass : (∫ y, φ y ∂dx) = 1
  taylor : ∀ S : Set ℝ, IsCompact S → ∀ n : ℕ, ∃ (C : ℝ) (P : ℕ), 0 ≤ C ∧
    ∀ᶠ s in atTop, ∀ q ∈ S, ∃ c : ℕ → ℂ, c 0 = full a s q ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖(∑ k ∈ Finset.range (n+1), c k * (r:ℂ)^k) - smooth a φ s q r‖ ≤ C*s^P*r^(n+1)
  distribution : ∀ S : Set ℝ, IsCompact S → ∀ η : ℝ, 0 < η →
    ∃ (N P : ℕ) (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧
    ∀ᶠ s in atTop, ∀ q ∈ S, ∀ r : ℝ, 0 < r → r ≤ ρ →
      r^N * ‖smooth a φ s q r‖ ≤ C*s^P * Real.exp (s*(η-edgeR m q))

lemma radii_small {δ ρ : ℝ} (hd : 0 < δ) (hr : 0 < ρ) (n : ℕ) :
    ∀ᶠ s in atTop, ∀ j ≤ n, 0 < radius s δ j ∧ radius s δ j ≤ ρ := by
  have ht : Tendsto (fun s : ℝ => s*δ) atTop atTop := Tendsto.atTop_mul_const hd tendsto_id
  have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul ((2:ℝ)^n)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hr)] with s hs j hj
  unfold radius
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right (pow_le_pow_right (by norm_num) hj)
    (Real.exp_pos _).le).trans (le_of_lt hs)⟩

def Smearing.toAverages (T : Smearing m a) : Averages m a where
  avg := smooth a T.φ
  expansion := by
    intro S hS η δ hη hd n
    obtain ⟨C,P,hC,ht⟩ := T.taylor S hS n
    filter_upwards [ht, radii_small hd zero_lt_one n, eventually_ge_atTop (0:ℝ),
      polynomial (C*((2:ℝ)^n)^(n+1)) P hη] with s hs hr hs0 hp
    intro q hq
    obtain ⟨c,h0,hc⟩ := hs q hq
    refine ⟨fun k => c k * (Real.exp (-(s*δ)) : ℂ)^k, by simp [h0], ?_⟩
    intro j hj
    have he : sample n (fun k => c k * (Real.exp (-(s*δ)) : ℂ)^k) j =
        ∑ k ∈ Finset.range (n+1), c k * (radius s δ j : ℂ)^k := by
      unfold sample radius
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      rw [mul_pow]
      ring
    rw [he]
    apply (hc _ (hr j hj).1 (hr j hj).2).trans
    rw [radius, mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
    have hle : C*s^P*((2:ℝ)^j)^(n+1) ≤ Real.exp (s*η) := by
      apply le_trans _ hp
      rw [mul_right_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left (by positivity) (pow_le_pow_right (by norm_num) hj) _) hC)
        (by positivity)
    apply (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    push_cast
    ring
  smeared := by
    intro S hS η hη
    obtain ⟨N,P,C,ρ,_,hρ,ht⟩ := T.distribution S hS _ (half_pos hη)
    refine ⟨N, ?_⟩
    intro δ hd n
    filter_upwards [ht, radii_small hd hρ n, polynomial C P (half_pos hη)] with s hs hr hp
    intro q hq j hj
    have h := hs q hq _ (hr j hj).1 (hr j hj).2
    have hl : Real.exp (N * (-(s*δ))) ≤ radius s δ j ^ N := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left (by positivity)
      exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow_of_one_le (by norm_num) j)
    apply le_of_mul_le_mul_left _ (Real.exp_pos (↑N * (-(s*δ))))
    apply ((mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans h).trans
    apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
    rw [← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

theorem Smearing.window (T : Smearing m a) : WindowBound m a := by
  intro S hS η hη
  refine ⟨1,0,zero_le_one,?_⟩
  filter_upwards [T.toAverages.axis S hS η hη, eventually_ge_atTop (0:ℝ)] with s hs hs0
  intro q hq d hd
  have hn : 0 ≤ edgeR m q := Real.sqrt_nonneg _
  have he : edgeR m q ^ 2 = m^2 + q^2/4 := Real.sq_sqrt (by positivity)
  have hl := hd (q/2) (-(q/2)) _ _ hn hn (by linarith) (by linarith)
    (by rw [show q-(q/2 - -(q/2)) = 0 by ring, abs_zero]; exact hη.le)
  rw [pow_zero, one_mul, one_mul]
  exact (hs q hq).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs0))

namespace Operator
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem smearing_gap [Nontrivial E] {D : ℝ} (hm : 0 ≤ m) (hd : 0 < D)
    (words : ∀ δ : ℝ, 0 < δ → ∃ (b : ℝ) (a : ℝ → C(Space3,ℂ)),
      b < m + δ ∧ Nonempty (Reflected E D a) ∧
      Nonempty (WardData b (fun s => full (fun t => ⇑(a t)) s 0)) ∧
      Nonempty (Smearing m (fun t => ⇑(a t)))) :
    D/2 ≤ m := by
  apply ward_gap (E := E) hm hd
  intro δ hδ
  obtain ⟨b,a,hb,hr,hw,⟨T⟩⟩ := words δ hδ
  exact ⟨b,a,hb,hr,hw,T.window⟩

end Operator
#print axioms smooth_zero
#print axioms cancel_top
#print axioms dyadic_control
#print axioms Averages.axis
#print axioms radii_small
#print axioms Smearing.toAverages
#print axioms Smearing.window
#print axioms Operator.smearing_gap
end
end SpinGap
