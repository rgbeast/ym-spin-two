import Vacuum

/-! Compact spatial growth by scaling a single Schwartz extension.
All support comparisons are local. The extension at unit damping is
evaluated at (s-4) p and x/(s-4). -/
namespace SpinGap.Local
noncomputable section
open Set Filter Topology Metric Components Exchange Pairing Waves

def scale (r : ℝ) := r • (ContinuousLinearMap.id ℝ Momenta)

lemma scale_val (r : ℝ) (z : Momenta) : scale r z = r • z := rfl

variable {r m L : ℝ}

lemma dilate_est (f : Tests) (hr : 1 ≤ r) (k j : ℕ) (z : Momenta) :
    ‖z‖^k * ‖iteratedFDeriv ℝ j (⇑f ∘ scale r) z‖ ≤ sn k j f * r^j := by
  have hp : 0 ≤ r := zero_le_one.trans hr
  have hz : ‖z‖ ≤ ‖scale r z‖ := by
    rw [scale_val,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact le_mul_of_one_le_left (norm_nonneg _) hr
  rw [(scale r).iteratedFDeriv_comp_right (f := ⇑f) f.smooth' z le_top]
  apply (mul_le_mul (pow_le_pow_left (norm_nonneg _) hz k)
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)
    (by positivity)).trans
  rw [← mul_assoc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have h : ‖scale r‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_bound _ hp
    intro p
    rw [scale_val,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_mul (SchwartzMap.le_seminorm ℂ k j f (scale r z))
    (pow_le_pow_left (norm_nonneg _) h j) (by positivity) (apply_nonneg _ _)

def dilate (f : Tests) (hr : 1 ≤ r) : Tests where
  toFun := ⇑f ∘ scale r
  smooth' := f.smooth'.comp (scale r).contDiff
  decay' := fun k j => ⟨_,dilate_est f hr k j⟩

lemma scale_shell {p : Momenta} (hp : p ∈ shell m) (hr : 1 ≤ r) :
    scale r p ∈ shell 0 := by
  have h : 0 ≤ r := zero_le_one.trans hr
  simp only [scale_val,shell,mem_setOf_eq,Prod.smul_fst,Prod.smul_snd, norm_smul,
    Real.norm_eq_abs,abs_of_nonneg h,smul_eq_mul,mul_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_add]
  exact ⟨mul_le_mul_of_nonneg_left hp.1 h, mul_le_mul_of_nonneg_left hp.2.1 h,
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg m)).trans hp.2.2.1) (sq_nonneg _),
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sq_nonneg m)).trans hp.2.2.2) (sq_nonneg _)⟩

lemma scale_plane (hr : 1 ≤ r) (x : Space3) (z : Momenta) :
    plane 5 (r⁻¹ • x) (scale r z) = plane (r+4) x z := by
  have h : r ≠ 0 := by linarith
  have hp : dot (Profile.momentum (scale r z)) (r⁻¹ • x) = dot (Profile.momentum z) x := by
    rw [scale_val,map_smul]
    simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    ring
  rw [plane,plane,hp]
  congr 2
  simp only [meanE,scale_val,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def seed := family (base 0 (le_refl (5:ℝ)))

lemma model {p : Momenta} (hp : p ∈ shell m) (hr : 1 ≤ r) (x : Space3) :
    ⇑(dilate (seed.F (r⁻¹ • x)) hr) =ᶠ[𝓝 p] plane (r+4) x := by
  have h := ((scale r).continuous.tendsto p).eventually
    (family_near 0 (le_refl 5) (scale_shell hp hr))
  filter_upwards [h] with z hz
  change seed.F (r⁻¹ • x) (scale r z) = _
  exact (hz (r⁻¹ • x)).trans (scale_plane hr x z)

lemma action (W : Tempered) (hL : 0 ≤ L) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ r : ℝ, ∀ hr : 1 ≤ r, ∀ x : Space3, ‖x‖ ≤ L →
      ‖W (dilate (seed.F (r⁻¹ • x)) hr)‖ ≤ C*r^N := by
  obtain ⟨K,C,hC,h⟩ := finite_order W
  choose B n hb hg using seed.growth
  let M := fun i : ℕ × ℕ => B i.1 i.2 * (1 + L^(n i.1 i.2))
  have hm (i : ℕ × ℕ) : 0 ≤ M i := mul_nonneg (hb _ _) (by positivity)
  let U := ∑ i ∈ Finset.Iic (K,K), M i
  have hu : 0 ≤ U := Finset.sum_nonneg (fun i _ => hm i)
  refine ⟨C*U,K,mul_nonneg hC hu,?_⟩
  intro r hr x hx
  have h0 : 0 ≤ r := zero_le_one.trans hr
  rw [mul_assoc]
  apply h _ _ (by positivity)
  intro k hk j hj z
  apply (dilate_est (seed.F (r⁻¹ • x)) hr k j z).trans
  have hy : ‖r⁻¹ • x‖ ≤ L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h0)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one hr)).trans hx
  have hB : sn k j (seed.F (r⁻¹ • x)) ≤ M (k,j) := by
    apply (hg _ _ _).trans
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (pow_le_pow_left (norm_nonneg _) hy _) _) (hb _ _)
  have hU : M (k,j) ≤ U := Finset.single_le_sum (f := M) (fun i _ => hm i)
    (Finset.mem_Iic.mpr (show (k,j) ≤ (K,K) from ⟨hk,hj⟩))
  exact mul_le_mul (hB.trans hU) (pow_le_pow_right hr hj) (by positivity) hu

theorem spatial_growth {S : Spectrum.Sector m} {a : ℝ → C(Space3,ℂ)} (T : Intervals.Data S a)
    (hm : 0 ≤ m) (hL : 0 ≤ L) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ x : Space3, ‖x‖ ≤ L → ‖a s x‖ ≤ C*s^N := by
  obtain ⟨V⟩ := (T.toReduction hm).components hm
  let W := combined V.U
  obtain ⟨C,N,hC,h⟩ := action W hL
  refine ⟨C,N,hC,?_⟩
  filter_upwards [V.components,eventually_ge_atTop (5:ℝ)] with s hv hs x hx
  obtain ⟨v,hr,ha⟩ := hv x
  let f := dilate (seed.F ((s-4)⁻¹ • x)) (by linarith : 1 ≤ s-4)
  have he : W f = a s x := by
    rw [ha]
    apply combine_action V.supported x hr
    intro p hp
    simpa only [sub_add_cancel] using model hp (by linarith : 1 ≤ s-4) x
  rw [← he]
  exact (h (s-4) (by linarith) x hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left (by linarith) (by linarith) N) hC)
end
end SpinGap.Local
#print axioms SpinGap.Local.model
#print axioms SpinGap.Local.action
#print axioms SpinGap.Local.spatial_growth
