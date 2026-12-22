import Helicity

/-! A finite set of spatial rotations of the 012 component detects the
entire timelike spin-two sector, even away from the rest frame. -/
namespace SpinGap.Polarization
open Flux
noncomputable section
variable {p : Momentum} {t : Tensor}

lemma contract_metric (p : Momentum) (i : Ix) :
    (∑ a, (↑(sign a) * ↑(p a) : ℂ) * ↑(metric a i)) = ↑(p i) := by
  fin_cases i <;> simp [metric,sign,Fin.sum_univ_four]

lemma contract_self (p : Momentum) :
    (∑ a, (↑(sign a) * ↑(p a) : ℂ) * ↑(p a)) = ↑(mass2 p) := by
  simp [mass2,mul_assoc,← pow_two]

lemma contract_right (h : Physical p t) (i j : Ix) :
    (∑ a, (↑(sign a) * ↑(p a) : ℂ) * curl p t i j a) = 0 := by
  have he : (∑ a, (↑(sign a) * ↑(p a) : ℂ) * curl p t i j a) =
      ↑(p i) * trans p t j - ↑(p j) * trans p t i -
        ((∑ a, (↑(sign a) * ↑(p a) : ℂ) * ↑(metric a j)) * ↑(p i) -
        (∑ a, (↑(sign a) * ↑(p a) : ℂ) * ↑(metric a i)) * ↑(p j)) * trace t / 3 := by
    simp only [trans,Finset.mul_sum,Finset.sum_mul,Finset.sum_div,
      ← Finset.sum_sub_distrib,sub_mul,sub_div]
    apply Finset.sum_congr rfl
    intro a _
    have sym (b : Ix) : metric b a = metric a b := by
      by_cases he : b = a <;> simp [metric,he,Ne.symm]
    rw [curl,h.symmetry j a,h.symmetry i a,sym j,sym i]
    ring
  rw [he,h.conservation,h.conservation,contract_metric,contract_metric]
  ring

lemma contract_left (h : Physical p t) (i j : Ix) :
    3 * (∑ a, (↑(sign a) * ↑(p a) : ℂ) * curl p t a i j) = TT p t i j := by
  have he : (∑ a, (↑(sign a) * ↑(p a) : ℂ) * curl p t a i j) =
      (∑ a, (↑(sign a) * ↑(p a) : ℂ) * ↑(p a)) * t i j - ↑(p i) * trans p t j -
        (↑(metric i j) * (∑ a, (↑(sign a) * ↑(p a) : ℂ) * ↑(p a)) -
        (∑ a, (↑(sign a) * ↑(p a) : ℂ) * ↑(metric a j)) * ↑(p i)) * trace t / 3 := by
    simp only [trans,Finset.mul_sum,Finset.sum_mul,Finset.sum_div,
      ← Finset.sum_sub_distrib,sub_mul,sub_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [curl]
    ring
  rw [he,h.conservation,contract_metric,contract_self,TT,scalar]
  ring

lemma spatial_trace (h : Physical p t) :
    curl p t 0 1 1 + curl p t 0 2 2 + curl p t 0 3 3 = 0 := by
  have ht := h.conservation 0
  simp [trans,Fin.sum_univ_four,sign] at ht
  simp [curl,trace,metric,sign,Fin.sum_univ_four]
  rw [h.symmetry 0 1,h.symmetry 0 2,h.symmetry 0 3]
  linear_combination ht

/-- The image of the 012 component for the orthonormal pair
(eᵢ+eⱼ)/√2, (eᵢ-eⱼ)/√2. -/
def tilted (p : Momentum) (t : Tensor) (i j : Ix) : ℂ :=
  (curl p t 0 i i - curl p t 0 i j + curl p t 0 j i - curl p t 0 j j) / 2

lemma temporal_vanish (h : Physical p t)
    (hoff : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → curl p t 0 i j = 0)
    (hdiag : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → tilted p t i j = 0) :
    ∀ i j, i ≠ 0 → j ≠ 0 → curl p t 0 i j = 0 := by
  have hd (i j : Ix) (hi : i ≠ 0) (hj : j ≠ 0) :
      curl p t 0 i i = curl p t 0 j j := by
    by_cases hij : i = j
    · rw [hij]
    have he := hdiag i j hi hj hij
    rw [tilted,hoff i j hi hj hij,hoff j i hj hi (Ne.symm hij)] at he
    linear_combination 2 * he
  intro i j hi hj
  by_cases hij : i = j
  · subst j
    have he := spatial_trace h
    rw [hd 1 i (by decide) hi,hd 2 i (by decide) hi,hd 3 i (by decide) hi] at he
    linear_combination he / 3
  exact hoff i j hi hj hij

lemma all_vanish (h : Physical p t) (he : p 0 ≠ 0)
    (ht : ∀ i j, i ≠ 0 → j ≠ 0 → curl p t 0 i j = 0) :
    ∀ a b c, curl p t a b c = 0 := by
  have hp : (↑(p 0) : ℂ) ≠ 0 := by exact_mod_cast he
  have hz (i j : Ix) : curl p t 0 i j = 0 := by
    by_cases hi : i = 0
    · simp [hi,curl]
    by_cases hj : j = 0
    · subst j
      have hc := contract_right h 0 i
      simpa [Fin.sum_univ_four,sign,ht i 1 hi (by decide),ht i 2 hi (by decide),
        ht i 3 hi (by decide),hp] using hc
    exact ht i j hi hj
  intro a b c
  apply (mul_eq_zero.mp _).resolve_left hp
  calc
    _ = (↑(p a) : ℂ) * curl p t 0 b c - ↑(p b) * curl p t 0 a c := by
      unfold curl
      ring
    _ = 0 := by rw [hz,hz]; ring

theorem detects (h : Physical p t) (he : p 0 ≠ 0)
    (hoff : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → curl p t 0 i j = 0)
    (hdiag : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → tilted p t i j = 0) : TT p t = 0 := by
  have hc := all_vanish h he (temporal_vanish h hoff hdiag)
  funext i j
  simp [← contract_left h i j,hc]

end
end SpinGap.Polarization

#print axioms SpinGap.Polarization.contract_left
#print axioms SpinGap.Polarization.contract_right
#print axioms SpinGap.Polarization.detects
