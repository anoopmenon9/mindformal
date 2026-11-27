import MindFormal.Tools.A617Judgment.SupportSaturation
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rectified_training_target_error {σ g ε L U v0 ep : ℝ}
    (hσ : 0 < σ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (hv : 0 ≤ v0) (hep : 0 ≤ ep) (hclear : v0 < U * ε)
    (u s r : I → ℝ) (hu : 0 ≤ u) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ L)
    (hr : ∀ i, |r i| ≤ v0) (e : I) (hue : u e = U)
    (hother : (∑ j ∈ Finset.univ.erase e, u j) * (ε + L) ≤ ep) (i : I) :
    |max (max (u i*(ε+s i)+r i) 0 /
      (σ+∑ j,max (u j*(ε+s j)+r j) 0)-g) 0-
      (if i=e then 1-g else 0)| ≤
      (σ+(Fintype.card I)*v0+ep)/(U*ε-v0) := by
  let z := fun j ↦ max (u j*(ε+s j)+r j) 0
  have hz j : z j ≤ u j*(ε+L)+v0 := by
    apply max_le
    · have ht := mul_le_mul_of_nonneg_left (add_le_add_left (hs j).2 ε) (hu j)
      linarith [(abs_le.mp (hr j)).2]
    · exact add_nonneg (mul_nonneg (hu j) (add_nonneg hε hL)) hv
  have he : U*ε-v0 ≤ z e := by
    have hU : 0 ≤ U := hue ▸ hu e
    have ht : U*ε ≤ U*(ε+s e) := mul_le_mul_of_nonneg_left (by linarith [(hs e).1]) hU
    have hraw := le_max_left (u e*(ε+s e)+r e) 0
    rw [hue] at hraw
    change U*ε-v0 ≤ max (u e*(ε+s e)+r e) 0
    rw [hue]
    linarith [(abs_le.mp (hr e)).1]
  have ho : ∑ j ∈ Finset.univ.erase e,z j ≤ (Fintype.card I)*v0+ep := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase e,(u j*(ε+L)+v0) := Finset.sum_le_sum fun j _ ↦ hz j
      _ = (∑ j ∈ Finset.univ.erase e,u j)*(ε+L)+
          ((Finset.univ.erase e).card : ℝ)*v0 := by
        simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul]
      _ ≤ ep+(Fintype.card I)*v0 := add_le_add hother
        (mul_le_mul_of_nonneg_right (by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset e Finset.univ))) hv)
      _ = _ := add_comm _ _
  simpa only [z,add_assoc] using saturation_error hσ hg hg1 (by linarith) (by positivity) z
    (fun j ↦ le_max_right _ _) e he ho i

end
end MindFormal.A617Judgment.SupportLearning
