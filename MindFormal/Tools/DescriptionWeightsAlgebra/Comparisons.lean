import MindFormal.Tools.DescriptionWeightsAlgebra.Core
set_option linter.style.header false

namespace MindFormal.DescriptionWeightsAlgebra
noncomputable section

theorem small_probability {χ g P₀ Δs z₀ Δi p d K Pmax : ℝ}
    (hχ : 0 < χ) (hg : 0 ≤ g) (hpool : 0 < P₀ + Δs)
    (hcal : z₀ = P₀ * (g + χ * p))
    (hK : 0 < K) (hcut : g * K < d)
    (hdi : d ≤ Δi) (hds : Δs ≤ K) (hp : 0 < p)
    (hprange : p < (d / K - g) / χ) (hmax : P₀ + Δs ≤ Pmax) :
    0 < d - (g + χ * p) * K ∧
    (d - (g + χ * p) * K) / (χ * Pmax) ≤
      read χ g (z₀ + Δi) (P₀ + Δs) - p ∧
    p < read χ g (z₀ + Δi) (P₀ + Δs) := by
  have hbound : 0 < (d / K - g) / χ := div_pos (by
    rw [sub_pos, lt_div_iff₀ hK]
    exact hcut) hχ
  have hpK : (g + χ * p) * K < d := by
    have h := (lt_div_iff₀ hχ).mp hprange
    have h' : g + χ * p < d / K := by nlinarith
    exact (lt_div_iff₀ hK).mp h'
  have hr : d - (g + χ * p) * K ≤ Δi - (g + χ * p) * Δs := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ g + χ * p) (sub_nonneg.mpr hds)]
  have hgt := ((residual_tests (Δi := Δi) hχ hpool hcal).1 hp).1.mpr (by linarith)
  have ha : 0 ≤ (z₀ + Δi) / (P₀ + Δs) - g := by
    have h := (read_gt hχ hpool hp.le).mp hgt
    have h' : g * (P₀ + Δs) < z₀ + Δi := by
      nlinarith [mul_pos (mul_pos hχ hp) hpool]
    exact sub_nonneg.mpr ((le_div_iff₀ hpool).mpr h'.le)
  have hden : 0 < χ * (P₀ + Δs) := mul_pos hχ hpool
  have hdenmax : χ * (P₀ + Δs) ≤ χ * Pmax := mul_le_mul_of_nonneg_left hmax hχ.le
  have hmargin := div_le_div_of_nonneg_left (by linarith : 0 ≤ d - (g + χ * p) * K)
    hden hdenmax
  rw [active_residual hχ.ne' hpool.ne' hcal ha]
  exact ⟨by linarith [hbound], hmargin.trans (div_le_div_of_nonneg_right hr hden.le), hgt⟩

theorem own_only {χ g P₀ z₀ d p : ℝ} (hχ : 0 < χ)
    (hP : 0 < P₀) (hd : 0 < d) (hcal : z₀ = P₀ * (g + χ * p))
    (hp : 0 ≤ p) (hshare : g + χ * p < 1) :
    p < read χ g (z₀ + d) (P₀ + d) := by
  rw [read_gt hχ (by positivity) hp, hcal]
  nlinarith [mul_pos hd (sub_pos.mpr hshare)]

theorem removed_load {χ g z P K : ℝ} (hχ : 0 < χ) (hg : 0 ≤ g)
    (hz : 0 ≤ z) (hP : 0 < P) (hK : 0 < K) :
    read χ g z (P + K) ≤ read χ g z P ∧
    (read χ g z (P + K) < read χ g z P ↔ g < z / P) ∧
    (z / (P + K) ≤ g → z / P ≤ g →
      read χ g z (P + K) = 0 ∧ read χ g z P = 0) := by
  have hPK : 0 < P + K := by linarith
  have hs : z / (P + K) ≤ z / P :=
    div_le_div_of_nonneg_left hz hP (by linarith)
  have hm : read χ g z (P + K) ≤ read χ g z P := by
    exact div_le_div_of_nonneg_right (max_le_max (sub_le_sub_right hs g) le_rfl) hχ.le
  refine ⟨hm, ?_, ?_⟩
  · constructor
    · intro h
      have hpos := lt_of_le_of_lt (read_nonneg (g := g) (z := z) (P := P + K) hχ) h
      have h := (read_gt hχ hP le_rfl).mp hpos
      exact (lt_div_iff₀ hP).mpr (by simpa [mul_comm] using h)
    · intro ha
      have hzpos : 0 < z := by
        have h := (lt_div_iff₀ hP).mp ha
        nlinarith
      have hstrict : z / (P + K) < z / P :=
        div_lt_div_of_pos_left hzpos hP (by linarith)
      unfold read
      apply (div_lt_div_iff_of_pos_right hχ).mpr
      rw [max_eq_left (by linarith : 0 ≤ z / P - g)]
      exact max_lt (by linarith) (by linarith)
  · intro ha hb
    exact ⟨(read_zero hχ hPK).mpr ((div_le_iff₀ hPK).mp ha),
      (read_zero hχ hP).mpr ((div_le_iff₀ hP).mp hb)⟩

theorem matched_gain {χ g z P K : ℝ} (hχ : 0 < χ) (hP : 0 < P)
    (hK : 0 < K) (hz : 0 < z)
    (ha : 0 ≤ z / P - g) (hb : 0 ≤ z / (P + K) - g) :
    read χ g z P - read χ g z (P + K) = z * K / (χ * P * (P + K)) ∧
      0 < read χ g z P - read χ g z (P + K) := by
  have he : read χ g z P - read χ g z (P + K) =
      z * K / (χ * P * (P + K)) := by
    rw [read_active ha, read_active hb]
    field_simp
    ring
  exact ⟨he, by rw [he]; positivity⟩

theorem reversal {χ g z P dz dP : ℝ} (hχ : 0 < χ) (hP : 0 < P)
    (hP' : 0 < P + dP) (ha : 0 ≤ z / P - g)
    (hb : 0 ≤ (z + dz) / (P + dP) - g) :
    read χ g (z + dz) (P + dP) < read χ g z P ↔ P * dz < z * dP := by
  rw [← sub_neg, field_difference hχ.ne' hP.ne' hP'.ne' ha hb]
  rw [div_lt_iff₀ (mul_pos (mul_pos hχ hP) hP')]
  simp only [zero_mul, sub_neg]

theorem fixed_premium {S : Type*} (F : S → ℝ) (a b : S) (δ γ : ℝ)
    (hδ : δ ≠ 0) (hF : F a ≠ F b) : ¬(γ = δ * F a ∧ γ = δ * F b) := by
  rintro ⟨ha, hb⟩
  apply hF
  exact (mul_left_cancel₀ hδ) (ha.symm.trans hb)

end
end MindFormal.DescriptionWeightsAlgebra
