import MindFormal.Tools.A617Judgment.EpisodeCalibrationScale
set_option linter.style.header false
namespace MindFormal.A617Judgment.Episodes
noncomputable section
variable {N : ℕ}

theorem multi_share_error {σ g M S c k b : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (hS : 0 ≤ S) (hSN : S ≤ N * M) (hc : 0 ≤ c) (hcM : c ≤ M)
    (hb : 1 ≤ b) (hk : 0 ≤ k) (hkmax : k ≤ 1 / b) (hkg : 1 / b - g ≤ k) :
    |c*k/(b*σ+k*S)-c/(b^2*σ)| ≤ M*g/σ+N*M^2/σ^2 := by
  let P := b*σ+k*S
  have hb0 : 0 < b := by linarith
  have hbs : 0 < b*σ := mul_pos hb0 hσ
  have hP : 0 < P := by dsimp [P]; positivity
  have hPb : b*σ ≤ P := by dsimp [P]; nlinarith [mul_nonneg hk hS]
  have hPσ : σ ≤ P := (le_mul_of_one_le_left hσ.le hb).trans hPb
  have hk1 : k ≤ 1 := hkmax.trans ((div_le_one hb0).mpr hb)
  have htop : c*k/P ≤ c/(b^2*σ) := by
    calc
      _ ≤ c*k/(b*σ) := div_le_div_of_nonneg_left (mul_nonneg hc hk) hbs hPb
      _ ≤ c*(1/b)/(b*σ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkmax hc) hbs.le
      _ = _ := by field_simp
  have hfirst : c/(b^2*σ)-c*k/(b*σ) ≤ M*g/σ := by
    calc
      _ = c*(1/b-k)/(b*σ) := by field_simp
      _ ≤ c*g/(b*σ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : 1/b-k ≤ g) hc) hbs.le
      _ ≤ M*g/(b*σ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcM hg) hbs.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hM hg) hσ
        (le_mul_of_one_le_left hσ.le hb)
  have ha : c*k/(b*σ) ≤ M/σ := by
    calc
      _ ≤ c/(b*σ) := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hc hk1) hbs.le
      _ ≤ M/(b*σ) := div_le_div_of_nonneg_right hcM hbs.le
      _ ≤ _ := div_le_div_of_nonneg_left hM hσ (le_mul_of_one_le_left hσ.le hb)
  have hb' : (P-b*σ)/P ≤ S/σ := by
    calc
      _ ≤ S/P := div_le_div_of_nonneg_right (by dsimp [P]; nlinarith) hP.le
      _ ≤ _ := div_le_div_of_nonneg_left hS hσ hPσ
  have hsecond : c*k/(b*σ)-c*k/P ≤ N*M^2/σ^2 := by
    calc
      _ = (c*k/(b*σ))*((P-b*σ)/P) := by field_simp
      _ ≤ (M/σ)*(S/σ) := mul_le_mul ha hb'
        (div_nonneg (sub_nonneg.mpr hPb) hP.le) (div_nonneg hM hσ.le)
      _ ≤ (M/σ)*((N*M)/σ) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hSN hσ.le) (div_nonneg hM hσ.le)
      _ = _ := by ring
  change |c*k/P-c/(b^2*σ)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr htop)]
  linarith

end
end MindFormal.A617Judgment.Episodes
