import MindFormal.Tools.ScalarExit.Threshold
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set

/-- OC1.9's first exact normalized moment formula. -/
theorem log_ratio_derivative_d (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun q ↦ Real.log (mass K q L/mass K (-q) L))
      (2*K*(mean 1 K d L+mean 1 K (-d) L)) d := by
  have hp := (mass_derivative_d K d L).log (mass_pos K d hL).ne'
  have hm := ((mass_derivative_d K (-d) L).log (mass_pos K (-d) hL).ne').comp d (hasDerivAt_neg d)
  convert hp.sub hm using 1
  · funext q
    exact Real.log_div (mass_pos K q hL).ne' (mass_pos K (-q) hL).ne'
  · dsimp [mean]
    ring

/-- OC1.9's second exact normalized moment formula. -/
theorem log_ratio_derivative_K (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun q ↦ Real.log (mass q d L/mass q (-d) L))
      (mean 2 K d L-mean 2 K (-d) L+2*d*(mean 1 K d L+mean 1 K (-d) L)) K := by
  have hp := (mass_derivative_K K d L).log (mass_pos K d hL).ne'
  have hm := (mass_derivative_K K (-d) L).log (mass_pos K (-d) hL).ne'
  convert hp.sub hm using 1
  · funext q
    exact Real.log_div (mass_pos q d hL).ne' (mass_pos q (-d) hL).ne'
  · dsimp [mean]
    ring

/-- Normalization gives the printed endpoint formula in OC1.10. -/
theorem endpoint_derivative_normalized (K d : ℝ) {L : ℝ} (hL : 0 < L) :
    deriv (accuracy K d) L = accuracy K d L*(1-accuracy K d L)*
      (Real.exp (K*(L^2+2*d*L))/mass K d L-
        Real.exp (K*(L^2-2*d*L))/mass K (-d) L) := by
  rw [(accuracy_derivative_L K d hL).deriv]
  unfold accuracy
  have hp := (mass_pos K d hL).ne'
  have hm := (mass_pos K (-d) hL).ne'
  have hs := (add_pos (mass_pos K d hL) (mass_pos K (-d) hL)).ne'
  field_simp
  ring

/-- The matched-family comparison follows from the computed scale ratio. -/
theorem matched_advantage_gap {K L d₁ d₂ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hd : d₁ < d₂) (q : ℝ) :
    accuracy K d₁ L < accuracy K d₂ L ∧ q-accuracy K d₂ L < q-accuracy K d₁ L := by
  have h := accuracy_strictMono hK hL hd
  exact ⟨h,by linarith⟩

end
end MindFormal.ScalarExit
