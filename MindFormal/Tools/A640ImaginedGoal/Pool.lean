import MindFormal.Tools.A640ImaginedGoal.Functions
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section

theorem own_share_increment {P Z d : ℝ} (hP : 0 < P) (hd : 0 ≤ d) :
    (Z + d) / (P + d) - Z / P = d * (P - Z) / (P * (P + d)) := by
  have hPd : P + d ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem rival_share_increment {P Z d : ℝ} (hP : 0 < P) (hd : 0 ≤ d) :
    Z / (P + d) - Z / P = -d * Z / (P * (P + d)) := by
  have hPd : P + d ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem own_target_mono {P Z d g : ℝ} (hP : 0 < P) (hd : 0 ≤ d) (hZ : Z ≤ P) :
    max (Z / P - g) 0 ≤ max ((Z + d) / (P + d) - g) 0 := by
  have h := own_share_increment (Z := Z) hP hd
  have hp : 0 ≤ d * (P - Z) / (P * (P + d)) := by positivity
  exact max_le_max (by linarith) le_rfl

theorem rival_target_antitone {P Z d g : ℝ} (hP : 0 < P) (hd : 0 ≤ d)
    (hZ : 0 ≤ Z) : max (Z / (P + d) - g) 0 ≤ max (Z / P - g) 0 := by
  have h := rival_share_increment (Z := Z) hP hd
  have hp : -d * Z / (P * (P + d)) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hZ)
      (by positivity)
  exact max_le_max (by linarith) le_rfl

/-- Both II writers are subtracted. The Hebbian term cancels at a
matched physical state; the gain has the same complete III residual. -/
theorem complete_writer_increment (M beta C x W prediction a b : ℝ) :
    (((1 - beta) * C * (b - prediction) + beta * x * (C - W)) * M) -
      (((1 - beta) * C * (a - prediction) + beta * x * (C - W)) * M) =
        M * (1 - beta) * C * (b - a) := by ring

theorem support_iff {Z H g t : ℝ} (hZ : 0 ≤ Z) (hH : 0 < H)
    (ht : 0 < t) :
    t ≤ max (Z / (H + Z) - g) 0 ↔ (g + t) * H ≤ (1 - g - t) * Z := by
  have hp : 0 < H + Z := by linarith
  rw [le_max_iff]
  constructor
  · rintro (h | h)
    · have hh : g + t ≤ Z / (H + Z) := by linarith
      have hh' := (le_div_iff₀ hp).mp hh
      nlinarith
    · linarith
  · intro h
    left
    have hh : (g + t) * (H + Z) ≤ Z := by nlinarith
    have hh' := (le_div_iff₀ hp).mpr hh
    linarith

end
end MindFormal.A640ImaginedGoal
