import MindFormal.Run.CountableContinuationRepair.SharpPath
import MindFormal.Tools.Corridor

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def rowDisplacement (G : SharpPath N n T Λ)
    (row : J → CoordinateIndex (Fin N) n T Λ) (t : ℝ) : J → ℝ :=
  fun j ↦ G.state t (row j)-G.state 0 (row j)

/-- Gronwall for a finite selection of the original nonreflecting rows.
No new regulator, cap, restart or changed driver is introduced. -/
theorem finite_rows_bound (G : SharpPath N n T Λ)
    (row : J → CoordinateIndex (Fin N) n T Λ)
    (noFloor : ∀ j, mindFloor (row j) = false)
    {H L F b : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L) (hF : 0 ≤ F) (hb : 0 ≤ b)
    (noise : ∀ t ∈ Icc 0 H, ∀ j, |G.driver t.toNNReal (row j)| ≤ b)
    (writer : ∀ t ∈ Icc 0 H, ∀ j,
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (row j)| ≤
        L * ‖rowDisplacement G row t‖ + F) :
    ∀ t ∈ Icc 0 H, ∀ j, |G.state t (row j)-G.state 0 (row j)| ≤
      (H*F+b)*Real.exp (L*t) := by
  let E : ℝ → ℝ := fun s ↦ ‖rowDisplacement G row s‖
  have hc : Continuous E := (continuous_pi fun j ↦
    ((continuous_apply (row j)).comp G.state.continuous).sub continuous_const).norm
  have hineq (s : ℝ) (hs : s ∈ Icc 0 H) :
      E s ≤ H*F+b+L*∫ v in (0:ℝ)..s,E v := by
    have hEi := hc.intervalIntegrable (μ := volume) 0 s
    have hEi0 : 0 ≤ ∫ v in (0:ℝ)..s,E v :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ H*F+b+L*∫ v in (0:ℝ)..s,E v)).mpr
    intro j
    rw [Real.norm_eq_abs]
    have hinc := G.increment (row j) (noFloor j) le_rfl hs.1
    simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at hinc
    have him := intervalIntegral.integral_mono_on hs.1
      (G.drift_integrable (row j) le_rfl hs.1).abs
      ((hEi.const_mul L).add intervalIntegrable_const)
      (fun v hv ↦ writer v ⟨hv.1,hv.2.trans hs.2⟩ j)
    rw [intervalIntegral.integral_add (hEi.const_mul L) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at him
    have hia := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun v ↦ assembledDrift G.data (G.input v) (G.pulse v) (G.state v) (row j)) hs.1
    change |G.state s (row j)-G.state 0 (row j)| ≤ _
    rw [hinc]
    have hab := abs_add_le (∫ v in (0:ℝ)..s,
      assembledDrift G.data (G.input v) (G.pulse v) (G.state v) (row j))
      (G.driver s.toNNReal (row j))
    simp only [sub_zero,smul_eq_mul] at him
    nlinarith [noise s hs j,mul_le_mul_of_nonneg_right hs.2 hF]
  have hg := pathwise_integral_gronwall (by positivity : 0 ≤ H*F+b) hL E hc
    (fun _ _ ↦ norm_nonneg _) hineq
  intro t ht j
  have hp : |G.state t (row j)-G.state 0 (row j)| ≤ E t := by
    simpa only [rowDisplacement,Real.norm_eq_abs] using
      norm_le_pi_norm (rowDisplacement G row t) j
  exact hp.trans (hg t ht)

end
end MindFormal.A695GamesRoles
