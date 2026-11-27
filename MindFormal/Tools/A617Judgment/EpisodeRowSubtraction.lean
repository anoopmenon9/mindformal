import MindFormal.Tools.A617Judgment.EpisodeRowComparison
set_option linter.style.header false

/-! Exact subtraction of an actual row and its averaged ODE. Innovations
remain cumulative path terms; no mean-zero assertion is used. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem row_subtraction_algebra (f F fbar w v : I → ℝ)
    (M A Mbar : Matrix I I ℝ) :
    (f - M *ᵥ w) - (fbar - Mbar *ᵥ v) =
      (f - F - (M-A) *ᵥ v) + (F-fbar) - (A-Mbar) *ᵥ v - M *ᵥ (w-v) := by
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.mulVec_sub]
  abel

theorem row_subtraction_integral {T m : ℝ}
    (w v n f F : ℝ → I → ℝ) (fbar : I → ℝ)
    (M A : ℝ → Matrix I I ℝ) (Mbar : Matrix I I ℝ)
    (hw : w T = m • (∫ s in 0..T, f s - M s *ᵥ w s) + n T)
    (hv : v T = m • (∫ s in 0..T, fbar - Mbar *ᵥ v s))
    (hiw : IntervalIntegrable (fun s ↦ f s - M s *ᵥ w s) volume 0 T)
    (hiv : IntervalIntegrable (fun s ↦ fbar - Mbar *ᵥ v s) volume 0 T)
    (hid : IntervalIntegrable (fun s ↦ f s - F s - (M s - A s) *ᵥ v s) volume 0 T)
    (hic : IntervalIntegrable (fun s ↦ F s - fbar) volume 0 T)
    (hia : IntervalIntegrable (fun s ↦ (A s - Mbar) *ᵥ v s) volume 0 T)
    (hie : IntervalIntegrable (fun s ↦ M s *ᵥ (w s - v s)) volume 0 T) :
    w T - v T =
      (m • (∫ s in 0..T, f s - F s-(M s - A s) *ᵥ v s) +
        m • (∫ s in 0..T, F s - fbar) -
        m • (∫ s in 0..T, (A s - Mbar) *ᵥ v s) + n T) -
          m • (∫ s in 0..T, M s *ᵥ (w s - v s)) := by
  have hdecomp : (∫ s in 0..T, (f s-M s *ᵥ w s)-(fbar-Mbar *ᵥ v s)) =
      (∫ s in 0..T, f s - F s-(M s - A s) *ᵥ v s) +
        (∫ s in 0..T, F s - fbar) -
        (∫ s in 0..T, (A s - Mbar) *ᵥ v s) -
        ∫ s in 0..T, M s *ᵥ (w s - v s) := by
    calc
      _ = ∫ s in 0..T, (f s - F s-(M s - A s) *ᵥ v s) +
          (F s - fbar) - (A s - Mbar) *ᵥ v s - M s *ᵥ (w s - v s) :=
        intervalIntegral.integral_congr fun s _ ↦
          row_subtraction_algebra (f s) (F s) fbar (w s) (v s) (M s) (A s) Mbar
      _ = _ := by
        rw [intervalIntegral.integral_sub ((hid.add hic).sub hia) hie,
          intervalIntegral.integral_sub (hid.add hic) hia,
          intervalIntegral.integral_add hid hic]
  rw [intervalIntegral.integral_sub hiw hiv] at hdecomp
  rw [hw,hv]
  rw [show m • (∫ s in 0..T, f s-M s *ᵥ w s) + n T -
      m • (∫ s in 0..T, fbar-Mbar *ᵥ v s) =
    m • ((∫ s in 0..T, f s-M s *ᵥ w s) -
      ∫ s in 0..T, fbar-Mbar *ᵥ v s) + n T by module]
  rw [hdecomp]
  module

end
end MindFormal.A617Judgment
