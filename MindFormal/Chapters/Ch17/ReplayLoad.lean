import MindFormal.Chapters.Ch17.ForecastFilters
import MindFormal.Chapters.Ch18.CommonLoad
set_option linter.style.header false

namespace MindFormal.Replay
noncomputable section
open Set MeasureTheory

def loadGap (V χ ν H d P L : ℝ) : ℝ :=
  V - χ * (1 - Real.exp (-ν * H)) * d / (P + L)

/-- SA2 follows from solving both constant-target activity equations.
Equal entering activities and the common floor cancel. -/
theorem load_solution (V χ ν H P L z g x0 : ℝ) (hν : 0 < ν) :
    V + χ * (expConv ν x0 (fun _ ↦ z / (P + L) - g) H -
      expConv ν x0 (fun _ ↦ (z + 1) / (P + L) - g) H) =
        loadGap V χ ν H 1 P L := by
  have he (c : ℝ) : expConv ν x0 (fun _ ↦ c) H =
      Real.exp (-ν * H) * x0 + c * (1 - Real.exp (-ν * H)) := by
    rw [expConv_eq, intervalIntegral.integral_mul_const]
    linear_combination c * expKernel_integral hν H
  rw [he, he]
  unfold loadGap
  ring

theorem load_solution_gap (V χ ν H P L z d g x0 : ℝ) (hν : 0 < ν) :
    V + χ * (expConv ν x0 (fun _ ↦ z / (P + L) - g) H -
      expConv ν x0 (fun _ ↦ (z + d) / (P + L) - g) H) =
        loadGap V χ ν H d P L := by
  have he (c : ℝ) : expConv ν x0 (fun _ ↦ c) H =
      Real.exp (-ν * H) * x0 + c * (1 - Real.exp (-ν * H)) := by
    rw [expConv_eq, intervalIntegral.integral_mul_const]
    linear_combination c * expKernel_integral hν H
  rw [he, he]
  unfold loadGap
  ring

theorem load_boundary {V χ ν H d P L : ℝ} (hV : 0 < V) (hpool : 0 < P + L) :
    (0 < loadGap V χ ν H d P L ↔
      χ * (1 - Real.exp (-ν * H)) * d / V - P < L) := by
  rw [loadGap, sub_pos, div_lt_iff₀ hpool,
    sub_lt_iff_lt_add, div_lt_iff₀ hV]
  constructor <;> intro h <;> nlinarith

theorem load_increases {V χ ν H d P L₀ L₁ : ℝ}
    (hχ : 0 < χ) (hν : 0 < ν) (hH : 0 < H) (hd : 0 < d)
    (hp : 0 < P + L₀) (hL : L₀ < L₁) :
    loadGap V χ ν H d P L₀ < loadGap V χ ν H d P L₁ := by
  have hn : 0 < χ * (1 - Real.exp (-ν * H)) * d :=
    mul_pos (mul_pos hχ (LoadRegions.rise_bounds hν hH).1) hd
  have hh := div_lt_div_of_pos_left hn hp (by linarith : P + L₀ < P + L₁)
  unfold loadGap
  linarith

theorem load_reverse (V χ ν H d P L : ℝ) :
    loadGap (-V) χ ν H (-d) P L = -loadGap V χ ν H d P L := by
  unfold loadGap
  ring

theorem load_comparison {V χ ν H P L : ℝ} (hν : 0 < ν) (hV : 0 < V)
    (hpool : 0 < P + L) (z d g x0 : ℝ) :
    (V + χ * (expConv ν x0 (fun _ ↦ z / (P + L) - g) H -
      expConv ν x0 (fun _ ↦ (z + d) / (P + L) - g) H) = loadGap V χ ν H d P L) ∧
    (0 < loadGap V χ ν H d P L ↔
      χ * (1 - Real.exp (-ν * H)) * d / V - P < L) ∧
    (∀ L', L < L' → 0 < χ → 0 < H → 0 < d →
      loadGap V χ ν H d P L < loadGap V χ ν H d P L') ∧
    loadGap (-V) χ ν H (-d) P L = -loadGap V χ ν H d P L := by
  exact ⟨load_solution_gap V χ ν H P L z d g x0 hν,
    load_boundary hV hpool,
    fun _ hL hχ hH hd ↦ load_increases hχ hν hH hd hpool hL,
    load_reverse V χ ν H d P L⟩

end
end MindFormal.Replay
