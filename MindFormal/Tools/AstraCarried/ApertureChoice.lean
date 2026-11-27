import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section

/-- A rational native awareness bar with the printed short-aperture
identity, below any already derived positive moving-feature aperture. -/
theorem small_rational_bar {req T : ℝ} (hr : 0 < req) (hT : 0 < T) :
    ∃ α : ℚ, 0 < α ∧ (α : ℝ) < req ∧ ∃ H : ℝ, 0 < H ∧ H < T ∧
      (α : ℝ) = req*(1-Real.exp (-H)) := by
  have heT : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨α,hα,hαT⟩ := exists_rat_btwn (show 0 < req*(1-Real.exp (-T)) by positivity)
  have hαr : (α : ℝ) < req := by nlinarith [Real.exp_pos (-T)]
  have hlog0 : 0 < 1-(α : ℝ)/req := by
    have := (div_lt_one hr).mpr hαr
    linarith
  have hlog1 : 1-(α : ℝ)/req < 1 := by linarith [div_pos hα hr]
  let H := -Real.log (1-(α : ℝ)/req)
  have hH : 0 < H := neg_pos.mpr (Real.log_neg hlog0 hlog1)
  have heH : Real.exp (-H) = 1-(α : ℝ)/req := by
    dsimp [H]
    rw [neg_neg,Real.exp_log hlog0]
  have hHT : H < T := by
    have hexp : Real.exp (-T) < Real.exp (-H) := by
      rw [heH]
      apply (lt_sub_iff_add_lt).mpr
      have hh : (α : ℝ)/req < 1-Real.exp (-T) :=
        (div_lt_iff₀ hr).mpr (by nlinarith)
      linarith
    have hh := Real.exp_lt_exp.mp hexp
    linarith
  refine ⟨α,by exact_mod_cast hα,hαr,H,hH,hHT,?_⟩
  rw [heH]
  field_simp
  ring

end
end MindFormal.AstraCarried
