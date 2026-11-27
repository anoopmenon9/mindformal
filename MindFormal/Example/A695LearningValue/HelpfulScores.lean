import MindFormal.Example.A695LearningValue.HelpfulValues

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem translation_strictMono : StrictMono translation := by
  intro s t hst
  have hh : Real.exp (-(5/176)*t)<Real.exp (-(5/176)*s) :=
    Real.exp_lt_exp.mpr (by linarith)
  dsimp [translation]
  linarith

theorem clock_bounds (l : Fin 11) : 0 ≤ clock l ∧ clock l ≤ 1 / 16 := by
  have hl : l.val ≤ 10 := by omega
  have hlr : (l.val:ℝ) ≤ 10 := by exact_mod_cast hl
  have hn : 0 ≤ (l.val:ℝ)/100 := by positivity
  have he := Real.exp_le_one_iff.mpr (show -(5/176)*((l.val:ℝ)/100) ≤ 0 by nlinarith)
  have hh := Real.add_one_le_exp (-(5/176)*((l.val:ℝ)/100))
  dsimp [clock,translation]
  constructor <;> linarith

theorem clock_strictMono : StrictMono clock := by
  intro l k hlk
  apply translation_strictMono
  have hh : (l.val:ℝ)<k.val := by exact_mod_cast hlk
  change (l.val:ℝ)/100<(k.val:ℝ)/100
  linarith

theorem value_point (eps : ℝ) (l : Fin 11) (i : Fin 2) :
    (fun b ↦ v eps i b ((l.val:ℝ)/100)) = HoldingClock.point clock (l,i) := by
  ext b
  rw [value_clock eps i b (by positivity),initial_v]
  norm_num [HoldingClock.point,clock]

theorem score_at_release (eps : ℝ) (l : Fin 11) (i : Fin 2) :
    (R eps).reads.scores true ((R eps).realPath ((l.val:ℝ)/100)) i =
      HoldingClock.score choose (l,i) := by
  change HoldingClock.read clock choose (fun b ↦ v eps i b ((l.val:ℝ)/100)) = _
  rw [value_point,HoldingClock.read_data clock clock_bounds clock_strictMono choose]

theorem guard_formula (eps t : ℝ) (i : Fin 2) :
    (R eps).reads.guards true ((R eps).realPath t) i =
      min (x eps i t-1/10) ((R eps).reads.scores true ((R eps).realPath t) i+28) := by
  change min (x eps i t-((1/10:ℚ):ℝ))
    ((R eps).reads.scores true ((R eps).realPath t) i-(-28)) = _
  norm_num

theorem final_score (eps : ℝ) (i : Fin 2) :
    (R eps).reads.scores true ((R eps).realPath (1/10)) i = -30 := by
  have hh := score_at_release eps (10 : Fin 11) i
  norm_num [HoldingClock.score,HoldingClock.bonus] at hh
  exact hh

/-- Once all scores fail at the stopping release, full III's continued
componentwise translation keeps them below threshold for every future time. -/
theorem score_late (eps : ℝ) {t : ℝ} (ht : 1 / 10 ≤ t) (i : Fin 2) :
    (R eps).reads.scores true ((R eps).realPath t) i ≤ -30 := by
  have hval : (fun b ↦ v eps i b (1/10)) ≤ (fun b ↦ v eps i b t) := by
    intro b
    change v eps i b (1/10) ≤ v eps i b t
    rw [value_clock eps i b (t := 1/10) (by norm_num),value_clock eps i b (t := t) (by linarith)]
    linarith [translation_strictMono.monotone ht]
  change HoldingClock.read clock choose (fun b ↦ v eps i b t) ≤ -30
  calc
    _ ≤ HoldingClock.read clock choose (fun b ↦ v eps i b (1/10)) :=
      HoldingClock.read_antitone clock choose hval
    _ = -30 := final_score eps i

theorem late_guard_negative (eps : ℝ) {t : ℝ} (ht : 1 / 10 ≤ t) (i : Fin 2) :
    (R eps).reads.guards true ((R eps).realPath t) i < 0 := by
  rw [guard_formula]
  exact (min_le_right _ _).trans_lt (by linarith [score_late eps ht i])

theorem winner_release_score (eps : ℝ) (l : Fin 11) (hl : l.val < 10) :
    (R eps).reads.scores true ((R eps).realPath ((l.val:ℝ)/100)) (choose l) =
      -3*(l.val:ℝ)+1 := by
  rw [score_at_release]
  simp [HoldingClock.score,HoldingClock.bonus,hl]

theorem rival_release_score (eps : ℝ) (l : Fin 11) (j : Fin 2) (hj : j ≠ choose l) :
    (R eps).reads.scores true ((R eps).realPath ((l.val:ℝ)/100)) j = -3*(l.val:ℝ) := by
  rw [score_at_release]
  simp [HoldingClock.score,HoldingClock.bonus,hj]

end
end MindFormal.A695LearningValue.Helpful
