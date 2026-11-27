import MindFormal.Tools.A617Judgment.EpisodeCalibrationScale
set_option linter.style.header false
namespace MindFormal.A617Judgment.Episodes
noncomputable section

theorem single_distractor_score {A w : ℝ} (hA : 49 / 100 ≤ A) (_hA1 : A ≤ 1)
    (hw : |w - (100 * A / 10201 + A / 1040502)| ≤ 1 / 10 ^ 30) :
    let s := (1/2-(1/(10^30) : ℝ))*(100*A/10201)/(2*10^10)
    1/10^14 ≤ s ∧ ∀ loaded : Bool,
      |w/((if loaded then 3 else 2)^2*10^10)/s-(if loaded then 4/9 else 1)| ≤ 1/200 := by
  intro s
  have hA0 : 0 < A := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hlo : 1/10^14 ≤ s := by
    dsimp [s]
    norm_num
    linarith
  refine ⟨hlo,?_⟩
  intro loaded
  have hw' := abs_le.mp hw
  cases loaded
  all_goals
    norm_num only [Bool.false_eq_true,ite_false,ite_true]
    rw [div_div]
    apply abs_le.mpr
    constructor
    · rw [le_sub_iff_add_le]
      apply (le_div_iff₀ (by positivity : 0 < _*s)).mpr
      dsimp only [s]
      norm_num at *
      linarith
    · rw [sub_le_iff_le_add]
      apply (div_le_iff₀ (by positivity : 0 < _*s)).mpr
      dsimp only [s]
      norm_num at *
      linarith

end
end MindFormal.A617Judgment.Episodes
