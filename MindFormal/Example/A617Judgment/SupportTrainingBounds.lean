import MindFormal.Example.A617Judgment.SupportWorld
import MindFormal.Tools.A617Judgment.SupportSaturation
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] {P : Parameters d}

omit [NeZero d]

theorem option_ne_primary (s : Fin d) (b : Fin 2) : optionPort s ≠ primaryPort d b := by
  intro h
  have hh := congrArg Fin.val h
  change (s : ℕ)=d+b at hh
  omega

theorem primary_zero_ne_one (d : ℕ) : primaryPort d 0 ≠ primaryPort d 1 := by
  intro h
  have hh := congrArg Fin.val h
  change d+0=d+1 at hh
  omega

namespace Curriculum
variable (D : Curriculum P)

theorem level_option (s : Fin d) : D.level s (optionPort s)=D.U := by
  simp [level,option_ne_primary]

theorem level_sum (s : Fin d) :
    (∑ i,D.level s i)=D.U+P.dp*D.reward 0 s+P.dp*D.reward 1 s := by
  simp [level,Finset.sum_add_distrib,Pi.single_apply]

theorem level_other_sum (s : Fin d) :
    (∑ i ∈ Finset.univ.erase (optionPort s),D.level s i) ≤ 2*P.dp*D.Y0 := by
  have hh := Finset.sum_erase_add (s := Finset.univ) (D.level s)
    (Finset.mem_univ (optionPort s))
  rw [D.level_option,D.level_sum] at hh
  have h0 := mul_le_mul_of_nonneg_left (D.reward_le 0 s) P.dp_pos.le
  have h1 := mul_le_mul_of_nonneg_left (D.reward_le 1 s) P.dp_pos.le
  linarith

theorem level_cases (s : Fin d) (i : Port d) :
    D.level s i=D.U ∨ D.level s i=P.dp*D.reward 0 s ∨
      D.level s i=P.dp*D.reward 1 s ∨ D.level s i=0 := by
  by_cases h : i=optionPort s
  · subst i
    exact Or.inl (D.level_option s)
  by_cases h0 : i=primaryPort d 0
  · subst i
    right; left
    simp [level,h,(primary_zero_ne_one d)]
  by_cases h1 : i=primaryPort d 1
  · subst i
    right; right; left
    simp [level,h,(primary_zero_ne_one d).symm]
  · right; right; right
    simp [level,h,h0,h1]

theorem noise_quiet (s : Fin d) (i : Port d) :
    activityNoise P.R P.quiet (P.on i) (D.level s i)=P.quiet := by
  rcases D.level_cases s i with h|h|h|h
  · rw [h]
    exact activityNoise_quiet_high P.R_pos D.query_below_training.le _ _
  · rw [h]
    exact activityNoise_quiet_low P.R_pos
      ((mul_le_mul_of_nonneg_left (D.reward_le 0 s) P.dp_pos.le).trans D.primary_quiet.le) _ _
  · rw [h]
    exact activityNoise_quiet_low P.R_pos
      ((mul_le_mul_of_nonneg_left (D.reward_le 1 s) P.dp_pos.le).trans D.primary_quiet.le) _ _
  · rw [h]
    exact activityNoise_quiet_low P.R_pos (by linarith [P.R_pos]) _ _

end Curriculum
end
end MindFormal.A617Judgment.SupportLearning
