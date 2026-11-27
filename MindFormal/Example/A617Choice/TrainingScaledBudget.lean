import MindFormal.Example.A617Choice.TrainingScaledParameters
import MindFormal.Tools.A617Choice.TrainingComputedBounds

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} {ε L σ η γ s t : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hs : 0 < s)
    (ht : 0 < t) (ht1 : t < 1)
local notation "P" => scaledParameters (d := d) ε L σ η γ s t hε hL hσ hη hγ hs ht ht1
local notation "rates" => (fun b : Fin 2 ↦ ite (b = 0) η (2 * η))

theorem scaled_allowance (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) :
    (block P (1 / t)).prefixAllowance reward Q π (P).base.activity.ν
      (1 - (P).base.activity.g) (fun _ ↦ t) =
        Training.Tuning.allowance ε rates reward Q π t := by
  rw [scaled_block hε hL hσ hη hγ hs ht ht1]
  norm_num only [scaledParameters]
  change (Training.Tuning.parameters ε rates t).prefixAllowance reward Q π 1 (1 / 2)
    (fun _ ↦ t) = _
  funext h
  unfold Training.Block.prefixAllowance Training.Tuning.allowance
  rw [Training.Tuning.correctorBound_scaled ht.ne']
  ring

theorem scaled_reference_ceiling (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) :
    referenceCeiling ((block P (1 / t)).averagedCoefficient Q π (P).base.activity.ν
        (1 - (P).base.activity.g))
      ((block P (1 / t)).averagedForce reward Q π (P).base.activity.ν
        (1 - (P).base.activity.g)) (1 / t ^ 4) =
      referenceCeiling (Training.Tuning.averagedCoefficient rates Q π (1 / 2) t)
        (Training.Tuning.averagedForce ε rates reward Q π (1 / 2) t) 1 := by
  rw [scaled_block hε hL hσ hη hγ hs ht ht1]
  norm_num only [scaledParameters]
  change referenceCeiling
    ((Training.Tuning.parameters ε rates t).averagedCoefficient Q π 1 (1 / 2))
    ((Training.Tuning.parameters ε rates t).averagedForce reward Q π 1 (1 / 2)) (1 / t ^ 4) = _
  rw [Training.Tuning.averagedCoefficient_scaled ht.ne',
    Training.Tuning.averagedForce_scaled ht.ne']
  exact Training.Tuning.referenceCeiling_scaled _ _ (by positivity)

theorem scaled_occupation_price (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (q : ℝ≥0) :
    (block P (1 / t)).occupationFailure reward Q π (P).base.activity.ν
      (1 - (P).base.activity.g) (1 / t ^ 4) q (fun _ ↦ t) =
        Training.Tuning.occupationPrice ε rates reward Q π q t := by
  rw [scaled_block hε hL hσ hη hγ hs ht ht1]
  norm_num only [scaledParameters]
  change (Training.Tuning.parameters ε rates t).occupationFailure reward Q π 1 (1 / 2)
    (1 / t ^ 4) q (fun _ ↦ t) = _
  unfold Training.Block.occupationFailure Training.Tuning.occupationPrice
  apply Finset.sum_congr rfl
  intro h _
  rw [Training.Tuning.correctorBound_scaled ht.ne']
  field_simp

theorem scaled_error (reward : Fin 2 → Fin d → ℝ) (Q : Generator (Fin d))
    (π : Fin d → ℝ) (D X K V : ℝ) :
    acquisitionError P reward Q π
      ((block P (1 / t)).prefixAllowance reward Q π (P).base.activity.ν
        (1 - (P).base.activity.g) (fun _ ↦ t))
      (1 / t ^ 4) (1 / t) D (t ^ 2) t X K V t t t =
        Training.Tuning.error ε L σ η D X K V reward Q π t := by
  rw [scaled_allowance hε hL hσ hη hγ hs ht ht1]
  unfold acquisitionError
  rw [scaled_dx hε hL hσ hη hγ hs ht ht1,
    scaled_gap hε hL hσ hη hγ hs ht ht1,
    scaled_lip hε hL hσ hη hγ hs ht ht1,
    scaled_block hε hL hσ hη hγ hs ht ht1]
  norm_num only [scaledParameters, max_self]
  change ((1 / t ^ 4) * (t ^ 4 * Training.Tuning.gap (d := d) ε L σ η D X K V t) +
    Training.Block.forcePrefix (Training.Tuning.allowance ε rates reward Q π t) +
    rowBound (Training.Block.coefficientPrefix
      (Training.Tuning.allowance ε rates reward Q π t)) * weightedCeiling
      ((Training.Tuning.parameters ε rates t).averagedCoefficient Q π 1 (1 / 2))
      ((Training.Tuning.parameters ε rates t).averagedForce reward Q π 1 (1 / 2))
      (1 / t ^ 4) + t) * Real.exp ((t ^ 4 * Training.Tuning.lip (d := d) η X t) * (1 / t ^ 4)) = _
  rw [Training.Tuning.averagedCoefficient_scaled ht.ne',
    Training.Tuning.averagedForce_scaled ht.ne',
    Training.Tuning.weightedCeiling_scaled _ _ (by positivity)]
  have hpow : t ^ 4 ≠ 0 := pow_ne_zero _ ht.ne'
  simp only [one_div, inv_mul_cancel_left₀ hpow]
  rw [show t ^ 4 * Training.Tuning.lip (d := d) η X t * (t ^ 4)⁻¹ =
    Training.Tuning.lip (d := d) η X t by field_simp]
  simp only [Training.Tuning.error, one_div]

end
end MindFormal.A617Choice.TrainingFamily
