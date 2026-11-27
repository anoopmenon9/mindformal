import MindFormal.Example.A617Choice.TrainingScaledParameters
import MindFormal.Tools.A617Choice.TrainingGeneralTuning

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General
noncomputable section
open Set Matrix A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

/-- The same positive training scaling at any prescribed native cutoff.
The saturated target is A, so the physical cutoff is 1 - A. -/
def parameters (A ε L σ η γ s t : ℝ) (hA : 0 < A) (hA1 : A < 1)
    (hε : 0 < ε) (hL : 0 < L) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ)
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) : Parameters d :=
  let P := scaledParameters ε L σ η γ s t hε hL hσ hη hγ hs ht ht1
  { P with base := { P.base with activity :=
      ⟨1, σ, 1 - A, by norm_num, hσ, by linarith, by linarith⟩ } }

variable {A ε L σ η γ s t : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (hε : 0 < ε) (hL : 0 < L) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ)
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1)
local notation "P" => parameters (d := d) A ε L σ η γ s t
  hA hA1 hε hL hσ hη hγ hs ht ht1

theorem scaled_block : block P (1 / t) =
    Training.Tuning.parameters ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) t :=
  TrainingFamily.scaled_block (d := d) hε hL hσ hη hγ hs ht ht1

theorem scaled_dx (D X K : ℝ) :
    trainingDx P (1 / t) D (t ^ 2) X K t =
      Training.Tuning.dx (d := d) ε L σ D X K t :=
  TrainingFamily.scaled_dx hε hL hσ hη hγ hs ht ht1 D X K

theorem scaled_fw (D X K : ℝ) :
    trainingFW P (1 / t) D (t ^ 2) X K = Training.Tuning.fw (d := d) ε L D X K t :=
  TrainingFamily.scaled_fw hε hL hσ hη hγ hs ht ht1 D X K

theorem scaled_lip (X : ℝ) :
    trainingLip P (1 / t) X = t ^ 4 * Training.Tuning.lip (d := d) η X t :=
  TrainingFamily.scaled_lip hε hL hσ hη hγ hs ht ht1 X

theorem scaled_gap (D X K V δ : ℝ) :
    trainingGap P (1 / t) D (t ^ 2) t X K V δ =
      t ^ 4 * max (((ε + L) + (1 - t) * (X + A) +
          ((d + 3 : ℝ) * t * (X + A) + (1 - t)) * K) * δ +
          t * X * (2 * t * D * (ε + L) + (ε + L) * t ^ 2 + t) +
          t * Training.Tuning.fw (d := d) ε L D X K t)
        (max (η * ((D + (d + 3 : ℝ) * 3 * (X + A) * V) * δ + X * t))
          (2 * η * ((D + (d + 3 : ℝ) * 3 * (X + A) * V) * δ + X * t))) := by
  unfold trainingGap trainingGW trainingGv
  rw [scaled_fw hA hA1 hε hL hσ hη hγ hs ht ht1]
  dsimp [parameters, scaledParameters, mind, trainingExtra]
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ t ^ 4),
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ t ^ 4)]
  congr 1
  · field_simp
    ring
  · congr 1 <;> ring

end
end MindFormal.A617Choice.TrainingFamily.General
