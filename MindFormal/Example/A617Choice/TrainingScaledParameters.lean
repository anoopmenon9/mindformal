import MindFormal.Example.A617Choice.TrainingCertificate
import MindFormal.Tools.A617Choice.TrainingBudgetLimit

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Matrix A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

/-- Primitive positive parameters used for the finite nonemptiness
argument. The tuning variable t slows every writer, keeps (1-beta)U=1,
and leaves all native focus, action and return mechanisms present. -/
def scaledParameters (ε L σ η γ s t : ℝ)
    (hε : 0 < ε) (hL : 0 < L) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hs : 0 < s)
    (ht : 0 < t) (ht1 : t < 1) : Parameters d where
  base := {
    activity := ⟨1, σ, 1 / 2, by norm_num, hσ, by norm_num, by norm_num⟩
    a := 1
    m := t ^ 4
    s := s
    rate := 1
    β := 1 - t
    awareness := 0
    attention := 0
    action := 1
    pause := fun _ ↦ 1
    outputs := fun i ↦ decide (i.val < d)
    saturated := false
    κ := 0
    a_pos := by norm_num
    m_pos := by positivity
    s_pos := hs
    rate_pos := by norm_num
    β_pos := by linarith
    β_lt_one := by linarith
    awareness_nonneg := le_rfl
    attention_nonneg := le_rfl
    action_nonneg := by norm_num
    pause_pos := fun _ ↦ by norm_num
    κ_nonnegative := fun _ _ _ ↦ le_rfl }
  ε₀ := ε
  L := L
  εF := t
  εM := t
  dp := t
  η := t ^ 4 * η
  γ := γ
  ε₀_pos := hε
  L_pos := hL
  εF_pos := ht
  εM_pos := ht
  dp_pos := ht
  η_pos := by positivity
  γ_pos := hγ

variable {ε L σ η γ s t : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hs : 0 < s)
    (ht : 0 < t) (ht1 : t < 1)
local notation "P" => scaledParameters (d := d) ε L σ η γ s t hε hL hσ hη hγ hs ht ht1

theorem scaled_block : block P (1 / t) =
    Training.Tuning.parameters ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) t := by
  unfold block Training.Tuning.parameters
  congr 1
  funext b
  simp only [scaledParameters, mind]
  split_ifs <;> ring

theorem scaled_dx (D X K : ℝ) :
    trainingDx P (1 / t) D (t ^ 2) X K t = Training.Tuning.dx (d := d) ε L σ D X K t := by
  dsimp [trainingDx, scaledParameters, Training.Tuning.dx]
  field_simp

theorem scaled_fw (D X K : ℝ) :
    trainingFW P (1 / t) D (t ^ 2) X K = Training.Tuning.fw (d := d) ε L D X K t := by
  dsimp [trainingFW, trainingDriveMax, scaledParameters, Training.Tuning.fw]
  field_simp
  ring

theorem scaled_lip (X : ℝ) :
    trainingLip P (1 / t) X = t ^ 4 * Training.Tuning.lip (d := d) η X t := by
  dsimp [trainingLip, scaledParameters, Training.Tuning.lip]
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ t ^ 4)]
  congr 1 <;> field_simp <;> ring

theorem scaled_gap (D X K V δ : ℝ) :
    trainingGap P (1 / t) D (t ^ 2) t X K V δ =
      t ^ 4 * max (((ε + L) + (1 - t) * (X + 1 / 2) + ((d + 3 : ℝ) * t * (X + 1 / 2) + (1 - t))
        * K) * δ +
        t * X * (2 * t * D * (ε + L) + (ε + L) * t ^ 2 + t) + t * Training.Tuning.fw (d := d) ε
          L D X K t)
        (max (η * ((D + (d + 3 : ℝ) * 3 * (X + 1 / 2) * V) * δ + X * t))
          (2 * η * ((D + (d + 3 : ℝ) * 3 * (X + 1 / 2) * V) * δ + X * t))) := by
  unfold trainingGap trainingGW trainingGv
  rw [scaled_fw hε hL hσ hη hγ hs ht ht1]
  dsimp [scaledParameters, mind, trainingExtra]
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ t ^ 4),
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ t ^ 4)]
  congr 1
  · field_simp
    ring
  · congr 1 <;> ring

end
end MindFormal.A617Choice.TrainingFamily
