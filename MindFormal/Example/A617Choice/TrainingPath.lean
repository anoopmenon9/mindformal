import MindFormal.Example.A617Choice.TrainingPointwise
import MindFormal.Example.A617Choice.TrainingWorld
import MindFormal.Tools.A617Choice.TrainingOccupation
import MindFormal.Tools.A617Judgment.SupportExpandedFilters
import MindFormal.Run.ActualWriting

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def trainingDx (U D εA X K bx : ℝ) : ℝ :=
  (P.base.activity.σ + (d + 3 : ℝ) * ((d + 3 : ℝ) * K * X) + 2 * P.dp * D * (P.ε₀ + P.L) +
    (d + 3 : ℝ) * ((P.ε₀ + P.L) * εA + P.εF)) / (U * P.ε₀ - (d + 3 : ℝ) * K * X) + 2 * bx

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
  (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experiment B P hB H W) ω

theorem native_data : (G).data = driftData P := rfl

theorem native_slow_continuous : Continuous (fun t ↦ slowState ((G).state t)) := by
  apply continuous_pi
  intro c
  simp only [slowState_apply]
  exact (continuous_apply _).comp (G).state.continuous

theorem native_slow_drift_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ slowDrift P ((G).state t) ((G).input t) ((G).pulse t))
      volume 0 T := by
  apply intervalIntegrable_of_eval
  intro c
  exact physicalGlobal_drift_coordinate_integrable (G) (slowCoordinate c) le_rfl hT

theorem native_slow_integral {t : ℝ} (ht : 0 ≤ t) :
    slowState ((G).state t) =
      (∫ s in 0..t, slowDrift P ((G).state s) ((G).input s) ((G).pulse s)) +
        fun c ↦ (G).driver t.toNNReal (slowCoordinate c) := by
  have hstart := own_start B P hB H W ω
  funext c
  rw [Pi.add_apply, intervalIntegral_eval (native_slow_drift_integrable P B hB H W ω ht),
    slowState_apply]
  have he := StateExperiment.support_history_equation (experiment B P hB H W) ω t ht
    (slowCoordinate c)
  dsimp only at he
  rw [native_data P B hB H W ω] at he
  rw [hstart] at he
  rcases c with ⟨i, j⟩|⟨i, b⟩ <;>
    simpa only [slowCoordinate, Pi.zero_apply, zero_add, add_zero, slowDrift] using he

/-- The native saturation estimate and the zero-floor convolution pay
the complete I/D4 part of RT1.12, including every primary and background
port. The input conditions are later discharged by the causal program. -/
theorem training_baseline_errors {T U D εA X K bx : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ εA) (hX0 : 0 ≤ X) (hK : 0 ≤ K) (hbx : 0 ≤ bx)
    (hX : 1 - P.base.activity.g + 2 * bx ≤ X)
    (hsat : (d + 3 : ℝ) * K * X < U * P.ε₀)
    (world : ℝ → Fin d) (hm : Measurable world)
    (hin : ∀ t ∈ Icc 0 T,
      (G).input t ((world t).castAdd 3) = U ∧
        ∀ i, i ≠ (world t).castAdd 3 →
          (G).input t i ≤ εA + (if i ∈ primarySet d then P.dp * D else 0))
    (hW : ∀ t ∈ Icc 0 T, ∀ i j, |mindRelation ((G).state t) i j| ≤ K)
    (hnoise : ∀ t ∈ Icc 0 T, ∀ i, |(G).driver t.toNNReal (.inr (.inl i))| ≤ bx) :
    ∀ t ∈ Icc 0 T, ∀ i,
      |mindActivity ((G).state t) i -
        baselineX P.base.activity.ν (1 - P.base.activity.g)
          (fun s ↦ (world s).castAdd 3) i t| ≤ trainingDx P U D εA X K bx ∧
      |mindTrace ((G).state t) i () -
        baselineR P.base.activity.ν P.base.rate (1 - P.base.activity.g)
          (fun s ↦ (world s).castAdd 3) i t| ≤ trainingDx P U D εA X K bx := by
  have hstart := own_start B P hB H W ω
  have hcaps := native_zero_activity_caps (G) hstart hbx hX hnoise
  have hδ : 0 ≤ (P.base.activity.σ + (d + 3 : ℝ) * ((d + 3 : ℝ) * K * X) +
      2 * P.dp * D * (P.ε₀ + P.L) + (d + 3 : ℝ) * ((P.ε₀ + P.L) * εA + P.εF)) /
        (U * P.ε₀ - (d + 3 : ℝ) * K * X) := by
    have he := P.ε₀_pos.le
    have hL := P.L_pos.le
    have hF := P.εF_pos.le
    have hdp := P.dp_pos.le
    have hσ := P.base.activity.σ_pos.le
    have hden := sub_pos.mpr hsat
    positivity
  have hmfull (i : Fin (d + 3)) : MeasurableSet {s | (world s).castAdd 3 = i} :=
    (measurableSet_singleton i).preimage ((measurable_of_countable (Fin.castAdd 3)).comp hm)
  apply native_baseline_errors (G) hstart hδ hbx (fun s ↦ (world s).castAdd 3) hmfull hnoise
  · intro s hs i
    by_cases hi : (world s).castAdd 3 = i <;>
    simpa only [PhysicalGlobalData.target, PhysicalGlobalData.J,
      native_data P B hB H W ω, driftData, canonicalPresenceData, EquationInstance.drift, mind,
      portSignal, hi, ite_true, ite_false] using training_target_bound P hD hA hX0 hK hsat
      ((G).state s)
      (fun j ↦ by rw [abs_of_nonneg (hcaps s hs j).1.1]; exact (hcaps s hs j).1.2)
      (hW s hs) ((G).input s) ((G).pulse s) ((G).input_nonneg s) ((G).pulse_mem s)
      (world s) (hin s hs).1 (hin s hs).2 i
  · exact P.base.rate_pos

end
end MindFormal.A617Choice.TrainingFamily
