import MindFormal.Equations.RationalMind
import MindFormal.Equations.CompanionFoundations.Coefficients
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open scoped BigOperators

/-- An admitted one-content coefficient comparison. This is a held physical
state, never an assertion that a noisy native trajectory stays at that state.
One original source loads every non-trace coordinate, so C2 is retained. -/
def cornerData : RationalMind 1 1 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/4
  β := 1/2
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1
  gainCap := 2
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 0
  actionBar := 0
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

theorem corner_admissible : cornerData.Admissible := by
  constructor <;> norm_num [cornerData]

def cornerInstance : EquationInstance 1 1 Unit Unit Unit :=
  cornerData.toInstance corner_admissible 1

theorem corner_admission : InstanceAdmission cornerInstance :=
  cornerData.admission corner_admissible (by norm_num)

def cornerState : MindState (Fin 1) 1 Unit Unit :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1)
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)))

theorem corner_physical : PhysicalMindState cornerState := by
  constructor <;> intros <;> norm_num [cornerState, mindActivity, mindTrace]

theorem corner_delivery (r : ℝ) : cornerInstance.delivery (fun _ ↦ r) 0 = r := by
  change (∑ _ : {i : Fin 1 // i ∈ (Finset.univ : Finset (Fin 1))}, ((1 : ℚ) : ℝ) * r) = r
  simp only [Rat.cast_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_univ, Fintype.card_fin, one_smul]

theorem corner_writers :
    drive cornerInstance.drift (fun _ ↦ 1) (fun _ ↦ 0) cornerState 0 =
      drive cornerInstance.drift (fun _ ↦ 0) (fun _ ↦ 1) cornerState 0 ∧
    (∀ i, assembledDrift cornerInstance.drift (fun _ ↦ 1) (fun _ ↦ 0) cornerState
      (.inr (.inl i)) =
      assembledDrift cornerInstance.drift (fun _ ↦ 0) (fun _ ↦ 1) cornerState
        (.inr (.inl i))) ∧
    assembledDrift cornerInstance.drift (fun _ ↦ 1) (fun _ ↦ 0) cornerState
      (.inl (0,0)) = 2 ∧
    assembledDrift cornerInstance.drift (fun _ ↦ 0) (fun _ ↦ 1) cornerState
      (.inl (0,0)) = 1 ∧
    assembledDrift cornerInstance.drift (fun _ ↦ 1) (fun _ ↦ 0) cornerState
      (.inr (.inr (.inl (0,0,())))) = 1 ∧
    assembledDrift cornerInstance.drift (fun _ ↦ 0) (fun _ ↦ 1) cornerState
      (.inr (.inr (.inl (0,0,())))) = 0 := by
  norm_num [drive, assembledDrift, assembledInputs, assembledResidual, cornerInstance,
    EquationInstance.drift, RationalMind.toInstance, cornerData, cornerState,
    mindActivity, mindRelation, mindValue, mindTrace, assembledPresenceRate,
    rawInput, normalizedTarget, pool]
  all_goals norm_num only [corner_delivery, abs_one, abs_zero, min_self,
    show min (1 : ℝ) 2 = 1 by norm_num, show min (0 : ℝ) 2 = 0 by norm_num]
  all_goals simp

theorem corner_zero_error_write :
    drive cornerInstance.drift (fun _ ↦ 0) (fun _ ↦ 0) cornerState 0 =
      prediction cornerState 0 ∧
    assembledDrift cornerInstance.drift (fun _ ↦ 0) (fun _ ↦ 0) cornerState
      (.inl (0,0)) = 1/2 := by
  norm_num [drive, prediction, assembledDrift, assembledResidual, assembledPresenceRate,
    cornerInstance, EquationInstance.drift, RationalMind.toInstance, cornerData,
    cornerState, mindActivity, mindRelation, mindValue, mindTrace]
  all_goals norm_num only [corner_delivery, abs_zero,
    show min (0 : ℝ) 2 = 0 by norm_num]

end
end MindFormal.CompanionFoundations
