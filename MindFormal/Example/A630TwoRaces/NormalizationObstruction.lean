import MindFormal.Example.RouteChainCertificate
import MindFormal.Run.A641Practice.SaturationAdmission
set_option linter.style.header false
namespace MindFormal.A630TwoRaces
noncomputable section
open scoped BigOperators

/-- Same nonnegative links, changing only a rival's activity. -/
def competitionState (y : ℝ) : MindState (Fin 2) 1 (Fin 1) (Fin 1) := fun c ↦
  match c with
  | .inl (i, j) => if i = 1 ∧ j = 1 then 1 else 0
  | .inr (.inl i) => if i = 1 then y else 0
  | .inr (.inr _) => 0

theorem competitionState_physical {y : ℝ} (hy : 0 ≤ y) :
    PhysicalMindState (competitionState y) := by
  constructor
  · intro i; fin_cases i <;> simp_all [competitionState, mindActivity]
  · intro i l; simp [mindTrace, competitionState]

theorem noncooperative_normalization {e : ℝ} (he : 0 < e) :
    let I := routeChainRational.toInstance routeChainRational_admissible e
    InstanceAdmission I ∧
      (∀ i j, 0 ≤ mindRelation (competitionState 1) i j) ∧
      (∀ i j, mindRelation (competitionState 1) i j =
        mindRelation (competitionState 2) i j) ∧
      (∀ i, mindActivity (competitionState 1) i ≤ mindActivity (competitionState 2) i) ∧
      mindActivity (competitionState 1) 0 = mindActivity (competitionState 2) 0 ∧
      PhysicalMindState (competitionState 1) ∧ PhysicalMindState (competitionState 2) ∧
      assembledDrift I.drift (fun i ↦ if i = 0 then 1 else 0) 0
        (competitionState 2) (.inr (.inl 0)) <
      assembledDrift I.drift (fun i ↦ if i = 0 then 1 else 0) 0
        (competitionState 1) (.inr (.inl 0)) := by
  refine ⟨routeChainRational.admission routeChainRational_admissible he, ?_, ?_, ?_, ?_,
    competitionState_physical (by norm_num), competitionState_physical (by norm_num), ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [mindRelation, competitionState]
  · intro i j; rfl
  · intro i; fin_cases i <;> norm_num [mindActivity, competitionState]
  · rfl
  · norm_num [RationalMind.toInstance, routeChainRational, EquationInstance.drift,
      assembledDrift, assembledInputs, rawInput, mindActivity, mindRelation, mindTrace,
      mindValue, competitionState, normalizedTarget, pool, positivePartTransform,
      oneContentDriftData,
      Fin.sum_univ_two, Fin.sum_univ_one]

/-- An aversive coordinate has a negative output weight; all its admitted
loading rows, writers, rates and clocks remain present. -/
def aversiveData : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  {routeChainRational with outputValue := fun _ _ ↦ -1}

theorem aversiveData_admissible : aversiveData.Admissible := by decide +kernel

def aversiveMind (e : ℝ) :=
  A641Practice.saturationInstance (aversiveData.toInstance aversiveData_admissible e)

theorem aversive_tradeoff {e : ℝ} (he : 0 < e) :
    InstanceAdmission (aversiveMind e) ∧
      (aversiveMind e).drive (1/8) 0 (fun _ _ ↦ (1/8 : ℝ)) <
        (aversiveMind e).drive (1/8) 0 (fun _ _ ↦ (1/4 : ℝ)) ∧
      (aversiveMind e).reads.output ⟨((1/2 : ℝ), fun _ _ ↦ (1/4 : ℝ)), by norm_num⟩ <
        (aversiveMind e).reads.output ⟨((1/2 : ℝ), fun _ _ ↦ (1/8 : ℝ)), by norm_num⟩ := by
  refine ⟨A641Practice.saturation_admission _
    (aversiveData.admission aversiveData_admissible he), ?_, ?_⟩ <;>
    norm_num [aversiveMind, A641Practice.saturationInstance, A641Practice.saturatedDrive,
      A641Practice.bankMagnitude, RationalMind.toInstance, aversiveData, routeChainRational,
      Fin.sum_univ_one, RationalMind.readMap, linearRead_apply]

end
end MindFormal.A630TwoRaces
