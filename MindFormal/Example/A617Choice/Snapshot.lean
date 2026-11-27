import MindFormal.Example.A617Choice.Continuing

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The already-qualified release branch of RT1.1. Both option banks
have the same total magnitude and zero (truncated) requirement, while
their current read maxima differ. The third content fixes a common focus.
This uses the source's allowed preparations, without claiming acquisition. -/
def snapshotStart (k : Fin 2) : PhysicalState 3 2 Unit Unit :=
  entered ![0, 0, 10] 0 (fun i b _ ↦
    if i = 2 then 0 else if i.val = k.val then (if b = 0 then 3 else 1)
    else (if b = 0 then 5 / 2 else 3 / 2))
    (by intro i; fin_cases i <;> norm_num) (fun _ ↦ le_rfl)

def snapshotParameters {e s : ℝ} (he : 0 < e) (hs : 0 < s) : Parameters 3 :=
  {parameters 3 (by omega) he hs with outputs := fun i ↦ i.val < 2}

def snapshotRequirement (k : Fin 2) (i : Fin 3) : ℝ :=
  max (-(mindValue (snapshotStart k).val i 0 () -
    mindValue (snapshotStart k).val i 1 ())) 0

theorem snapshot_requirement_zero (k : Fin 2) : snapshotRequirement k = 0 := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [snapshotRequirement, snapshotStart, entered, mindValue]

theorem snapshot_activity_same (k : Fin 2) :
    mindActivity (snapshotStart k).val = ![0, 0, 10] := rfl

theorem snapshot_winners {e s : ℝ} (he : 0 < e) (hs : 0 < s) (k : Fin 2) :
    NativeWinner ((mind (snapshotParameters he hs) false false).reads.guards true
      (snapshotStart k))
      ((mind (snapshotParameters he hs) false false).reads.scores true (snapshotStart k)) 2 ∧
    NativeWinner ((mind (snapshotParameters he hs) false false).reads.guards false
      (snapshotStart k))
      ((mind (snapshotParameters he hs) false false).reads.scores false (snapshotStart k))
      (k.castLE (by omega)) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · fin_cases k <;> norm_num [PhysicalNativeReads.guards, physicalReadState, mind,
        snapshotParameters, parameters, snapshotStart, entered, score, mindActivity, mindValue]
    · intro j _
      fin_cases k <;> fin_cases j <;>
        norm_num [PhysicalNativeReads.scores, physicalReadState, mind,
          snapshotParameters, parameters, snapshotStart, entered, score, mindActivity, mindValue]
    · intro j _ hj
      fin_cases k <;> fin_cases j <;>
        simp_all [PhysicalNativeReads.scores, physicalReadState, mind,
          snapshotParameters, parameters, snapshotStart, entered, score, mindActivity, mindValue]
      all_goals norm_num at *
  · refine ⟨?_, ?_, ?_⟩
    · fin_cases k <;> norm_num [PhysicalNativeReads.guards, physicalReadState, mind,
        snapshotParameters, parameters, snapshotStart, entered, score, mindActivity, mindValue]
    · intro j hj
      fin_cases k <;> fin_cases j <;>
        simp_all [PhysicalNativeReads.guards, PhysicalNativeReads.scores, physicalReadState, mind,
          snapshotParameters, parameters, snapshotStart, entered, score, mindActivity, mindValue]
      all_goals norm_num at *
    · intro j hj heq
      fin_cases k <;> fin_cases j <;>
        simp_all [PhysicalNativeReads.scores, physicalReadState, mind,
          snapshotParameters, parameters, snapshotStart, entered, score, mindActivity, mindValue]
      all_goals norm_num at *

variable {Ω : Type*} [MeasurableSpace Ω]

theorem snapshot_native {e s : ℝ} (he : 0 < e) (hs : 0 < s)
    (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G) (k : Fin 2) :
    let P := snapshotParameters he hs
    let X := snapshotStart k
    let u : Fin 3 → ℝ := fun _ ↦ 1
    let hu : 0 ≤ u := fun _ ↦ by norm_num
    let E := experiment P false false X u hu G hG
    Continuing P false false X u hu G hG 2 (k.castLE (by omega)) ∧
    snapshotRequirement k = 0 ∧ mindActivity X.val = ![0, 0, 10] ∧
    (∀ᵐ ω ∂G.μ, (E.supportHistory ω).J 0 =
      ![1 + 2 * e / 5, 1 + 2 * e / 5, 1 + e]) ∧
    ∀ H : ℝ≥0, G.μ.real {ω |
      (((E.supportHistory ω).native H false).search 0).event =
        some (0, k.castLE (by omega))} = 1 := by
  dsimp only
  let P := snapshotParameters he hs
  let u : Fin 3 → ℝ := fun _ ↦ 1
  let hu : 0 ≤ u := fun _ ↦ by norm_num
  let E := experiment P false false (snapshotStart k) u hu G hG
  have hw := snapshot_winners he hs k
  refine ⟨continuing P false false (snapshotStart k) u hu G hG 2 _ hw.1 hw.2,
    snapshot_requirement_zero k, rfl, ?_, ?_⟩
  · filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hg
    change assembledInputs (mind P false false).drift
      ((E.supportHistory ω).input 0) ((E.supportHistory ω).pulse 0)
      ((E.supportHistory ω).state 0) = _
    rw [own_input_zero P false false (snapshotStart k) u hu G hG ω hg,
      own_initial_pulse P false false (snapshotStart k) u hu G hG 2 hw.1 ω,
      own_start P false false (snapshotStart k) u hu G hG ω]
    funext i
    have he0 := he.le
    fin_cases k <;> fin_cases i <;>
      norm_num [assembledInputs, rawInput, mind, EquationInstance.drift, snapshotParameters,
        parameters, snapshotStart, entered, mindRelation, mindActivity, mindValue, mindTrace,
        drive, magnitude, Saturation.ratio, heldMode, positivePartTransform, oneContentDriftData,
        u, Fin.sum_univ_succ, P] <;> first | positivity | (rw [max_eq_left (by positivity)]; ring)
  · intro H
    let := G.probability
    have hset : {ω | (((E.supportHistory ω).native H false).search 0).event =
        some (0, k.castLE (by omega))} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact own_initial_event P false false (snapshotStart k) u hu G hG false _ hw.2 ω H
    rw [hset, probReal_univ]

end
end MindFormal.A617Choice.DescriptionFamily
