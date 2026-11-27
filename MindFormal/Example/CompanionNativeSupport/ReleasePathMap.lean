import MindFormal.Example.CompanionNativeSupport.ReleaseDeadline
import MindFormal.Run.A695LearningValue.NativeSourceBinding
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory ProbabilityTheory A695LearningValue A705SupportPrograms
open DeterministicBrownianShift.Joint
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def cueProgram : A595Carried.InputProgram 6 where
  read := fun _ ↦ cue
  measurable := measurable_const
  bound := 600
  bound_nonneg := by norm_num
  bounded := by
    intro _
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 600)).mpr
    intro i
    simp only [cue,Real.norm_eq_abs]
    split_ifs <;> norm_num
  nonnegative := by
    intro _ i
    simp only [cue]
    split_ifs <;> norm_num

/-- The original cue is a finite native path functional, including the
complete physical state, moving focus and both release clocks. -/
def originalPathSystem : FinitePathSystem 6 2 Unit Unit Coord where
  data := canonicalPresenceData (Shared.mind Shared.amplitude).drift
  regular := canonicalPresence_regular_of_primitives _
    (Shared.admitted Shared.amplitude_pos).regular
    (Shared.admitted Shared.amplitude_pos).presence_derivative_lipschitz
  rate_nonneg := fun l ↦ ((Shared.admitted Shared.amplitude_pos).rate_positive l).le
  start := A617PaperConsumers.Formation.start
  program := cueProgram
  pause := (Shared.mind Shared.amplitude).pause
  pause_pos := (Shared.admitted Shared.amplitude_pos).pause_positive
  reads := (Shared.mind Shared.amplitude).reads
  matrix := (Shared.constantNoise Shared.amplitude).matrix
  trace_zero := by
    intro i l j
    simp [Shared.constantNoise,A617PaperConsumers.Formation.loading]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem originalBrownian (B : EquationGround Ω Coord) :
    BrownianFiltration B.μ B.filtration B.brownian :=
  ⟨B.isBrownian,B.adapted,B.joint_independent,B.future_independent⟩

/-- Binding to all original innovations through the construction horizon. -/
theorem original_driver (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ, ∀ t ≤ horizon, ∀ c,
      ((experiment B hB).supportHistory ω).driver t c =
        ∑ j, originalPathSystem.matrix c j * B.brownian j t ω := by
  filter_upwards [(experiment B hB).ownPath_constant (Shared.constantNoise Shared.amplitude),
    physicalBrownian_good_ae (experiment B hB).own.data.toPhysicalNoiseData]
      with ω he hg t ht c
  rw [(experiment B hB).own_driver_eq hg t c,he t ht c]
  rfl

/-- The measurable source functional is identified with the actual native
state; no successful path, desired record or continuity of hitting is assumed. -/
theorem original_path_binding (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ,
      nativeCompactPath ((experiment B hB).supportHistory ω) horizon =
        physicalPathValue (originalPathSystem.path horizon
          (sourcePaths (originalBrownian B) horizon ω)) := by
  let S := (experiment B hB).own.data.toPhysicalNoiseData
  apply native_source_binding S (originalBrownian B) originalPathSystem horizon
    rfl (fun _ ↦ rfl) rfl rfl
  · filter_upwards [physicalBrownian_good_ae S] with ω hg t h
    change (if S.Good ω then cue else 0) = cue
    rw [ite_eq_left hg]
  · exact original_driver B hB

/-- Both complete native histories, rather than only the state, are bound
to the same original compact-source functional. -/
theorem original_history_binding (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∀ᵐ ω ∂B.μ, ∀ c,
      nativeActionHistory (((experiment B hB).supportHistory ω).native horizon c) =
        ((originalPathSystem.finite horizon
          (sourcePaths (originalBrownian B) horizon ω)).coupledHistory c).val := by
  let S := (experiment B hB).own.data.toPhysicalNoiseData
  have hm : ∀ᵐ ω ∂B.μ, ∀ j t,
      continuousSource (originalBrownian B) j t ω = B.brownian j t ω :=
    ae_all_iff.mpr fun j ↦ (B.isBrownian j).mk_ae_forall_eq
  have hz : ∀ᵐ ω ∂B.μ, ∀ j, B.brownian j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (B.isBrownian j).eval_zero_ae_eq_zero
  filter_upwards [original_driver B hB,physicalBrownian_good_ae S,hm,hz]
    with ω hb hg hm hz c
  have hdr : ((S.globalData ω).toFinite horizon).driver =
      originalPathSystem.driver horizon (sourcePaths (originalBrownian B) horizon ω) := by
    ext t d
    change (S.globalData ω).driver ⟨t,t.property.1⟩ d =
      ∑ j, originalPathSystem.matrix d j *
        (continuousSource (originalBrownian B) j ⟨t,t.property.1⟩ ω -
          continuousSource (originalBrownian B) j 0 ω)
    simp only [hm,hz,sub_zero]
    exact hb _ t.property.2 d
  have he := originalPathSystem.global_binding (S.globalData ω) horizon
    (sourcePaths (originalBrownian B) horizon ω)
    rfl rfl rfl rfl hdr (fun t h ↦ by
      change (if S.Good ω then cue else 0) = cue
      rw [ite_eq_left hg])
  have hh : nativeActionHistory ((S.globalData ω).native horizon c) =
      (((S.globalData ω).toFinite horizon).coupledHistory c).val := by
    rw [(physical_coupled_solution ((S.globalData ω).toFinite horizon)).2 c]
    apply Subtype.ext
    funext k
    simp only [nativeActionHistory,physicalGlobal_native_event,PhysicalGlobalData.finiteEvent]
  exact hh.trans (congrArg (fun h ↦ (h c).val) he.1)

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
