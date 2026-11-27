import MindFormal.Example.A595Carried.EnteredPage
import MindFormal.Run.A595Carried.Episodes
import MindFormal.Run.A595Carried.ShortWindow
import MindFormal.Run.RetellingSeparation.NativeRelease

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Recall
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def delivery : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := fun u b ↦ if b=0 then u 2 else u 2/2
  map_add' := by intros; ext b; dsimp; split_ifs <;> ring
  map_smul' := by intros; ext b; dsimp; split_ifs <;> ring

/-- A small-gain member keeps both writers, two unequal value rates,
nonconstant surprise gain, value-sensitive drive and reads, native IV/V,
and an input return. No analytic bound is a physical cap. -/
def parameters : Parameters 3 where
  activity := ⟨1,1,1/10,by norm_num,by norm_num,by norm_num,by norm_num⟩
  a := 1/100000000
  m := 1/100000000000
  s := 1/1000000000000
  rate := 1
  β := 1/2
  awareness := 1/5000000
  attention := 2/5
  action := 2/5
  pause := fun _ ↦ 1
  outputs := fun i ↦ decide (i=2)
  saturated := false
  κ := delivery
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := by norm_num
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := by intros; norm_num
  κ_nonnegative := by
    intro u hu b
    dsimp [delivery]
    split_ifs
    · exact hu 2
    · exact div_nonneg (hu 2) (by norm_num)

def horizon : ℝ≥0 := 1/100000
def allowance : ℝ := 1/1000000000
def rowAllowance : ℝ := 1/1000000

def initial (high : Bool) : MindState (Fin 3) 2 Unit Unit
  | .inl (i,j) => if high=true ∧ i=1 ∧ j=0 then 4 else 0
  | .inr (.inl i) => ![1/4,0,1/2] i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => ![1/4,0,1/2] i

def preparation (high : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨initial high,by constructor <;> intros i <;> fin_cases i <;>
    norm_num [initial,mindActivity,mindTrace]⟩

def returned (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  if (h.val 0).2=Sum.inl 2 then ![1,0,1] else ![1,0,1/2]

def program : InputProgram 3 where
  read := fun p ↦ returned p.2
  measurable := by
    unfold returned
    apply Measurable.ite (measurableSet_eq_fun
      (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)).snd)
      measurable_const) <;>
      exact measurable_const
  bound := 1
  bound_nonneg := by norm_num
  bounded := by
    intro p
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num
  nonnegative := by
    intro p i
    fin_cases i <;> dsimp [returned] <;> split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 3))
  (hB : CompletedEquationGround B) (high : Bool)

def world : ConstructedWorld (mind parameters) B :=
  program.world (mind parameters) B (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i)))

def experiment : StateExperiment Ω 3 2 Unit Unit (Coord 3) :=
  enteredExperiment parameters B hB horizon (world B) (preparation high)

local notation "G" => StateExperiment.supportHistory (experiment B hB high)

theorem initial_state (ω : Ω) : (G ω).state 0=initial high :=
  entered_initial _ _ _ _ _ _ _

theorem initial_events (ω : Ω) (H : ℝ) (hH : 0 ≤ H) :
    (∀ c,(((G ω).native H c).search 0).event=some (0,2)) := by
  have hz : (G ω).realPath 0=preparation high := Subtype.ext (initial_state B hB high ω)
  intro c
  apply RetellingSeparation.event_at_release _ ((G ω).native H c).initial_release hH 2
  · change 0 ≤ (mind parameters).reads.guards c ((G ω).realPath 0) 2
    rw [hz]
    cases c <;> norm_num [PageFamily.mind,parameters,
      PhysicalNativeReads.guards,physicalReadState,PageFamily.score,preparation,initial,
      mindActivity,mindValue]
  · intro j hj hq
    change 0 ≤ (mind parameters).reads.guards c ((G ω).realPath 0) j at hq
    change (mind parameters).reads.scores c ((G ω).realPath 0) j <
      (mind parameters).reads.scores c ((G ω).realPath 0) 2
    rw [hz] at hq ⊢
    cases c
    · fin_cases j <;> norm_num [PageFamily.mind,
        parameters,PhysicalNativeReads.guards] at hq
      exact False.elim (hj (by rfl))
    · fin_cases j <;> norm_num [PageFamily.mind,
        parameters,PhysicalNativeReads.scores,physicalReadState,PageFamily.score,
        preparation,initial,mindActivity,mindValue] at *

theorem input_bounds : ∀ᵐ ω ∂B.μ,∀ t ∈ Icc (0 : ℝ) horizon,
    (∀ i,(G ω).input t i ≤ 1) ∧ (G ω).input t 0=1 ∧ (G ω).input t 1=0 := by
  filter_upwards [physicalBrownian_good_ae (experiment B hB high).own.data.toPhysicalNoiseData]
    with ω hω t ht
  have he := entered_input parameters B hB horizon (world B) (preparation high) ω hω horizon t ht
  change (G ω).input t=_ at he
  rw [he]
  change (∀ i,returned _ i ≤ 1) ∧ returned _ 0=1 ∧ returned _ 1=0
  dsimp only [returned]
  split_ifs <;> constructor
  all_goals first | (intro i; fin_cases i <;> norm_num) | norm_num

theorem parameters_rates : (mind parameters).η 0=1 ∧ (mind parameters).η 1=2 := by
  norm_num [PageFamily.mind]

end
end MindFormal.A595Carried.Recall
