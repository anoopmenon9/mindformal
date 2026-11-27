import MindFormal.Example.A640ImaginedGoal.Mind
import MindFormal.Run.A617Judgment.PreparedNative
import MindFormal.Run.A595Finite.Template
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The causal programs for MS5.3 and MS5.4 inspect the actual output
record. The goal's port is always zero. The complete native continuation,
its normal regulator and original stopped equations are constructed. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.propDecidable

def outputIndex (access : Bool) : Fin 3 := if access then 2 else 1

def returned (access : Bool) (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  if (h.val 0).2 = Sum.inl (outputIndex access) then after access else before access

theorem returned_measurable (access : Bool) : Measurable (returned access) := by
  unfold returned
  exact Measurable.ite (measurableSet_eq_fun
    (((measurable_pi_apply 0).comp measurable_subtype_coe).snd) measurable_const)
    measurable_const measurable_const

theorem returned_bounds (access : Bool) (h : FiniteActionHistory (Fin 3)) (i : Fin 3) :
    0 ≤ returned access h i ∧ returned access h i ≤ 1 := by
  cases access <;> fin_cases i <;> dsimp [returned] <;> split_ifs <;>
    norm_num [before, after]

theorem returned_goal (access : Bool) (h : FiniteActionHistory (Fin 3)) :
    returned access h 0 = 0 := by
  cases access <;> dsimp [returned] <;> split_ifs <;> rfl

theorem amplitude_eq (access : Bool) (ε strength h : ℝ)
    (z : InstanceArguments 3 2 Unit Unit) :
    (mind access ε strength h).amplitude z = PageFamily.matrix ε := by
  cases access
  all_goals
    funext c j
    rcases c with c | (c | (c | c)) <;>
      simp [mind, baseMind, withDrive, A595Carried.Source.withAttention,
        A595Carried.Source.withOutput, A595Carried.Source.withGain, data,
        A595Carried.Nonidentification.data, RationalMind.toInstance, PageFamily.matrix]
    all_goals split_ifs <;> norm_num

def constantNoise (access : Bool) (ε strength h : ℝ) :
    ConstantInstanceNoise (mind access ε strength h) :=
  ⟨PageFamily.matrix ε, amplitude_eq access ε strength h⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def world (access : Bool) (ε strength h : ℝ) :
    PrimitiveWorld μ ℱ (fun _ : Unit ↦ (mind access ε strength h).sensed) where
  emit _ hs _ _ := returned access (hs ())
  joint := by
    apply Measurable.of_eval
    intro a
    exact ((returned_measurable access).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  progressive := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact ((returned_measurable access).comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp
          (measurable_fst.comp measurable_snd))))
  common_bound := .of_forall fun _ _ _ ↦ ⟨1, by norm_num, fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (returned_bounds access _ i).1]
    exact (returned_bounds access _ i).2⟩
  nonnegative := fun _ _ _ _ i ↦ (returned_bounds access _ i).1
  off_sensed := by
    intro _ _ _ _ i hi
    have hs : (mind access ε strength h).sensed = {1, 2} := by cases access <;> rfl
    rw [hs] at hi
    have hi0 : i = 0 := by fin_cases i <;> simp_all
    subst i
    exact returned_goal access _

def primitive (access : Bool) {ε strength h : ℝ} (hε : 0 < ε) (hs : 0 < strength)
    (hh : 0 < h) (hh1 : h ≤ 1) : PrimitiveGroup μ ℱ Unit (fun _ ↦ 3) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) Coord where
  member _ := mind access ε strength h
  admission _ := hsAdmissionOfConstant (admitted access hε hs hh)
    (constantNoise access ε strength h)
  start _ _ := initial access h
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ initial_physical access hh1
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world access ε strength h

abbrev Native (access : Bool) {ε strength h : ℝ} (hε : 0 < ε) (hs : 0 < strength)
    (hh : 0 < h) (hh1 : h ≤ 1) (hB : BrownianFiltration μ ℱ B) :=
  (primitive access hε hs hh hh1).NativeContinuation hB

variable {access : Bool} {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native access hε hs hh hh1 hB}

theorem rawInput_bound (t : ℝ≥0) (ω : Ω) : ‖r.rawInput t ω ()‖ ≤ (1 : ℝ≥0) := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  change ‖returned access _ i‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (returned_bounds access _ i).1]
  exact (returned_bounds access _ i).2

variable [ℱ.IsRightContinuous]

def complete (L : r.Regulator) := A617Judgment.PreparedNative.complete L
  ⌈‖initial access h‖⌉₊ 1 (fun _ ↦ rfl) (fun t ω ↦ by
    simpa using rawInput_bound (r := r) t ω)

omit [ℱ.IsRightContinuous] in
theorem ordinaryFloor (L : r.Regulator) :
    CountableContinuationRepair.OrdinaryFloor (complete L) () where
  activity _ := rfl
  other c hc := by
    change (if mindFloor c then some 0 else none) = none
    rw [hc]
    rfl
  upper _ := rfl

end
end MindFormal.A640ImaginedGoal
