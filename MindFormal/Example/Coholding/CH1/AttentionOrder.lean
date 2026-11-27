import MindFormal.Example.Coholding.CH1.AttentionRuns
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Opposed attention dependencies of the complete current crossing test.
Lowering only IV's threshold derives an increase from no initial focus to
receiver focus. Both comparison contexts retain the same physical state and
external input across that intervention, and the complete I--III/D4 mind. -/
namespace MindFormal.CoholdingCH1.Attention
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def base : ℚ := 1+Order.scale^2/10

def tilt (opposed : Bool) : ℚ :=
  if opposed then (2-base)*(base+Order.scale^2/2)/3
  else base*(base+Order.scale^2/2)

def preparedQ (opposed joint : Bool) : Coord → ℚ
  | .inl (i,j) =>
    if joint then
      if i = 0 ∧ j = 1 then (if opposed then 1/100 else 10*tilt false) else
      if opposed ∧ i = 0 ∧ j = 0 then -10*(tilt true+1/1000) else
      if i = 1 ∧ j = 0 then 10 else 0
    else if opposed ∧ i = 1 ∧ j = 0 then 20 else 0
  | .inr (.inl i) => if i = 0 ∨ joint ∧ i = 1 then 1/10 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => if i = 0 ∨ joint ∧ i = 1 then 1/10 else 0

def preparedState (opposed joint : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ preparedQ opposed joint c, by
    constructor
    · intro i; fin_cases i <;> cases joint <;> norm_num [mindActivity, preparedQ]
    · intro i l; fin_cases i <;> cases joint <;> norm_num [mindTrace, preparedQ]⟩

def preparation (opposed joint : Bool) : Order.Preparation where
  state := preparedState opposed joint
  input := ![1,0,0]
  input_nonnegative := by intro i; fin_cases i <;> norm_num
  input_bound := by intro i; fin_cases i <;> norm_num
  initial := {
    activity := by norm_num [mindActivity, preparedState, preparedQ]
    maximal := by intro i; fin_cases i <;> cases joint <;> norm_num [mindActivity, preparedState, preparedQ]
    values := by intro i b; norm_num [mindValue, preparedState, preparedQ] }

theorem complete_inputs (opposed joint enabled : Bool) (e : ℝ) :
    assembledInputs (Order.instance_ true e).drift (preparation opposed joint).input
      (heldMode (if enabled then some 0 else none)) (preparation opposed joint).state.val =
    if joint then
      ![(base:ℝ)+(if opposed then -(tilt true:ℝ) else (tilt false:ℝ))+
          (if enabled then (Order.scale:ℝ)^2 else 0), (base:ℝ), 0]
    else ![(base:ℝ)+(if enabled then (Order.scale:ℝ)^2 else 0),
      if opposed then 2 else 0, 0] := by
  ext i
  fin_cases i <;> cases opposed <;> cases joint <;> cases enabled <;>
    norm_num [assembledInputs, rawInput, EquationInstance.drift, Order.instance_,
      RationalMind.toInstance, Order.data, CoholdingCH1.data, CoholdingCH1.drive,
      preparation, preparedState, preparedQ, base, tilt, Order.scale, heldMode,
      mindActivity, mindRelation, mindValue, mindTrace, Saturation.magnitude,
      Saturation.ratio, Fin.sum_univ_three, positivePartTransform, oneContentDriftData]

def staticTarget (opposed joint enabled : Bool) (i : Fin 3) : ℝ :=
  normalizedTarget 1 ((Order.scale:ℝ)/6)
    (assembledInputs (Order.instance_ true 1).drift (preparation opposed joint).input
      (heldMode (if enabled then some 0 else none)) (preparation opposed joint).state.val) i

theorem static_target_eq (opposed joint enabled : Bool) (i : Fin 3) :
    staticTarget opposed joint enabled i =
      normalizedTarget 1 ((Order.scale:ℝ)/6)
        (if joint then
          ![(base:ℝ)+(if opposed then -(tilt true:ℝ) else (tilt false:ℝ))+
            (if enabled then (Order.scale:ℝ)^2 else 0), (base:ℝ), 0]
        else ![(base:ℝ)+(if enabled then (Order.scale:ℝ)^2 else 0),
          if opposed then 2 else 0, 0]) i := by
  unfold staticTarget
  rw [complete_inputs]

def Signs (gap : Bool → Bool → ℝ) : Prop :=
  0 < gap false false ∧ gap false true < 0 ∧ gap true false < 0 ∧ 0 < gap true true

theorem opposed_signs : Signs (fun opposed enabled ↦
    staticTarget opposed true enabled 0-staticTarget opposed false enabled 0) := by
  simp only [Signs, static_target_eq, Bool.false_eq_true, ite_false, ite_true]
  norm_num [normalizedTarget, pool, base, tilt, Order.scale, Fin.sum_univ_three]

theorem target_positive (opposed joint enabled : Bool) :
    0 < staticTarget opposed joint enabled 0 := by
  cases opposed <;> cases joint <;> cases enabled <;>
    simp only [static_target_eq] <;>
    norm_num [normalizedTarget, pool, base, tilt, Order.scale, Fin.sum_univ_three]

def cases_ (k : Bool × Bool × Bool) : Order.Preparation := preparation k.1 k.2.1

variable {Ω : Type*} [MeasurableSpace Ω]

def Certificate (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) : Prop :=
  (∀ enabled, InstanceAdmission (Order.instance_ enabled e)) ∧
  (Order.instance_ false e).drift = (Order.instance_ true e).drift ∧
  (Order.data true).attentionBar < (Order.data false).attentionBar ∧
  (∀ (z : PhysicalState 3 2 Unit Unit) (i : Fin 3), (Order.instance_ false e).reads.guards false z i =
    (Order.instance_ true e).reads.guards false z i) ∧
  (∀ opposed, 0 < mindRelation (preparedState opposed true).val 0 1) ∧
  (∀ opposed, ∀ i : Fin 3, i = 0 ∨ i = 1 →
    1/20 < mindActivity (preparedState opposed true).val i) ∧
  ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real good = 1 ∧ ∀ ω ∈ good,
    (∀ k : Bool × Bool × Bool, (run k.2.2 (cases_ k) e he G hG).own.data.toPhysicalNoiseData.Good ω) ∧
    (∀ k : Bool × Bool × Bool, ((((run k.2.2 (cases_ k) e he G hG).supportHistory ω).native Order.horizon false).search 0).event = some (0,0)) ∧
    (∀ k : Bool × Bool × Bool, ((run k.2.2 (cases_ k) e he G hG).supportHistory ω).pulse 0 =
      heldMode (if k.2.2 then some 0 else none)) ∧
    (∀ k : Bool × Bool × Bool, ∀ t ∈ Icc (0:ℝ) Order.horizon,
      ((run k.2.2 (cases_ k) e he G hG).supportHistory ω).input t =
        fun i ↦ (cases_ k).input i+if i = 0 ∧ 0 < t then (Order.scale:ℝ)^2 else 0) ∧
    (∀ k : Bool × Bool × Bool, 0 < actualTarget k.2.2 (cases_ k) e he G hG ω 0 0) ∧
    Signs (fun opposed enabled ↦
      actualTarget enabled (preparation opposed true) e he G hG ω 0 0-
        actualTarget enabled (preparation opposed false) e he G hG ω 0 0)

theorem certificate (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) : Certificate e he G hG := by
  have ha : ∀ᵐ ω ∂G.μ, ∀ k : Bool × Bool × Bool, ω ∈ good k.2.2 (cases_ k) e he G hG :=
    ae_all_iff.mpr fun k ↦ physicalBrownian_good_ae (run k.2.2 (cases_ k) e he G hG).own.data.toPhysicalNoiseData
  let g : Set Ω := {ω | ∀ k : Bool × Bool × Bool, ω ∈ good k.2.2 (cases_ k) e he G hG}
  have hm : MeasurableSet g := by
    convert MeasurableSet.iInter (fun k ↦ good_measurable k.2.2 (cases_ k) e he G hG) using 1
    ext ω; simp [g]
  have hp : G.μ.real g = 1 := by
    let := G.probability
    rw [measureReal_congr (ae_eq_univ.mpr ha)]; simp
  refine ⟨fun enabled ↦ Order.admission enabled he, rfl, ?_,
    fun z i ↦ action_guard false e z i, ?_, ?_, g, hm, hp, ?_⟩
  · norm_num [Order.data]
  · intro opposed
    cases opposed <;> norm_num [mindRelation, preparedState, preparedQ, tilt, base, Order.scale]
  · intro opposed i hi; rcases hi with rfl | rfl <;>
      norm_num [mindActivity, preparedState, preparedQ]
  · intro ω hω
    have hread (k : Bool × Bool × Bool) :
        actualTarget k.2.2 (cases_ k) e he G hG ω 0 0 = staticTarget k.1 k.2.1 k.2.2 0 := by
      rw [initial_target k.2.2 (cases_ k) e he G hG ω (hω k)]
      rfl
    refine ⟨hω, fun k ↦ action_initial k.2.2 (cases_ k) e he G hG ω,
      fun k ↦ focus_zero k.2.2 (cases_ k) e he G hG ω,
      fun k t ht ↦ received k.2.2 (cases_ k) e he G hG ω (hω k) t ht, ?_, ?_⟩
    · intro k
      rw [hread]
      exact target_positive k.1 k.2.1 k.2.2
    · have hh (opposed joint enabled : Bool) := hread (opposed,joint,enabled)
      simp only [cases_] at hh
      simp_rw [hh]
      exact opposed_signs

end
end MindFormal.CoholdingCH1.Attention
