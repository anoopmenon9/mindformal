import MindFormal.Example.Coholding.CH1.DeliveryOrder
import MindFormal.Example.Coholding.CH1.MovingCutoff
import MindFormal.Example.Coholding.CH1.CurrentPool
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1 section 3, first obstruction. A nonprimary load changes the
complete current cutoff across the same positive link, at identical full
physical state, separate residuals, gain, receiver drive and incoming-row
writer. This is an original native mind, not a held-row scalar comparison.
The negative conclusion concerns a clock based on that information alone;
it makes no claim about solvability of a fully specified input calendar. -/
namespace MindFormal.CoholdingCH1.Obstruction
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open MindFormal.CoholdingCH1.Order

def stateQ (joint : Bool) : Coord → ℚ
  | .inl (i,j) => if joint then
      if i = 0 ∧ j = 1 then 20 else if i = 1 ∧ j = 0 then 10 else 0
    else 0
  | .inr (.inl i) => if i = 0 ∨ joint ∧ i = 1 then 1/10 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => if i = 0 ∨ joint ∧ i = 1 then 1/10 else 0

def preparedState (joint : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ stateQ joint c, by
    constructor
    · intro i; fin_cases i <;> cases joint <;> norm_num [mindActivity, stateQ]
    · intro i l; fin_cases i <;> cases joint <;> norm_num [mindTrace, stateQ]⟩

def preparation (joint high : Bool) : Preparation where
  state := preparedState joint
  input := ![1,0,if joint ∧ high then 5 else 0]
  input_nonnegative := by intro i; fin_cases i <;> split_ifs <;> norm_num
  input_bound := by intro i; fin_cases i <;> split_ifs <;> norm_num
  initial := {
    activity := by norm_num [mindActivity, preparedState, stateQ]
    maximal := by intro i; fin_cases i <;> cases joint <;> norm_num [mindActivity, preparedState, stateQ]
    values := by intro i b; norm_num [mindValue, preparedState, stateQ] }

def inputs (joint high : Bool) (e : ℝ) : Fin 3 → ℝ :=
  assembledInputs (instance_ true e).drift (preparation joint high).input
    (heldMode (some 0)) (preparedState joint).val

theorem inputs_eq (joint high : Bool) (e : ℝ) :
    inputs joint high e =
      if joint then ![3+1/10000+1/100000,1+1/100000,if high then 5 else 0]
      else ![1+1/10000+1/100000,0,0] := by
  ext i
  fin_cases i <;> cases joint <;> cases high <;>
    norm_num [inputs, assembledInputs, rawInput, EquationInstance.drift, instance_,
      RationalMind.toInstance, Order.data, CoholdingCH1.data, CoholdingCH1.drive,
      preparation, preparedState, stateQ, scale, heldMode, mindActivity,
      mindRelation, mindValue, mindTrace, Saturation.magnitude,
      Saturation.ratio, Fin.sum_univ_three, positivePartTransform, oneContentDriftData]

def currentCutoff (high : Bool) (e : ℝ) : ℝ :=
  cutoff 1 (inputs false false e) (inputs true high e) 0
    (mindActivity (preparedState true).val 1) (mindRelation (preparedState true).val 0 1)

/-- The full cutoff, including all three counted inputs, moves past20. -/
theorem cutoff_straddles (e : ℝ) :
    0 < currentCutoff false e ∧ currentCutoff false e < 20 ∧
      20 < currentCutoff true e := by
  norm_num [currentCutoff, inputs_eq, cutoff, restPool, Fin.sum_univ_three,
    Fin.sum_univ_succ, preparedState, stateQ, mindActivity, mindRelation]

theorem signs (e : ℝ) :
    normalizedTarget 1 ((scale:ℝ)/6) (inputs false false e) 0 <
      normalizedTarget 1 ((scale:ℝ)/6) (inputs true false e) 0 ∧
    normalizedTarget 1 ((scale:ℝ)/6) (inputs true true e) 0 <
      normalizedTarget 1 ((scale:ℝ)/6) (inputs false false e) 0 ∧
    ∀ joint high, 0 < normalizedTarget 1 ((scale:ℝ)/6) (inputs joint high e) 0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [inputs_eq, normalizedTarget, pool, scale, Fin.sum_univ_three]
  · norm_num [inputs_eq, normalizedTarget, pool, scale, Fin.sum_univ_three]
  · intro joint high; cases joint <;> cases high <;>
      norm_num [inputs_eq, normalizedTarget, pool, scale, Fin.sum_univ_three]

theorem primary_unchanged (e : ℝ) (b : Fin 2) :
    (instance_ true e).drift.reward (preparation true false).input b =
      (instance_ true e).drift.reward (preparation true true).input b := by
  rw [separate_delivery, separate_delivery]
  fin_cases b <;> rfl

theorem residuals_unchanged (e : ℝ) :
    assembledResidual (instance_ true e).drift (preparation true false).input
      (preparedState true).val =
    assembledResidual (instance_ true e).drift (preparation true true).input
      (preparedState true).val := by
  funext a b
  simp only [assembledResidual, primary_unchanged]

/-- The clock information deliberately includes the ENTIRE state, both
separate TD residuals, full nonlinear gain and complete receiver-row writer.
Only the missing received load can distinguish these two preparations. -/
def information (e : ℝ) (high : Bool) :
    State × (Unit → Fin 2 → ℝ) × ℝ × (Fin 3 → ℝ) :=
  ((preparedState true).val,
    assembledResidual (instance_ true e).drift (preparation true high).input
      (preparedState true).val,
    fullGain (instance_ true e).drift (preparation true high).input (preparedState true).val,
    fun j ↦ assembledDrift (instance_ true e).drift (preparation true high).input
      (heldMode (some 0)) (preparedState true).val (.inl (0,j)))

theorem information_unchanged (e : ℝ) : information e false = information e true := by
  have hr := residuals_unchanged e
  have hg : fullGain (instance_ true e).drift (preparation true false).input
      (preparedState true).val = fullGain (instance_ true e).drift
      (preparation true true).input (preparedState true).val := by
    simp only [fullGain, hr]
  have hw (j : Fin 3) : assembledDrift (instance_ true e).drift
      (preparation true false).input (heldMode (some 0)) (preparedState true).val (.inl (0,j)) =
      assembledDrift (instance_ true e).drift (preparation true true).input
        (heldMode (some 0)) (preparedState true).val (.inl (0,j)) := by
    simp only [assembledDrift, hr]
    rfl
  exact congrArg (fun r ↦ ((preparedState true).val,r))
    (congrArg₂ Prod.mk hr (congrArg₂ Prod.mk hg (funext hw)))

/-- Even the complete instantaneous receiver writer, full state and gain
cannot classify help at the current calendar time without the missing pool
load. The separate first-time obstruction is proved in CutoffTimes. -/
theorem no_current_classifier (e : ℝ) :
    ¬ ∃ clock : (State × (Unit → Fin 2 → ℝ) × ℝ × (Fin 3 → ℝ)) → ℝ,
      ∀ high, (clock (information e high) ≤ 0 ↔ currentCutoff high e < 20) := by
  rintro ⟨clock, hc⟩
  have hl := (hc false).mpr (cutoff_straddles e).2.1
  rw [information_unchanged] at hl
  have hh := (hc true).mp hl
  linarith [(cutoff_straddles e).2.2]

variable {Ω : Type*} [MeasurableSpace Ω]

def Certificate (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : Prop :=
  InstanceAdmission (instance_ true e) ∧
  information e false = information e true ∧
  (∀ b, (instance_ true e).drift.reward (preparation true false).input b =
    (instance_ true e).drift.reward (preparation true true).input b) ∧
  0 < currentCutoff false e ∧ currentCutoff false e < 20 ∧ 20 < currentCutoff true e ∧
  (¬ ∃ clock : (State × (Unit → Fin 2 → ℝ) × ℝ × (Fin 3 → ℝ)) → ℝ,
      ∀ high, (clock (information e high) ≤ 0 ↔ currentCutoff high e < 20)) ∧
  (∀ i : Fin 3, i = 0 ∨ i = 1 → 1/20 < mindActivity (preparedState true).val i) ∧
  (preparation true false).state = (preparation true true).state ∧
  (preparation true false).input 2 < (preparation true true).input 2 ∧
  ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real good = 1 ∧ ∀ ω ∈ good,
    (∀ joint high, (run (preparation joint high) e he G hG).own.data.toPhysicalNoiseData.Good ω) ∧
    (∀ joint high c,
      ((((run (preparation joint high) e he G hG).supportHistory ω).native horizon c).search 0).event = some (0,0)) ∧
    (∀ joint high, ∀ t ∈ Icc (0:ℝ) horizon,
      ((run (preparation joint high) e he G hG).supportHistory ω).pulse t = heldMode (some 0) ∧
      ((run (preparation joint high) e he G hG).supportHistory ω).input t =
        fun i ↦ (preparation joint high).input i + if i = 0 ∧ 0 < t then (scale:ℝ)^2 else 0) ∧
    (∀ joint high, 0 < actualTarget (preparation joint high) e he G hG ω 0 0) ∧
    actualTarget (preparation false false) e he G hG ω 0 0 <
      actualTarget (preparation true false) e he G hG ω 0 0 ∧
    actualTarget (preparation true true) e he G hG ω 0 0 <
      actualTarget (preparation false false) e he G hG ω 0 0

theorem certificate (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : Certificate e he G hG := by
  let good : Set Ω := {ω | ∀ joint high, ω ∈ Order.good (preparation joint high) e he G hG}
  have hm : MeasurableSet good := by
    convert MeasurableSet.iInter (fun joint : Bool ↦ MeasurableSet.iInter
      (fun high : Bool ↦ good_measurable (preparation joint high) e he G hG)) using 1
    ext ω; simp only [mem_iInter, mem_ofPred_eq, good]
  have ha : ∀ᵐ ω ∂G.μ, ω ∈ good := ae_all_iff.mpr fun joint ↦
    ae_all_iff.mpr fun high ↦ physicalBrownian_good_ae
      (run (preparation joint high) e he G hG).own.data.toPhysicalNoiseData
  have hp : G.μ.real good = 1 := by
    let := G.probability
    have hae : good =ᵐ[G.μ] univ := by
      filter_upwards [ha] with ω hω
      exact propext ⟨fun _ ↦ mem_univ _, fun _ ↦ hω⟩
    rw [measureReal_congr hae]; simp
  refine ⟨Order.admission true he, information_unchanged e, primary_unchanged e,
    (cutoff_straddles e).1, (cutoff_straddles e).2.1, (cutoff_straddles e).2.2,
    no_current_classifier e, ?_, rfl, by norm_num [preparation], good, hm, hp, ?_⟩
  · intro i hi; rcases hi with rfl | rfl <;> norm_num [preparedState, stateQ, mindActivity]
  · intro ω hω
    have ht (joint high : Bool) : actualTarget (preparation joint high) e he G hG ω 0 0 =
        normalizedTarget 1 ((scale:ℝ)/6) (inputs joint high e) 0 := by
      rw [initial_target (preparation joint high) e he G hG ω (hω joint high)]; rfl
    refine ⟨hω, fun joint high c ↦ initial (preparation joint high) e he G hG ω c,
      fun joint high t htime ↦ ⟨(short_window (preparation joint high) e he G hG ω).2 t htime,
        received (preparation joint high) e he G hG ω (hω joint high) t htime⟩, ?_, ?_, ?_⟩
    · intro joint high; rw [ht]; exact (signs e).2.2 joint high
    · rw [ht, ht]; exact (signs e).1
    · rw [ht, ht]; exact (signs e).2.1

end
end MindFormal.CoholdingCH1.Obstruction
