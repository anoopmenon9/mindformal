import MindFormal.Example.Coholding.CH1.OrderRuns
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1 section2: associate activity has no unconditional direction for
the COMPLETE current crossing test. These are opposed local dependencies,
not a comparison theorem for entire policies. The prepared original runs
have native IV/V, full moving writers, positive noise, and returned input. -/
namespace MindFormal.CoholdingCH1.Order
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def associateQ (feedback joint high : Bool) : Coord → ℚ
  | .inl (i,j) => if joint then
      if feedback then
        if i = 0 ∧ j = 1 then 1/100 else
        if i = 0 ∧ j = 2 then 1 else
        if i = 2 ∧ j = 0 then 3/20 else 0
      else if i = 0 ∧ j = 1 then 3/20 else
        if i = 2 ∧ j = 2 then 1 else 0
    else 0
  | .inr (.inl i) => if i = 0 then 1/10 else
      if joint then if i = 1 then 1/10 else if high then 1/50 else 1/100 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => if i = 0 then 1/10 else
      if joint then if i = 1 then 1/10 else 1/100 else 0

def associateState (feedback joint high : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ associateQ feedback joint high c, by
    constructor
    · intro i; fin_cases i <;> cases joint <;> cases high <;>
        norm_num [mindActivity, associateQ]
    · intro i l; fin_cases i <;> cases joint <;> norm_num [mindTrace, associateQ]⟩

def associatePreparation (feedback joint high : Bool) : Preparation where
  state := associateState feedback joint high
  input := ![1,0,0]
  input_nonnegative := by intro i; fin_cases i <;> norm_num
  input_bound := by intro i; fin_cases i <;> norm_num
  initial := {
    activity := by norm_num [mindActivity, associateState, associateQ]
    maximal := by
      intro i; fin_cases i <;> cases joint <;> cases high <;>
        norm_num [mindActivity, associateState, associateQ]
    values := by intro i b; norm_num [mindValue, associateState, associateQ] }

def singlePreparation : Preparation := associatePreparation false false false

def associateCases : Option (Bool × Bool) → Preparation
  | none => singlePreparation
  | some (feedback, high) => associatePreparation feedback true high

def staticTarget (P : Preparation) (i : Fin 3) : ℝ :=
  normalizedTarget 1 ((scale:ℝ)/6)
    (assembledInputs (instance_ true 1).drift P.input (heldMode (some 0)) P.state.val) i

/-- All deterministic input terms are evaluated, including full residue,
attention, every incoming relation, and the complete normalizing pool. -/
theorem associate_inputs (feedback joint high : Bool) (e : ℝ) :
    assembledInputs (instance_ true e).drift
      (associatePreparation feedback joint high).input (heldMode (some 0))
      (associatePreparation feedback joint high).state.val =
    if joint then
      if feedback then ![1+1/10000+1/100000+1/1000+(if high then 1/50 else 1/100),
        1/100000, 3/200+1/1000000]
      else ![1+1/10000+1/100000+3/200, 1/100000,
        (if high then 1/50 else 1/100)+1/1000000]
    else ![1+1/10000+1/100000,0,0] := by
  ext i
  fin_cases i <;> cases feedback <;> cases joint <;> cases high <;>
    norm_num [assembledInputs, rawInput, EquationInstance.drift, instance_,
      RationalMind.toInstance, data, CoholdingCH1.data, CoholdingCH1.drive,
      associatePreparation, associateState, associateQ, scale, heldMode,
      mindActivity, mindRelation, mindValue, mindTrace, Saturation.magnitude,
      Saturation.ratio, Fin.sum_univ_three, positivePartTransform, oneContentDriftData]

/-- The four strict signs are rational inequalities in the full target,
not approximate trajectories or a disabled-writer scalar model. -/
theorem associate_signs :
    staticTarget (associatePreparation true true false) 0 < staticTarget singlePreparation 0 ∧
    staticTarget singlePreparation 0 < staticTarget (associatePreparation true true true) 0 ∧
    staticTarget singlePreparation 0 < staticTarget (associatePreparation false true false) 0 ∧
    staticTarget (associatePreparation false true true) 0 < staticTarget singlePreparation 0 := by
  simp only [staticTarget, singlePreparation, associate_inputs]
  norm_num [normalizedTarget, pool, scale, Fin.sum_univ_three]

theorem associate_target_positive (k : Option (Bool × Bool)) :
    0 < staticTarget (associateCases k) 0 := by
  cases k with
  | none =>
    simp only [associateCases, staticTarget, singlePreparation, associate_inputs]
    norm_num [normalizedTarget, pool, scale, Fin.sum_univ_three]
  | some p =>
    rcases p with ⟨feedback, high⟩
    cases feedback <;> cases high <;>
      simp only [associateCases, staticTarget, associate_inputs] <;>
      norm_num [normalizedTarget, pool, scale, Fin.sum_univ_three]

/-- Within each opposed pair ONLY the shared associate activity changes.
Relations, traces, vector values, both held items and external input match. -/
theorem associate_only_change (feedback : Bool) :
    mindActivity (associateState feedback true false).val 2 = 1/100 ∧
    mindActivity (associateState feedback true true).val 2 = 1/50 ∧
    ∀ c, c ≠ .inr (.inl 2) →
      (associateState feedback true false).val c = (associateState feedback true true).val c := by
  refine ⟨by norm_num [mindActivity, associateState, associateQ],
    by norm_num [mindActivity, associateState, associateQ], ?_⟩
  intro c hc
  rcases c with ij | (i | (iba | il))
  · rfl
  · fin_cases i <;> simp_all [associateState, associateQ]
  · rfl
  · rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Full source scope: opposed CURRENT crossing dependencies in admitted
native minds. The public parameters are only a completed Brownian ground
and a positive amplitude; every successful native/read condition is derived. -/
def AssociateCertificate (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : Prop :=
  InstanceAdmission (instance_ true e) ∧
  (∀ feedback, mindRelation (associateState feedback true false).val 0 1 > 0) ∧
  (∀ feedback, ∀ high, ∀ i : Fin 3, i = 0 ∨ i = 1 →
    1/20 < mindActivity (associateState feedback true high).val i) ∧
  (∀ feedback, mindActivity (associateState feedback true false).val 2 <
      mindActivity (associateState feedback true true).val 2 ∧
    ∀ c, c ≠ .inr (.inl 2) →
      (associateState feedback true false).val c = (associateState feedback true true).val c) ∧
  ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real good = 1 ∧
    ∀ ω ∈ good,
      (∀ k, (run (associateCases k) e he G hG).own.data.toPhysicalNoiseData.Good ω) ∧
      (∀ k c, ((((run (associateCases k) e he G hG).supportHistory ω).native horizon c).search 0).event = some (0,0)) ∧
      (∀ k, ∀ t ∈ Icc (0:ℝ) horizon,
        ((run (associateCases k) e he G hG).supportHistory ω).pulse t = heldMode (some 0) ∧
        ((run (associateCases k) e he G hG).supportHistory ω).input t =
          fun i ↦ (associateCases k).input i + if i = 0 ∧ 0 < t then (scale:ℝ)^2 else 0) ∧
      (∀ k, 0 < actualTarget (associateCases k) e he G hG ω 0 0) ∧
      actualTarget (associatePreparation true true false) e he G hG ω 0 0 <
        actualTarget singlePreparation e he G hG ω 0 0 ∧
      actualTarget singlePreparation e he G hG ω 0 0 <
        actualTarget (associatePreparation true true true) e he G hG ω 0 0 ∧
      actualTarget singlePreparation e he G hG ω 0 0 <
        actualTarget (associatePreparation false true false) e he G hG ω 0 0 ∧
      actualTarget (associatePreparation false true true) e he G hG ω 0 0 <
        actualTarget singlePreparation e he G hG ω 0 0

theorem associate_certificate (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : AssociateCertificate e he G hG := by
  have ha : ∀ᵐ ω ∂G.μ, ∀ k, ω ∈ good (associateCases k) e he G hG :=
    ae_all_iff.mpr fun k ↦ physicalBrownian_good_ae (run (associateCases k) e he G hG).own.data.toPhysicalNoiseData
  let g : Set Ω := {ω | ∀ k, ω ∈ good (associateCases k) e he G hG}
  have hm : MeasurableSet g := by
    convert MeasurableSet.iInter (fun k ↦ good_measurable (associateCases k) e he G hG) using 1
    ext ω
    simp [g]
  have hp : G.μ.real g = 1 := by
    let := G.probability
    rw [measureReal_congr (ae_eq_univ.mpr ha)]
    simp
  refine ⟨admission true he, ?_, ?_, ?_, g, hm, hp, ?_⟩
  · intro feedback; cases feedback <;> norm_num [mindRelation, associateState, associateQ]
  · intro feedback high i hi; rcases hi with rfl | rfl <;>
      norm_num [mindActivity, associateState, associateQ]
  · intro feedback
    obtain ⟨hl, hh, hc⟩ := associate_only_change feedback
    exact ⟨by rw [hl, hh]; norm_num, hc⟩
  · intro ω hω
    have hread (k : Option (Bool × Bool)) :
        actualTarget (associateCases k) e he G hG ω 0 0 = staticTarget (associateCases k) 0 := by
      rw [initial_target (associateCases k) e he G hG ω (hω k)]
      rfl
    refine ⟨hω, fun k c ↦ initial (associateCases k) e he G hG ω c,
      fun k t ht ↦ ⟨(short_window (associateCases k) e he G hG ω).2 t ht,
        received (associateCases k) e he G hG ω (hω k) t ht⟩,
      fun k ↦ ?_, ?_⟩
    · rw [hread]; exact associate_target_positive k
    · have h0 := hread none
      have h1 := hread (some (true,false))
      have h2 := hread (some (true,true))
      have h3 := hread (some (false,false))
      have h4 := hread (some (false,true))
      simp only [associateCases] at h0 h1 h2 h3 h4
      rw [h0, h1, h2, h3, h4]
      exact associate_signs

end
end MindFormal.CoholdingCH1.Order
