import MindFormal.Example.Coholding.CH1.InitialRead
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete CH1 section 5 witnesses. The only stochastic input is the
completed independent Brownian ground. The measurable successful event,
native selections, returned action, changing values/gain and reversal are
all conclusions for the two original own-run histories. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def nativeInputs (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) (t : ℝ) : Fin 3 → ℝ :=
  let X := (run joint e he G hG).supportHistory ω
  assembledInputs (mind joint epsilon epsilon_positive epsilon_admissible e).drift
    (X.input t) (X.pulse t) (X.state t)

theorem native_inputs_eq (joint : Bool) (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (ht : 0 < (t:ℝ)) :
    nativeInputs joint e he G hG ω t = currentInputs joint epsilon (actualState joint e he G hG ω t) := by
  dsimp only [nativeInputs]
  rw [assembled_inputs_explicit,native_input_right joint e he G hG ω hω t ht,
    (native_short_window joint epsilon epsilon_positive epsilon_admissible e he G hG ω).2.2 t t.property,
    held_mode_value]
  rfl

/-- Every item here is about the fixed full two-value CH1 constructor.
Closeness and good native behavior are outputs, not parameters of a law. -/
structure FamilyFacts (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  admitted : ∀ joint, InstanceAdmission (mind joint epsilon epsilon_positive epsilon_admissible e)
  rates : ∀ joint, (mind joint epsilon epsilon_positive epsilon_admissible e).η 0 = 1 ∧
    (mind joint epsilon epsilon_positive epsilon_admissible e).η 1 = 2
  noise_rows : ∀ joint z c, (∑ j, ((mind joint epsilon epsilon_positive epsilon_admissible e).amplitude z c j)^2) =
    match c with | .inr (.inr (.inr _)) => 0 | _ => e^2
  own : ∀ joint, (run joint e he G hG).own.data.toPhysicalNoiseData.Good ω
  distance : Close e he G hG ω
  drivers : ∀ joint, ∀ t : ℝ≥0, t ≤ finiteHorizon → ∀ c,
    |((run joint e he G hG).supportHistory ω).driver t c| < noiseAllowance
  zero_rows : ∀ joint i, i = 0 ∨ i = 1 → ∀ j, mindRelation (actualState joint e he G hG ω 0) i j = 0
  zero_values : ∀ joint i b, mindValue (actualState joint e he G hG ω 0) i b () = 0
  initial_native : ∀ joint c, ((((run joint e he G hG).supportHistory ω).native finiteHorizon c).search 0).event = some (0,0)
  later_silence : ∀ joint c k, 0 < k →
    ((((run joint e he G hG).supportHistory ω).native finiteHorizon c).search k).event = none
  focus : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
    ((run joint e he G hG).supportHistory ω).pulse t = holdingFocus
  action : ∀ joint k, ((((run joint e he G hG).supportHistory ω).toFinite finiteHorizon).coupledHistory false).val.val k =
    if k = 0 then (0,Sum.inl 0) else emptyActionSlot (Fin 3)
  received : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
    ((run joint e he G hG).supportHistory ω).input t =
      ![if 0 < (t:ℝ) then (epsilon:ℝ) else (epsilon:ℝ)-(epsilon:ℝ)^2,if joint then (epsilon:ℝ) else 0,0]
  held : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ), ∀ i, joint = true ∨ i = 0 →
    1/20 < mindActivity (actualState joint e he G hG ω t) i
  initial_cost : 0 < nativeTarget true e he G hG ω 0 ∧
    nativeTarget true e he G hG ω 0 < nativeTarget false e he G hG ω 0
  early_cost : nativeTarget true e he G hG ω earlyTime < nativeTarget false e he G hG ω earlyTime
  target_positive : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ), 0 < (t:ℝ) →
    0 < nativeTarget joint e he G hG ω t
  link_margin :
    |mindRelation (actualState true e he G hG ω crossTime) 0 1-(3/40)*(epsilon:ℝ)| ≤ (10:ℝ)^26*(epsilon:ℝ)^2 ∧
    |fullCutoff epsilon (actualState true e he G hG ω crossTime) (actualState false e he G hG ω crossTime)-
      (103/4000)*(epsilon:ℝ)| ≤ (10:ℝ)^26*(epsilon:ℝ)^2 ∧
    0 < fullCutoff epsilon (actualState true e he G hG ω crossTime) (actualState false e he G hG ω crossTime) ∧
    fullCutoff epsilon (actualState true e he G hG ω crossTime) (actualState false e he G hG ω crossTime) <
      mindRelation (actualState true e he G hG ω crossTime) 0 1
  indispensable : nativeTarget false e he G hG ω crossTime < nativeTarget true e he G hG ω crossTime ∧
    normalizedTarget 1 ((epsilon:ℝ)/6)
      (deleteInput (nativeInputs true e he G hG ω crossTime) 0
        (mindActivity (actualState true e he G hG ω crossTime) 1)
        (mindRelation (actualState true e he G hG ω crossTime) 0 1)) 0 < nativeTarget false e he G hG ω crossTime
  sustained_help : ∀ t : HorizonTime (finiteHorizon:ℝ), (crossTime:ℝ) ≤ t →
    nativeTarget false e he G hG ω t < nativeTarget true e he G hG ω t
  recovery : mindActivity (actualState true e he G hG ω earlyTime) 0 <
      mindActivity (actualState false e he G hG ω earlyTime) 0 ∧
    mindActivity (actualState false e he G hG ω lateTime) 0 <
      mindActivity (actualState true e he G hG ω lateTime) 0 ∧
    |(mindActivity (actualState true e he G hG ω lateTime) 0-
      mindActivity (actualState false e he G hG ω lateTime) 0)-198*(epsilon:ℝ)^2/505| ≤ 2*errorCap
  values_move : 0 < mindValue (actualState true e he G hG ω lateTime) 0 0 () ∧
    mindValue (actualState true e he G hG ω lateTime) 0 0 () < mindValue (actualState true e he G hG ω lateTime) 0 1 ()
  gain_moves : nativeGain true e he G hG ω lateTime < nativeGain true e he G hG ω 0
  value_drive : (epsilon:ℝ)+(epsilon:ℝ)^2 <
    drive epsilon epsilon 1 (mindValue (actualState true e he G hG ω lateTime) 0)

/-- Arbitrary positive failure allowance; the positive common noise
amplitude is constructed. Both runs use the original Brownian ground. -/
def ActiveFamilyCertificate (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ 0 < G.μ.real good ∧ 1-ζ ≤ G.μ.real good ∧
    ∀ ω ∈ good, FamilyFacts (noiseSize ζ) (noise_size_positive hζ hζ1) G hG ω

theorem active_family {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ActiveFamilyCertificate ζ hζ hζ1 G hG := by
  obtain ⟨good,hm,hp,hgood⟩ := paired_reference_event hζ hζ1 G hG
  let e := noiseSize ζ
  have he : 0 < e := noise_size_positive hζ hζ1
  refine ⟨good,hm,by linarith,hp,?_⟩
  intro ω hω
  have hg := hgood ω hω
  have hc : Close e he G hG ω := fun joint ↦ (hg joint).2.1
  have ho (joint) := (hg joint).1
  have hep : (0:ℝ) < (earlyTime:ℝ) := by norm_num [earlyTime,epsilon]
  have hcp : (0:ℝ) < (crossTime:ℝ) := by norm_num [crossTime,epsilon]
  refine {
    admitted := fun joint ↦ admission joint epsilon epsilon_positive epsilon_admissible he
    rates := fun joint ↦ ⟨(exact_coefficients joint epsilon epsilon_positive epsilon_admissible e 0 0).1,
      (exact_coefficients joint epsilon epsilon_positive epsilon_admissible e 0 0).2.1⟩
    noise_rows := fun joint z c ↦ squared_row joint epsilon epsilon_positive epsilon_admissible e z c
    own := ho
    distance := hc
    drivers := fun joint ↦ (hg joint).2.2
    zero_rows := ?_
    zero_values := ?_
    initial_native := fun joint c ↦ native_initial joint epsilon epsilon_positive epsilon_admissible e he G hG ω c
    later_silence := fun joint ↦ (native_short_window joint epsilon epsilon_positive epsilon_admissible e he G hG ω).2.1
    focus := ?_
    action := fun joint ↦ action_history joint epsilon epsilon_positive epsilon_admissible e he G hG ω
    received := fun joint t ↦ actual_input joint epsilon epsilon_positive epsilon_admissible e he G hG ω (ho joint) t t.property
    held := fun joint t i hi ↦ actual_held joint e he G hG ω (hc joint) t i hi
    initial_cost := initial_actual_cost e he G hG ω ho
    early_cost := ?_
    target_positive := ?_
    link_margin := cutoff_crossing e he G hG ω hc
    indispensable := ?_
    sustained_help := ?_
    recovery := activity_recovery e he G hG ω hc
    values_move := (values_actually_change e he G hG ω hc).2
    gain_moves := gain_actually_changes e he G hG ω (ho true) hc
    value_drive := learned_values_affect_drive e he G hG ω hc }
  · intro joint i hi j
    change mindRelation (((run joint e he G hG).supportHistory ω).state 0) i j = 0
    rw [physicalGlobal_state_zero]
    rcases hi with rfl | rfl
    · exact (initial_rows joint epsilon).1 j
    · exact (initial_rows joint epsilon).2.1 j
  · intro joint i b
    change mindValue (((run joint e he G hG).supportHistory ω).state 0) i b () = 0
    rw [physicalGlobal_state_zero]
    exact (initial_rows joint epsilon).2.2.2.2.2 i b ()
  · intro joint t
    rw [(native_short_window joint epsilon epsilon_positive epsilon_admissible e he G hG ω).2.2 t t.property,
      held_mode_value]
  · rw [native_target_eq true e he G hG ω (ho true) earlyTime hep,
      native_target_eq false e he G hG ω (ho false) earlyTime hep]
    exact early_target_cost e he G hG ω hc
  · intro joint t ht
    rw [native_target_eq joint e he G hG ω (ho joint) t ht]
    exact receiver_targets_positive e he G hG ω hc t joint
  · rw [native_target_eq true e he G hG ω (ho true) crossTime hcp,
      native_target_eq false e he G hG ω (ho false) crossTime hcp,
      native_inputs_eq true e he G hG ω (ho true) crossTime hcp]
    exact indispensable_cross_link e he G hG ω hc
  · intro t ht
    have htp : (0:ℝ) < t := lt_of_lt_of_le hcp ht
    rw [native_target_eq true e he G hG ω (ho true) t htp,
      native_target_eq false e he G hG ω (ho false) t htp]
    exact sustained_target_help e he G hG ω hc t ht

end
end MindFormal.CoholdingCH1
