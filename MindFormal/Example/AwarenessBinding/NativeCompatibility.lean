import MindFormal.Example.AwarenessBinding.ActivityEnclosure
import MindFormal.Example.AwarenessBinding.PreActBounds
import MindFormal.Run.SupportRecords
set_option linter.style.header false
set_option linter.style.whitespace false

/-! WE1's original native experiment, including the returned input and both
moving writers, on the constructed three-innovation event. -/
namespace MindFormal.AwarenessBinding
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete pre-act writers satisfy the printed strict faces. -/
theorem writer_refinement (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω)
    (boxes : ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox 0 1 1 (10*epsilon) (10*epsilon)
        (((experiment G hG).supportHistory ω).state t))
    (inputs : ∀ t ∈ Icc (0:ℝ) 1, ((experiment G hG).supportHistory ω).input t 0 = 1)
    (noise : ∀ t ∈ Icc (0:ℝ) 1, ∀ c,
      |((experiment G hG).supportHistory ω).driver t.toNNReal c| < epsilon) :
    ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).state t wCoord| < (31/10)*epsilon ∧
      |((experiment G hG).supportHistory ω).state t vCoord| < (21/10)*epsilon := by
  let R := (experiment G hG).supportHistory ω
  have heps := epsilon_pos
  intro t ht
  have hw := R.coord_bound wCoord rfl ht.1 (K := (21/10)*epsilon) (by
    intro s hs
    change |assembledDrift mind.drift (R.input s) (R.pulse s) (R.state s) wCoord| ≤ _
    exact relation_pre_cap (R.state s) (boxes s ⟨hs.1.le,hs.2.le.trans ht.2⟩)
      (R.input s) (R.pulse s) (inputs s ⟨hs.1.le,hs.2.le.trans ht.2⟩) (R.pulse_mem s))
  have hv := R.coord_bound vCoord rfl ht.1 (K := (11/10)*epsilon) (by
    intro s hs
    change |assembledDrift mind.drift (R.input s) (R.pulse s) (R.state s) vCoord| ≤ _
    exact value_pre_cap (R.state s) (boxes s ⟨hs.1.le,hs.2.le.trans ht.2⟩)
      (R.input s) (R.pulse s) (inputs s ⟨hs.1.le,hs.2.le.trans ht.2⟩))
  have hw0 : R.state 0 wCoord = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hv0 : R.state 0 vCoord = 0 := by rw [physicalGlobal_state_zero]; rfl
  rw [hw0,sub_zero] at hw
  rw [hv0,sub_zero] at hv
  constructor
  · nlinarith [noise t ht wCoord,ht.2]
  · nlinarith [noise t ht vCoord,ht.2]

/-- Every field describes the same original own run. The event theorem below
constructs these fields from admission and completed Brownian ground alone. -/
structure NativeCompatibility (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) : Prop where
  own_good : (experiment G hG).own.data.toPhysicalNoiseData.Good ω
  initial : ((experiment G hG).supportHistory ω).state 0 = 0
  released : ∀ c, (((experiment G hG).supportHistory ω).native 1 c).release 0 = 0
  box : ∀ t ∈ Icc (0:ℝ) 1,
    InCorridorBox 0 1 1 (10*epsilon) (10*epsilon)
      (((experiment G hG).supportHistory ω).state t)
  innovation : ∀ t ∈ Icc (0:ℝ) 1, ∀ c,
    |((experiment G hG).supportHistory ω).driver t.toNNReal c| < epsilon
  activity_strict : ∀ t ∈ Icc (0:ℝ) 1,
    ((experiment G hG).supportHistory ω).state t xCoord < 1
  trace_strict : ∀ t ∈ Icc (0:ℝ) 1,
    ((experiment G hG).supportHistory ω).state t rCoord < 1
  writers_strict : ∀ t ∈ Icc (0:ℝ) 1,
    |((experiment G hG).supportHistory ω).state t wCoord| < (31/10)*epsilon ∧
    |((experiment G hG).supportHistory ω).state t vCoord| < (21/10)*epsilon
  no_V : ∀ k, ((((experiment G hG).supportHistory ω).native 1 false).search k).event = none
  no_V_record : ∀ k, (experiment G hG).supportRecord 1 false k ω = emptyActionSlot (Fin 1)
  input_one : ∀ t ∈ Icc (0:ℝ) 1, ((experiment G hG).supportHistory ω).input t 0 = 1
  comparison : ∀ t ∈ Icc (0:ℝ) 1,
    |((experiment G hG).supportHistory ω).state t xCoord-reference t| ≤ 16*epsilon
  attention_above : ∀ t : ℝ, (-1:ℝ) < mind.reads.attention
    (physicalReadState 0 (((experiment G hG).supportHistory ω).realPath t))
  early_unaware : ∀ t ∈ Icc (0:ℝ) (1/4),
    ((experiment G hG).supportHistory ω).state t xCoord < 1/10
  first_IV : ∃ t ∈ Ioo (1/4:ℝ) 1,
    ((((experiment G hG).supportHistory ω).native 1 true).search 0).event = some (t,0) ∧
    (experiment G hG).supportRecord 1 true 0 ω = (t,Sum.inl 0) ∧
    ((experiment G hG).supportHistory ω).state t xCoord = 1/10 ∧
    mind.reads.attention (physicalReadState 0
      (((experiment G hG).supportHistory ω).realPath t)) = 1/10 ∧
    (∀ s ∈ Ico (0:ℝ) t, ((experiment G hG).supportHistory ω).state s xCoord < 1/10)

theorem native_compatibility_of_box (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (good : (experiment G hG).own.data.toPhysicalNoiseData.Good ω)
    (boxes : ∀ t ∈ Icc (0:ℝ) 1,
      InCorridorBox 0 1 1 (10*epsilon) (10*epsilon)
        (((experiment G hG).supportHistory ω).state t))
    (noise : ∀ t ∈ Icc (0:ℝ) 1, ∀ c,
      |((experiment G hG).supportHistory ω).driver t.toNNReal c| < epsilon) :
    NativeCompatibility G hG ω := by
  let R := (experiment G hG).supportHistory ω
  have nx : ∀ t ∈ Icc (0:ℝ) 1, |R.driver t.toNNReal xCoord| ≤ epsilon :=
    fun t ht ↦ (noise t ht xCoord).le
  have values : ∀ t ∈ Icc (0:ℝ) 1, |R.state t vCoord| ≤ 10*epsilon := by
    intro t ht
    simpa [mindValue] using (boxes t ht).2.2.2 0 0 ()
  have hn := no_action G hG ω nx values
  have hu := input_one G hG ω good hn
  have hc := activity_near_reference G hG ω nx (fun t ht ↦
    target_near_quarter G hG ω t (boxes t ht) (hu t ht))
  obtain ⟨t,ht,he,hx,hy,hbefore,hearly⟩ := first_focus G hG ω hc
  have record : (experiment G hG).supportRecord 1 true 0 ω = (t,Sum.inl 0) := by
    rw [StateExperiment.support_record_eq]
    simp only [NNReal.coe_one]
    rw [he]
    rfl
  refine {
    own_good := good
    initial := by rw [physicalGlobal_state_zero]; rfl
    released := fun c ↦ (R.native 1 c).initial_release
    box := boxes
    innovation := noise
    activity_strict := ?_
    trace_strict := ?_
    writers_strict := writer_refinement G hG ω boxes hu noise
    no_V := hn
    no_V_record := ?_
    input_one := hu
    comparison := hc
    attention_above := ?_
    early_unaware := hearly
    first_IV := ⟨t,ht,he,record,hx,hy,hbefore⟩ }
  · intro s hs
    have h := activity_bound G hG ω nx s hs
    norm_num [epsilon] at h
    linarith
  · intro s hs
    have h := trace_bound G hG ω nx s hs
    norm_num [epsilon] at h
    linarith
  · intro k
    rw [StateExperiment.support_record_eq]
    simp only [NNReal.coe_one]
    rw [hn k]
    rfl
  · intro s
    rw [attention_eq]
    have hp : 0 ≤ R.state s xCoord := (R.realPath s).property.1 0
    change (-1:ℝ) < R.state s xCoord
    linarith

/-- WE1, at epsilon=10^-6: the exact admitted own-noise mind has positive
mass of native awareness-bound first focuses, with no V through one. -/
theorem native_compatibility_event (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-6*Real.exp (-8/(25*epsilon^2)) ≤ G.μ.real good ∧
      0 < G.μ.real good ∧ ∀ ω ∈ good, NativeCompatibility G hG ω := by
  obtain ⟨good,hm,hp,hg⟩ := positive_box_event G hG
  refine ⟨good,hm,hp,success_pos.trans_le hp,?_⟩
  intro ω hω
  exact native_compatibility_of_box G hG ω (hg ω hω).1
    (fun t ht ↦ (hg ω hω).2 t ht |>.1)
    (fun t ht ↦ (hg ω hω).2 t ht |>.2)

end
end MindFormal.AwarenessBinding
