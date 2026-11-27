import MindFormal.Chapters.Ch10.L82.NGNegativeReference
import MindFormal.Run.FullReferenceEvent
import MindFormal.Equations.BoxCoefficients

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! A strictly positive constant-noise member chosen after the finite
reference. Noise amplitude is an independent primitive, so its selection
cannot change the reference, gain, delivery, values, reads or return map. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

def quietParameters (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ) :
    PageFamily.Parameters 6 :=
  { parameters ε hε with s := σ, s_pos := hσ }

def quietMind (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ) :=
  PageFamily.mind (quietParameters ε hε σ hσ)

theorem quiet_admission (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ) :
    InstanceAdmission (quietMind ε hε σ hσ) :=
  PageFamily.admission (quietParameters ε hε σ hσ)

theorem quiet_drift (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ) :
    (quietMind ε hε σ hσ).drift=(mind ε hε).drift := rfl

theorem quiet_reads (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ) :
    (quietMind ε hε σ hσ).reads=(mind ε hε).reads := rfl

/-- All 54 nontrace innovations remain strictly positive. The six
traces still obey D4 without direct noise. -/
theorem quiet_required_rows (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (z : InstanceArguments 6 2 Unit Unit) :
    (∀ i j,0<(quietMind ε hε σ hσ).amplitude z (.inl (i,j)) (.inl (i,j))) ∧
    (∀ i,0<(quietMind ε hε σ hσ).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i b a,0<(quietMind ε hε σ hσ).amplitude z
      (.inr (.inr (.inl (i,b,a)))) (.inr (.inr (.inl (i,b,a))))) ∧
    (∀ i l j,(quietMind ε hε σ hσ).amplitude z (.inr (.inr (.inr (i,l)))) j=0) := by
  have hp := PageFamily.noise_positive (quietParameters ε hε σ hσ) z
  exact ⟨hp.2.1,hp.1,hp.2.2,fun _ _ _ ↦ rfl⟩

/-- The full scalar quadratic-variation bound is valid globally, before
all reference tubes and all native histories. -/
theorem quiet_loading (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (z : InstanceArguments 6 2 Unit Unit) (c : Coord) :
    ∑ j,(quietMind ε hε σ hσ).amplitude z c j^2 ≤ σ^2 := by
  rcases c with c | (c | (c | c)) <;>
    simp [quietMind,quietParameters,PageFamily.mind,PageFamily.matrix,sq_nonneg]

variable {Ω : Type*} [MeasurableSpace Ω]

def quietWorld (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (duration : ℝ) :
    ConstructedWorld (quietMind ε hε σ hσ) G where
  world := (world ε hε G 0 1 duration).world
  causal := (world ε hε G 0 1 duration).causal
  nonnegative := (world ε hε G 0 1 duration).nonnegative
  off_sensed := (world ε hε G 0 1 duration).off_sensed

def quietExperiment (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (duration : ℝ) : StateExperiment Ω 6 2 Unit Unit Coord :=
  { PageFamily.experimentWorld (quietParameters ε hε σ hσ) G hG H
      (quietWorld ε hε σ hσ G duration) with
    start := ⟨fun _ ↦ start,measurable_const⟩
    start_sq := by
      change MemLp (fun _ : Ω ↦ start.val) 2 G.μ
      let := G.probability
      exact memLp_const _ }

theorem quiet_start (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (duration : ℝ) (ω : Ω) :
    ((quietExperiment ε hε σ hσ G hG H duration).supportHistory ω).state 0=start.val := by
  rw [physicalGlobal_state_zero]
  rfl

theorem quiet_initial_event (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (duration : ℝ) (ω : Ω) (c : Bool) :
    let P := (quietExperiment ε hε σ hσ G hG H duration).supportHistory ω
    ((P.native H c).search 0).event=some (0,checkPort) := by
  dsimp only
  exact initial_native_check ε hε _ rfl rfl H c

theorem quiet_short_input (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : (H:ℝ)<1/5) (duration : ℝ) (ω : Ω)
    (hω : let E := quietExperiment ε hε σ hσ G hG H duration
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
    let P := (quietExperiment ε hε σ hσ G hG H duration).supportHistory ω
    P.input t=(omissionReference ε hε duration).input t := by
  dsimp only
  rw [reference_short_input ε hε H hH 0 1 duration t ht,
    physicalGlobal_input_eq _ H t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1,short_history ε hε _ rfl rfl rfl H hH false]
  change (if (quietExperiment ε hε σ hσ G hG H duration).own.data.toPhysicalNoiseData.Good ω
    then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

theorem quiet_short_mode (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : (H:ℝ)<1/5) (duration : ℝ) (ω : Ω)
    (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
    let P := (quietExperiment ε hε σ hσ G hG H duration).supportHistory ω
    P.pulse t=(omissionReference ε hε duration).pulse t := by
  dsimp only
  funext i
  rw [short_focus ε hε _ rfl rfl rfl H hH t ht i,
    short_focus ε hε _ rfl rfl rfl H hH t ht i]

/-- Exact native agreement on this refractory prefix pays both integrated
discrepancies with zero. It is proved for the actual returned-input world. -/
theorem quiet_zero_discrepancies (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : (H:ℝ)<1/5) (duration : ℝ) (ω : Ω)
    (hω : let E := quietExperiment ε hε σ hσ G hG H duration
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (H:ℝ)) :
    let P := (quietExperiment ε hε σ hσ G hG H duration).supportHistory ω
    (∫ s in (0:ℝ)..(t:ℝ),‖P.input s-(omissionReference ε hε duration).input s‖)=0 ∧
    (∫ s in (0:ℝ)..(t:ℝ),‖P.pulse s-(omissionReference ε hε duration).pulse s‖)=0 := by
  dsimp only
  constructor
  · trans ∫ _s in (0:ℝ)..(t:ℝ),(0:ℝ)
    · apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [quiet_short_input ε hε σ hσ G hG H hH duration ω hω s
        ⟨hs.1,hs.2.trans t.property.2⟩,sub_self,norm_zero]
    · simp
  · trans ∫ _s in (0:ℝ)..(t:ℝ),(0:ℝ)
    · apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      dsimp only
      rw [quiet_short_mode ε hε σ hσ G hG H hH duration ω s
        ⟨hs.1,hs.2.trans t.property.2⟩,sub_self,norm_zero]
    · simp

end
end MindFormal.Logic.L82.NG1
