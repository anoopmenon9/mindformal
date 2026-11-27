import MindFormal.Example.OmissionTests.TC7Mind
import MindFormal.Run.ChapterBundles
import MindFormal.Run.ReceiptTiming.World
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction.Source
noncomputable section
open Set MeasureTheory OmissionTests
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Equal positive deficits leave the unequal receiver-rate turn visible.
Every compensating column is retained in the actual initial state. -/
def deficit (D : ℝ) (i : Fin 6) : ℝ := if i<2 then D else 0
def perturbation (D : ℝ) (i j : Fin 6) : ℝ :=
  twoColumnDeficit tc7Levels 2 3 (deficit D i) j
def referenceState (D t : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  tc7State 1 (1/2) tc7Levels tc7Drives (perturbation D) t

theorem perturbation_cancels (D : ℝ) (i : Fin 6) :
    ∑ j,perturbation D i j*tc7Levels j=0 :=
  twoColumnDeficit_cancels tc7Levels 2 3 _ (tc7Levels_properties.1 3).ne'

section Rates
variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)

/-- The learned source-report outputs use the permitted zero action
threshold. Their activities and all live value contributions still decide
qualification; IV retains the original strict awareness/attention margins. -/
def mind (noise : ℝ) : EquationInstance 6 1 Unit Unit Unit :=
  { tc7Instance hν hlam ε hε noise with
    reads := { (tc7Instance hν hlam ε hε noise).reads with actionBar := 0 } }

theorem admission {noise : ℝ} (hn : 0 < noise) :
    InstanceAdmission (mind hν hlam ε hε noise) := by
  have h := tc7_admission hν hlam ε hε hn
  cases h
  constructor <;> assumption

/-- The complete S11 reference uses the already admitted shared residue.
Only the compensated initial rows change; no writer is disabled. -/
def reference (D noise : ℝ) (H : ℝ≥0) :
    LearningReference (mind hν hlam ε hε noise).drift H := by
  apply tc7Reference _ H 1 ε hε tc7Levels tc7Drives (heldMode (some 0)) (perturbation D)
  · exact fun i ↦ (tc7Levels_properties.1 i).le
  · simpa [mind,tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance] using
      tc7Levels_properties.2.2.2.1
  · exact perturbation_cancels D
  · intro i
    simpa [mind,tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance] using
      (tc7_denominator i).ne'
  · rfl
  · intro r
    simp [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · simpa [mind,tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance] using
      (tc7Residue_spec ε).2.2.1
  · intro i
    simp [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,heldMode,tc7Drives,
      EquationInstance.drift,eq_comm]
  · intro z
    simp [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · ext b
    simp [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · ext b
    simp [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro i
    simp only [heldMode]
    split_ifs <;> simp

theorem reference_path (D noise : ℝ) (H : ℝ≥0) (t : HorizonTime (H:ℝ)) :
    (reference hν hlam ε hε D noise H).path t=referenceState D t := by
  change tc7State 1 (↑(1/2:ℚ)) tc7Levels tc7Drives (perturbation D) t=_
  norm_num [referenceState]

end Rates

/-- Ordinary initial context storage, independent of protocol dose. The
bias changes one signed relation and leaves activities and traces physical. -/
def initial (D θ : ℝ) : PhysicalState 6 1 Unit Unit :=
  ⟨fun c ↦ referenceState D 0 c+(if c=Sum.inl (4,5) then θ else 0),by
    constructor
    · intro i
      change 0 ≤ tc7Levels i+(if Sum.inr (Sum.inl i)=Sum.inl (4,5) then θ else 0)
      simpa using (tc7Levels_properties.1 i).le
    · intro i l
      change 0 ≤ tc7Levels i+(if Sum.inr (Sum.inr (Sum.inr (i,l)))=Sum.inl (4,5) then θ else 0)
      simpa using (tc7Levels_properties.1 i).le⟩

theorem initial_bias (D θ : ℝ) : mindRelation (initial D θ).val 4 5=
    mindRelation (referenceState D 0) 4 5+θ := by
  simp [initial,mindRelation]

theorem initial_distance (D θ : ℝ) : ‖(initial D θ).val-referenceState D 0‖ ≤ |θ| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg θ)).mpr
  intro c
  change ‖referenceState D 0 c+(if c=Sum.inl (4,5) then θ else 0)-referenceState D 0 c‖ ≤ |θ|
  split_ifs <;> simp [Real.norm_eq_abs]

theorem initial_measurable {Ω : Type*} [MeasurableSpace Ω] (D : ℝ)
    {θ : Ω → ℝ} (hθ : Measurable θ) : Measurable (fun ω ↦ initial D (θ ω)) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro c
  change Measurable (fun ω ↦ referenceState D 0 c+(if c=Sum.inl (4,5) then θ ω else 0))
  split_ifs <;> fun_prop

/-- Known source-question input, opened only after the complete acquisition
prefix. Its callback receives the world's own strictly past native records. -/
def queryInput (H : ℝ≥0) (f : ℝ × FiniteActionHistory (Fin 6) → Fin 6 → ℝ)
    (h : ℝ × FiniteActionHistory (Fin 6)) : Fin 6 → ℝ :=
  if h.1 ≤ H then 0 else f h

theorem queryInput_measurable (H : ℝ≥0)
    {f : ℝ × FiniteActionHistory (Fin 6) → Fin 6 → ℝ} (hf : Measurable f) :
    Measurable (queryInput H f) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const hf

variable {Ω : Type*} [MeasurableSpace Ω]
  {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)

def world (noise : ℝ) (H : ℝ≥0)
    (f : ℝ × FiniteActionHistory (Fin 6) → Fin 6 → ℝ) (hf : Measurable f)
    (U : ℝ) (hU : 0 ≤ U) (hfb : ∀ h i,0 ≤ f h i ∧ f h i ≤ U)
    (G : EquationGround Ω Unit) : ConstructedWorld (mind hν hlam ε hε noise) G :=
  ReceiptTiming.boundedHistoryWorld _ G rfl (queryInput H f) (queryInput_measurable H hf)
    U hU (by
      intro h i
      unfold queryInput
      split_ifs
      · exact ⟨le_rfl,hU⟩
      · exact hfb h i)

def experiment (D noise : ℝ) (hn : 0 < noise) (H : ℝ≥0)
    (f : ℝ × FiniteActionHistory (Fin 6) → Fin 6 → ℝ) (hf : Measurable f)
    (U : ℝ) (hU : 0 ≤ U) (hfb : ∀ h i,0 ≤ f h i ∧ f h i ≤ U)
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (θ : Ω → ℝ) (hθ : Measurable[G.filtration 0] θ) :
    AdmittedExperiment Ω 6 1 Unit Unit Unit where
  mind := mind hν hlam ε hε noise
  admission := admission hν hlam ε hε hn
  constant := ⟨fun c _ ↦ noise*(match c with | .inr (.inr (.inr _)) => 0 | _ => 1),by
    intro z
    ext c j
    rcases c with c | (c | (c | c)) <;>
      simp [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance]⟩
  ground := G
  completed := hG
  world := world hν hlam ε hε noise H f hf U hU hfb G
  start := ⟨fun ω ↦ initial D (θ ω),by
    let : MeasurableSpace Ω := G.filtration 0
    exact measurable_subtype_coe.comp (initial_measurable D hθ)⟩

theorem required_noise (noise : ℝ) (hn : 0 < noise) (z : InstanceArguments 6 1 Unit Unit) :
    let I := mind hν hlam ε hε noise
    (∀ i j,0 < I.amplitude z (.inl (i,j)) ()) ∧
    (∀ i,0 < I.amplitude z (.inr (.inl i)) ()) ∧
    (∀ i,0 < I.amplitude z (.inr (.inr (.inl (i,0,())))) ()) ∧
    (∀ i,I.amplitude z (.inr (.inr (.inr (i,())))) ()=0) := by
  simp [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,hn]

end
end MindFormal.A617Transaction.Source
