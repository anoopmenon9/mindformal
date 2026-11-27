import MindFormal.Chapters.Ch14.RV1Completion.Records
import MindFormal.Chapters.Ch14.RV1Completion.Static
import MindFormal.Chapters.Ch14.ReceptionExtension.Family
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Static comparison and native observation limits are kept at their
respective scopes. The installed positive-noise family supplies the native
counterpair; no noiseless static comparison is asserted to satisfy C2. -/
namespace MindFormal.RV1Completion
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

def receptionField (γ ε h : ℝ) : ℝ :=
  assembledDrift (ReceptionExtension.mind γ ε h).drift
    ReceptionExtension.inputAfter ReceptionExtension.firstFocus ReceptionExtension.start.val
    (.inr (.inl 1))

/-- Same original complete preparation and full pool, evaluated at the
source's new input. These are exact I coefficients, not slopes of paths.
All targets are active and all activities interior in both probes. -/
theorem native_field_contrast (ε h : ℝ) :
    receptionField (3/5) ε h ≠ receptionField (4/5) ε h ∧
    (∀ i, 0 < mindActivity ReceptionExtension.start.val i) ∧
    (∀ γ ∈ ({3/5,4/5}:Set ℝ), ∀ i, 0 < normalizedTarget
      (ReceptionExtension.mind γ ε h).activity.σ
      (ReceptionExtension.mind γ ε h).activity.g
      (assembledInputs (ReceptionExtension.mind γ ε h).drift
        ReceptionExtension.inputAfter ReceptionExtension.firstFocus ReceptionExtension.start.val) i) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [receptionField,assembledDrift,normalizedTarget,pool,assembledInputs,rawInput,
      ReceptionExtension.mind,EquationInstance.drift,RationalMind.toInstance,positivePartTransform,oneContentDriftData,
      ReceptionExtension.data,ReceptionExtension.drive,ReceptionExtension.mass,ChoicePreparations.Cycle.mass,
      Saturation.ratio,ReceptionExtension.inputAfter,ReceptionExtension.firstFocus,ReceptionExtension.start,
      mindRelation,mindActivity,mindTrace,mindValue,Fin.sum_univ_succ]
  · intro i
    norm_num [mindActivity,ReceptionExtension.start,ReceptionExtension.data]
  · intro γ hγ i
    rcases hγ with rfl | rfl <;> fin_cases i <;>
      norm_num [normalizedTarget,pool,assembledInputs,rawInput,
        ReceptionExtension.mind,EquationInstance.drift,RationalMind.toInstance,positivePartTransform,oneContentDriftData,
        ReceptionExtension.data,ReceptionExtension.drive,ReceptionExtension.mass,ChoicePreparations.Cycle.mass,
        Saturation.ratio,ReceptionExtension.inputAfter,ReceptionExtension.firstFocus,ReceptionExtension.start,
        mindRelation,mindActivity,mindTrace,mindValue,Fin.sum_univ_succ]

/-- V in every static state/menu has identical thresholds and scores
for the two receptions; the native conditional field above still differs. -/
theorem native_static_equal (ε h : ℝ) :
    ∀ (s : PhysicalState 2 2 Unit Unit) (c : Bool) (menu : Finset (Fin 2)),
      staticCode menu ((ReceptionExtension.mind (3/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (3/5) ε h).reads.actionBar =
      staticCode menu ((ReceptionExtension.mind (4/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (4/5) ε h).reads.actionBar := by
  intros
  rfl

theorem native_minds_distinct (ε h : ℝ) :
    ReceptionExtension.mind (3/5) ε h ≠ ReceptionExtension.mind (4/5) ε h := by
  intro he
  apply (native_field_contrast ε h).1
  exact congrArg (fun I : EquationInstance 2 2 Unit Unit ReceptionExtension.Coord ↦
    assembledDrift I.drift ReceptionExtension.inputAfter ReceptionExtension.firstFocus
      ReceptionExtension.start.val (.inr (.inl 1))) he

def receptionStaticTable (γ ε h : ℝ) : Finset (Fin 2) → Fin 3 := fun menu ↦
  staticCode menu ((ReceptionExtension.mind γ ε h).reads.scores false ReceptionExtension.start)
    (ReceptionExtension.mind γ ε h).reads.actionBar

theorem no_field_calibration (ε h : ℝ) :
    ¬∃ recover : (Finset (Fin 2) → Fin 3) → ℝ,
      ∀ γ ∈ ({3/5,4/5}:Set ℝ), recover (receptionStaticTable γ ε h) = receptionField γ ε h := by
  rintro ⟨recover,hr⟩
  have ht : receptionStaticTable (3/5) ε h = receptionStaticTable (4/5) ε h := by
    funext menu
    exact native_static_equal ε h ReceptionExtension.start false menu
  exact (native_field_contrast ε h).1 ((hr (3/5) (by simp)).symm.trans
    ((congrArg recover ht).trans (hr (4/5) (by simp))))

/-- Different admitted complete minds, with no scale ambiguity required,
have equal actual old maximal kernel laws for every old-range protocol
and compatible preparation. Even every static V menu at every supplied
physical state agrees. The off-range I field separates them. -/
theorem native_counterpair {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (ε h : ℝ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω ReceptionExtension.Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (ReceptionExtension.mind 0 ε h) G)
    (X : EquationStart G 2 2 Unit Unit) (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ)
    (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (κ : Kernel (MaximalRecord 2 Unit H) Z) :
    let E := ReceptionExtension.experiment (3/5) ε h (by norm_num) hε hh G hG W X hX H
    let F := ReceptionExtension.experiment (4/5) ε h (by norm_num) hε hh G hG W X hX H
    InstanceAdmission (ReceptionExtension.mind (3/5) ε h) ∧
    InstanceAdmission (ReceptionExtension.mind (4/5) ε h) ∧
    ReceptionExtension.mind (3/5) ε h ≠ ReceptionExtension.mind (4/5) ε h ∧
    (∀ (s : PhysicalState 2 2 Unit Unit) (c : Bool) (menu : Finset (Fin 2)),
      staticCode menu ((ReceptionExtension.mind (3/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (3/5) ε h).reads.actionBar =
      staticCode menu ((ReceptionExtension.mind (4/5) ε h).reads.scores c s)
        (ReceptionExtension.mind (4/5) ε h).reads.actionBar) ∧
    receptionField (3/5) ε h ≠ receptionField (4/5) ε h ∧
    κ ∘ₘ G.μ.map (maximalRecord E H) = κ ∘ₘ G.μ.map (maximalRecord F H) := by
  dsimp only
  refine ⟨ReceptionExtension.admitted (by norm_num) hε hh,
    ReceptionExtension.admitted (by norm_num) hε hh,native_minds_distinct ε h,
    native_static_equal ε h,(native_field_contrast ε h).1,?_⟩
  exact (unscaled_old_kernel (3/5) ε h (by norm_num) hε hh G hG W X hX H old κ).trans
    (unscaled_old_kernel (4/5) ε h (by norm_num) hε hh G hG W X hX H old κ).symm

end
end MindFormal.RV1Completion
