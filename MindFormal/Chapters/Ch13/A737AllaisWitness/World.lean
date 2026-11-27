import MindFormal.Chapters.Ch13.A737AllaisWitness.Mind

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The questionnaire world on the original ground, the prepared group and the
complete native experiment. The world reads only strictly earlier acts. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice A630TwoRaces
open scoped NNReal

variable {c : Cal} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ}

theorem emitInput_bounds (F : Facts c) {ε : ℝ} (he : 0 ≤ ε) {t : ℝ} (ht : 0 ≤ t)
    (h : FiniteActionHistory (Fin 16)) (i : Fin 16) :
    0 ≤ emitInput c ε t h i ∧ emitInput c ε t h i ≤ 5 + 2 * ε ∧
    |emitInput c ε t h i - ubar c t i| ≤ 2 * ε := by
  have hu := ubar_bounds F ht i
  have hp := (pulseReturn_bounds ports he 5 t h).1 i
  have hb : 0 ≤ (if i ∈ ports then ε else 0) ∧ (if i ∈ ports then ε else 0) ≤ ε := by
    split_ifs <;> constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩ <;> unfold emitInput
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

theorem emitInput_norm (F : Facts c) {ε : ℝ} (he : 0 ≤ ε) {t : ℝ} (ht : 0 ≤ t)
    (h : FiniteActionHistory (Fin 16)) : ‖emitInput c ε t h‖ ≤ 5 + 2 * ε := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i ↦ ?_
  have hh := emitInput_bounds F he ht h i
  rw [Real.norm_eq_abs, abs_of_nonneg hh.1]; exact hh.2.1

/-- The questionnaire world. -/
def world (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    PrimitiveWorld μ ℱ (fun _ : Unit ↦ (mindOf F he hs).sensed) where
  emit t h _ := fun _ i ↦ emitInput c ε t (h ()) i
  joint := by
    have hpair : Measurable fun p : ℝ≥0 × (ActionHistories Unit (fun _ ↦ 16) × Ω) ↦
        ((p.1 : ℝ), (p.2.1 ()).val) :=
      (measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp measurable_snd.fst))
    have hpul := (pulseReturn_measurable ports ε 5).comp hpair
    apply Measurable.of_eval; intro _
    apply measurable_pi_iff.mpr; intro i
    exact (((ubar_measurable F i).comp (measurable_coe_nnreal_real.comp measurable_fst)).add
      measurable_const).add ((measurable_pi_apply i).comp hpul)
  progressive := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    have hpair : Measurable fun p : Iic T × (ActionHistories Unit (fun _ ↦ 16) × Ω) ↦
        (((p.1 : ℝ≥0) : ℝ), (p.2.1 ()).val) :=
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp measurable_snd.fst))
    have hpul := (pulseReturn_measurable ports ε 5).comp hpair
    apply Measurable.of_eval; intro _
    apply measurable_pi_iff.mpr; intro i
    exact (((ubar_measurable F i).comp (measurable_coe_nnreal_real.comp
      (measurable_subtype_coe.comp measurable_fst))).add measurable_const).add
      ((measurable_pi_apply i).comp hpul)
  common_bound := .of_forall fun _ h _ ↦ ⟨5 + 2 * ε, by linarith, fun t _ ↦ by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun _ ↦ ?_
    exact emitInput_norm F he.le t.coe_nonneg _⟩
  nonnegative t h _ := fun _ i ↦ (emitInput_bounds F he.le t.coe_nonneg _ i).1
  off_sensed _ _ _ _ i hi := absurd (Finset.mem_univ i) hi

/-- The prepared group: one mind, its prepared entering state, released clocks. -/
def group (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    PrimitiveGroup μ ℱ Unit (fun _ ↦ 16) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      (PageFamily.Coord 16) where
  member _ := mindOf F he hs
  admission _ := hsAdmissionOfConstant (DescriptionFamily.admission _ false true)
    (DescriptionFamily.constantNoise _ false true)
  start _ _ := startState c
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ startState_physical F
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world F he hs

variable [ℱ.IsRightContinuous] (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

def continuation (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) F he hs) hB :=
  Classical.choice ((group F he hs).exists_native_continuation hB hnull)

def regulator (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    (continuation hB hnull F he hs).Regulator :=
  Classical.choice ((continuation hB hnull F he hs).exists_regulator hnull)

/-- The complete native experiment of the prepared questionnaire. -/
def experiment (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    CompleteExperiment (A := Unit) (N := fun _ ↦ 16) (n := fun _ ↦ 2) (V := fun _ ↦ Unit)
      (Λ := fun _ ↦ Unit) hB :=
  A617Judgment.PreparedNative.complete (regulator hB hnull F he hs) ⌈‖startState c‖⌉₊
    ⌈5 + 2 * ε⌉₊ (fun _ ↦ rfl) (fun t _ ↦ (emitInput_norm F he.le t.coe_nonneg _).trans
      (Nat.le_ceil _))

theorem experiment_input (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) (t : ℝ≥0) (ω : Ω) :
    ∃ h : FiniteActionHistory (Fin 16),
      (experiment hB hnull F he hs).observed.input t ω () = emitInput c ε t h :=
  ⟨_, rfl⟩

theorem experiment_initial (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    ∀ᵐ ω ∂μ, (experiment hB hnull F he hs).observed.path () 0 ω = startState c :=
  (continuation hB hnull F he hs).initial.mono fun _ h ↦ h ()

theorem experiment_floor (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    CountableContinuationRepair.OrdinaryFloor (experiment hB hnull F he hs) () := by
  refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  intro c' hc
  change (if mindFloor c' then some 0 else none) = none
  rw [hc]
  rfl

theorem experiment_member (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    (experiment hB hnull F he hs).observed.member () = mindOf F he hs := rfl

theorem experiment_release (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) (ω : Ω)
    (b : Bool) : (experiment hB hnull F he hs).observed.release () ω b = 0 := rfl

end
end MindFormal.A737AllaisWitness
