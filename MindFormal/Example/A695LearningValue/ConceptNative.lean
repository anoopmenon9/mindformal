import MindFormal.Example.A695LearningValue.ConceptWorld
import MindFormal.Example.A695LearningValue.ValueNative
import MindFormal.Run.A695LearningValue.ConstantRows

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}

def group {noise : ℝ} (hn : 0 < noise) (side : Fin 2) :
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      Sources where
  member _ := mind noise
  admission _ := hsAdmissionOfConstant (admitted hn) (constantNoise noise)
  start := fun _ _ ↦ start side
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun _ ↦ .of_forall fun _ ↦ start_physical side
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := world μ ℱ side

variable {noise : ℝ} {hn : 0 < noise} {side : Fin 2}
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn side) hB}

theorem actual_stream (t H : ℝ≥0) (ht : t ≤ H) (ω : Ω) :
    r.rawInput t ω = word side t (fun a ↦ actionPast t (r.records H ω a false).val) := by
  simpa only [group, world, PrimitiveWorld.read, id_eq] using r.rawInput_horizon ht ω

theorem input_initial {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 8) (ω : Ω) (a : Fin 2) :
    r.rawInput t ω a = initialInput side := by
  rw [actual_stream t t le_rfl ω]
  exact word_initial side ht _ a

theorem input_bound (t : ℝ≥0) (ω : Ω) (a : Fin 2) (i : Fin 4) :
    r.rawInput t ω a i ≤ 3 := by
  rw [actual_stream t t le_rfl ω]
  exact (word_bounds side t _ a i).2

theorem start_norm (side : Fin 2) : ‖start side‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    rintro (ij | (i | (⟨i, b, t⟩ | ⟨i, l⟩))) <;>
      simp only [start] <;> (try split_ifs) <;> norm_num
  · have hh := norm_le_pi_norm (start side) (.inr (.inl 0))
    simpa [start] using hh

omit mΩ in
theorem start_level (side : Fin 2) :
    startLevel (fun _ : Ω ↦ start side) = fun _ ↦ 1 := by
  funext ω
  apply (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr
  norm_num [start_norm]

variable [ℱ.IsRightContinuous]

def complete (L : r.Regulator) :
    CompleteExperiment (A := Fin 2) (N := fun _ ↦ 4) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete L (fun _ ↦ 1) 3
    (fun _ ω ↦ congrFun (start_level (Ω := Ω) side) ω)
    (by
      intro t ω a
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (r.rawInput_nonnegative t ω a i)]
      exact input_bound t ω a i)

theorem floor_only (L : r.Regulator) : A674GeneralNoise.FloorOnly (complete L) := by
  constructor
  · intro a i; rfl
  · intro a c; rfl
  · intro a i j; rfl
  · intro a i b v; rfl

theorem constant_innovations (L : r.Regulator) : ∀ᵐ ω ∂μ, ∀ a c t, t ≤ (1 : ℝ≥0) →
    CompleteProjection.coordinateInnovation (complete L) a c t ω =
      ∑ j, noise * data.loading c j * (B j t ω - B j 0 ω) := by
  exact ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun c ↦
    constant_coordinate (complete L) a c (fun j ↦ noise * data.loading c j)
      (fun _ _ ↦ rfl) 1

set_option maxHeartbeats 800000 in
-- Resolve the dependent complete-run window against the original finite source rows.
theorem constant_window_innovations (L : r.Regulator) : ∀ᵐ ω ∂μ, ∀ k a c t,
    t ≤ (1 : ℝ≥0) → t ≤ ((complete L).equations.window k).time ω →
    GivenCompleteHistory.innovation (complete L) k a c ω t =
      ∑ j, noise * data.loading c j * (B j t ω - B j 0 ω) := by
  filter_upwards [constant_innovations L,
    ae_all_iff.mpr (fun k : ℕ ↦ CompleteProjection.window_innovation (complete L) k)]
      with ω hc hw k a c t ht htwin
  have htk := htwin.trans (((complete L).equations.window k).time_le ω)
  have hh := hw k a t htk c
  rw [min_eq_left htwin] at hh
  simpa only [GivenCompleteHistory.innovation, Real.toNNReal_coe] using
    hh.symm.trans (hc a c t ht)

/-- Both continuations are constructed from the same finite Brownian
ground, so their nonzero original relation innovations agree. -/
theorem native_exists (hn : 0 < noise) (side : Fin 2) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation (group hn side) hB, Nonempty r.Regulator :=
  A595Trade.tradeGroup_native_exists hB hnull (group hn side)

end
end MindFormal.A695LearningValue.Concept
