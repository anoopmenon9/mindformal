import MindFormal.Example.CompanionExchange.World
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A674GeneralNoise.Contract

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

def exchangeGroup {ε : ℝ} {K : Fin 2 → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hK : ∀ j, K j ∈ Icc (0 : ℝ) 1) :
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) PairSource where
  member j := pairMind j ε
  admission j := hsAdmissionOfConstant (pairAdmission j hε) (pairNoise j ε)
  start := fun _ _ ↦ entering.val
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun _ ↦ .of_forall fun _ ↦ entering.property
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := exchangeWorld μ ℱ hε.le hε1 hK

variable {ε : ℝ} {K : Fin 2 → ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}

theorem actual_stream (t H : ℝ≥0) (ht : t ≤ H) (ω : Ω) :
    r.rawInput t ω = exchangeWord ε K t
      (fun j ↦ actionPast t (r.records H ω j false).val) := by
  simpa only [exchangeGroup, exchangeWorld, A695GamesRoles.causalWorld,
    PrimitiveWorld.read, id_eq] using r.rawInput_horizon ht ω

theorem native_input_bound (t : ℝ≥0) (ω : Ω) (j : Fin 2) :
    ‖r.rawInput t ω j‖ ≤ (1 : ℝ≥0) := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (r.rawInput_nonnegative t ω j i),
    actual_stream t t le_rfl ω]
  exact (exchangeWord_bounds hε.le hε1 hK t _ j i).2

variable [ℱ.IsRightContinuous]

/-- A global native group is obtained before any successful request,
noise event or finite enclosure is considered. -/
theorem native_exists {ε : ℝ} {K : Fin 2 → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hK : ∀ j, K j ∈ Icc (0 : ℝ) 1) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB,
      Nonempty r.Regulator := by
  obtain ⟨r⟩ := (exchangeGroup hε hε1 hK).exists_native_continuation hB hnull
  exact ⟨r, r.exists_regulator hnull⟩

def completeExchange (L : r.Regulator) :
    CompleteExperiment (A := Fin 2) (N := fun _ ↦ 4) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete L (fun _ ↦ ⌈‖entering.val‖⌉₊)
    1 (fun _ _ ↦ rfl) (fun t ω j ↦ by
      simpa using (native_input_bound (r := r) t ω j))

theorem exchange_floor (L : r.Regulator) :
    A674GeneralNoise.FloorOnly (completeExchange L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

end
end MindFormal.CompanionExchange
