import MindFormal.Example.A695GamesRoles.LearnerWorld
import MindFormal.Example.A695GamesRoles.LearnerPreparation
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A674GeneralNoise.Contract

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}

def group (K : ℕ) (hK : 0 < K) (arm : Bool) {epsilon : ℝ} (he : 0 < epsilon) :
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 7) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      Sources where
  member a := mind a K epsilon he
  admission a := hsAdmissionOfConstant (admitted a K he) (constantNoise a K epsilon he)
  start := fun a _ ↦ start arm a
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun a ↦ .of_forall fun _ ↦ start_physical arm a
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := world μ ℱ K hK epsilon

variable {K : ℕ} {hK : 0 < K} {arm : Bool} {epsilon : ℝ} {he : 0 < epsilon}
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB}

theorem actual_stream (t H : ℝ≥0) (ht : t ≤ H) (ω : Ω) :
    r.rawInput t ω=word K epsilon t (fun a ↦ actionPast t (r.records H ω a false).val) := by
  simpa only [group,world,causalWorld,PrimitiveWorld.read,id_eq] using r.rawInput_horizon ht ω

theorem input_bound (t : ℝ≥0) (ω : Ω) (a : Fin 2) :
    ‖r.rawInput t ω a‖ ≤ (128 : ℝ≥0) := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (r.rawInput_nonnegative t ω a i),actual_stream t t le_rfl ω]
  exact (word_bounds K hK epsilon t _ a i).2

variable [ℱ.IsRightContinuous]

/-- A complete original-noise native experiment is constructed from the
preparation and causal world, before any favorable history is proved. -/
def complete (L : r.Regulator) :
    CompleteExperiment (A:=Fin 2) (N:=fun _ ↦ 7) (n:=fun _ ↦ 2)
      (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete L (fun a ↦ ⌈‖start arm a‖⌉₊)
    128 (fun _ _ ↦ rfl) input_bound

theorem floor_only (L : r.Regulator) : A674GeneralNoise.FloorOnly (complete L) :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩

theorem native_exists (K : ℕ) (hK : 0 < K) (arm : Bool)
    {epsilon : ℝ} (he : 0 < epsilon) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s=0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation (group K hK arm he) hB,
      Nonempty r.Regulator := by
  obtain ⟨r⟩ := (group K hK arm he).exists_native_continuation hB hnull
  exact ⟨r,r.exists_regulator hnull⟩

structure Arms (K : ℕ) (hK : 0 < K) {epsilon : ℝ} (he : 0 < epsilon)
    (hB : BrownianFiltration μ ℱ B) where
  native : ∀ arm : Bool, PrimitiveGroup.NativeContinuation (group K hK arm he) hB
  regulator : ∀ arm, (native arm).Regulator

theorem arms_exists (K : ℕ) (hK : 0 < K) {epsilon : ℝ} (he : 0 < epsilon)
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s=0 → MeasurableSet[ℱ 0] s) :
    Nonempty (Arms K hK he hB) := by
  have hc := fun arm ↦ native_exists K hK arm he hB hnull
  choose r hr using hc
  exact ⟨⟨r,fun arm ↦ (hr arm).some⟩⟩

omit [ℱ.IsRightContinuous] in
theorem Arms.same_partner_initial (A : Arms K hK he hB) :
    ∀ᵐ ω ∂μ, (A.native true).path 1 0 ω=(A.native false).path 1 0 ω := by
  filter_upwards [(A.native true).initial,(A.native false).initial] with ω ht hf
  rw [ht,hf]
  exact same_partner

end
end MindFormal.A695GamesRoles.Learner
