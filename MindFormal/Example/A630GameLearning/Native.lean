import MindFormal.Example.A630GameLearning.World
import MindFormal.Example.A630GameLearning.NativeRows
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A678NativeEncounter.Sharp
import MindFormal.Run.A595Trade.Construction

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ}

def group {epsilon z : ℝ} (he : 0 < epsilon)
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10)) :
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit)
      GroupSources where
  member a := mind a epsilon
  admission a := hsAdmissionOfConstant (admitted a he) (constantNoise a epsilon)
  start := fun _ _ ↦ start z
  start_measurable := fun _ ↦ stronglyMeasurable_const
  start_physical := fun _ ↦ .of_forall fun _ ↦ start_physical hz
  release := fun _ _ _ ↦ 0
  release_measurable := fun _ ↦ measurable_const
  pulseRemaining := fun _ _ _ ↦ 0
  pulse_measurable := fun _ ↦ measurable_const
  world := Game.world μ ℱ hz

variable {epsilon z : ℝ} {he : 0 < epsilon} {hz : z ∈ Icc (-(1/10):ℝ) (1/10)}
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he hz) hB}

theorem actual_stream (t H : ℝ≥0) (ht : t ≤ H) (ω : Ω) :
    r.rawInput t ω = Game.word z t (fun a ↦ actionPast t (r.records H ω a false).val) := by
  simpa only [group,Game.world,PrimitiveWorld.read,id_eq] using r.rawInput_horizon ht ω

theorem input_bound (t : ℝ≥0) (ω : Ω) (a : Fin 2) (i : Fin 4) :
    r.rawInput t ω a i ≤ 13/40 := by
  rw [actual_stream t t le_rfl ω]
  exact (Game.word_bounds hz t _ a i).2

include hz in
theorem start_norm : ‖start z‖ ∈ Ioc (0:ℝ) 1 := by
  constructor
  · have hh := norm_le_pi_norm (start z) (.inr (.inl 2))
    norm_num [start,Comparison.presence] at hh
    linarith
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    rintro (ij | (i | (⟨i,b,t⟩ | ⟨i,l⟩)))
    · norm_num [start]
    · change |Comparison.presence z i| ≤ 1
      rw [abs_of_nonneg (le_trans (by norm_num) (presence_bounds hz i).1)]
      exact (presence_bounds hz i).2.trans (by norm_num)
    · change |Comparison.entering i b| ≤ 1
      unfold Comparison.entering
      split_ifs <;> norm_num
    · change |Comparison.presence z i| ≤ 1
      rw [abs_of_nonneg (le_trans (by norm_num) (presence_bounds hz i).1)]
      exact (presence_bounds hz i).2.trans (by norm_num)

include hz in
omit mΩ in
theorem start_level : startLevel (fun _ : Ω ↦ start z) = fun _ ↦ 1 := by
  funext ω
  apply (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr
  simpa only [Nat.sub_self,Nat.cast_zero,Nat.cast_one,Set.mem_Ioc] using start_norm (hz:=hz)

variable [ℱ.IsRightContinuous]

/-- The original complete continuation is assembled from the checked native
constructor, bounded causal receipts, and the conditioned entering state. -/
def complete (L : r.Regulator) :
    CompleteExperiment (A:=Fin 2) (N:=fun _ ↦ 4) (n:=fun _ ↦ 2)
      (V:=fun _ ↦ Unit) (Λ:=fun _ ↦ Unit) hB :=
  A678NativeEncounter.Prepared.complete L (fun _ ↦ 1) 1
    (fun _ ω ↦ congrFun (start_level (Ω:=Ω) (hz:=hz)) ω)
    (by
      intro t ω a
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_of_nonneg (r.rawInput_nonnegative t ω a i)]
      exact (input_bound t ω a i).trans (by norm_num))

theorem floor_only (L : r.Regulator) : A674GeneralNoise.FloorOnly (complete L) := by
  constructor
  · intro a i; rfl
  · intro a c; rfl
  · intro a i j; rfl
  · intro a i b v; rfl

theorem native_exists (he : 0 < epsilon) (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation (group he hz) hB, Nonempty r.Regulator :=
  A595Trade.tradeGroup_native_exists hB hnull (group he hz)

end
end MindFormal.A630GameLearning.Source
