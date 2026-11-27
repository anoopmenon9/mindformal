import MindFormal.Example.UnconfinedLearning.World
import MindFormal.Run.A678NativeEncounter.Prepared
import MindFormal.Run.A640SharedReports.OriginalCoordinates
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.A674GeneralNoise.Contract

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 64

namespace MindFormal.A678NativeEncounter.ReceivedWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := UnconfinedLearning.Coord

/-- Only the partner's private action threshold changes. All
writers, two unequal value rates, surprise gain and native reads remain. -/
def mind (kind : Bool) : EquationInstance 1 2 Unit Unit Coord :=
  { UnconfinedLearning.mind 1 with
    reads := { UnconfinedLearning.reads with actionBar := if kind then -1 else 0 } }

theorem admitted (kind : Bool) : InstanceAdmission (mind kind) := by
  exact { UnconfinedLearning.admission 1 (by norm_num) with }

/-- The second preparation is a possible unexposed history, not a reset
inside a native trajectory. Reached experiments use the zero preparation. -/
def start (reached : Bool) : MindState (Fin 1) 2 Unit Unit :=
  fun c ↦ if reached then 0 else if c = .inr (.inr (.inl (0, 0, ()))) then -1 / 2 else 0

theorem start_physical (reached : Bool) : PhysicalMindState (start reached) := by
  constructor <;> intros <;> cases reached <;> norm_num [start, mindActivity, mindTrace]

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- Strictly past actual partner acts toggle a positive delivery. The
world never reads a private state or setting. -/
def world (partner : A) : PrimitiveWorld μ ℱ (fun _ : A ↦ (Finset.univ : Finset (Fin 1))) where
  emit _ h _ _ _ := UnconfinedLearning.bitRead (h partner)
  joint := by
    have ht : Measurable (fun p : ℝ≥0 × (ActionHistories A (fun _ ↦ 1) × Ω) ↦
        (p.1 : ℝ)) := measurable_coe_nnreal_real.comp measurable_fst
    have hh : Measurable (fun p : ℝ≥0 × (ActionHistories A (fun _ ↦ 1) × Ω) ↦
        (p.2.1 partner).val) := measurable_subtype_coe.comp
      ((measurable_pi_apply partner).comp measurable_snd.fst)
    have hm := UnconfinedLearning.strictBit_measurable.comp (ht.prodMk hh)
    exact Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ hm
  progressive := by
    intro H
    let : MeasurableSpace Ω := ℱ H
    have ht : Measurable (fun p : Iic H × (ActionHistories A (fun _ ↦ 1) × Ω) ↦
        ((p.1 : ℝ≥0) : ℝ)) := measurable_coe_nnreal_real.comp
      (measurable_subtype_coe.comp measurable_fst)
    have hh : Measurable (fun p : Iic H × (ActionHistories A (fun _ ↦ 1) × Ω) ↦
        (p.2.1 partner).val) := measurable_subtype_coe.comp
      ((measurable_pi_apply partner).comp measurable_snd.fst)
    have hm := UnconfinedLearning.strictBit_measurable.comp (ht.prodMk hh)
    exact Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ hm
  common_bound := .of_forall fun _ h _ ↦ ⟨2, by norm_num, fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rcases UnconfinedLearning.bitRead_bounds (actionPast t (h partner).val) with he | he <;>
      norm_num [he]⟩
  nonnegative := by
    intro t h ω a i
    rcases UnconfinedLearning.bitRead_bounds (actionPast t (h partner).val) with he | he <;>
      norm_num [he]
  off_sensed := by
    intro t h ω a i hi
    exact False.elim (hi (Finset.mem_univ i))

def group (partner : A) (kind reached : Bool) :
    PrimitiveGroup μ ℱ A (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) Coord where
  member a := mind (if a = partner then kind else false)
  admission a := hsAdmissionOfConstant (admitted _) ⟨_, fun _ ↦ rfl⟩
  start a _ := if a = partner then start reached else 0
  start_measurable _ := stronglyMeasurable_const
  start_physical a := .of_forall fun _ ↦ by
    by_cases h : a = partner
    · simpa only [h, ite_true] using start_physical reached
    · simp only [h, ite_false]
      exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world partner

variable [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hnull in
/-- Construct the actual continuation and original equations from the
primitive group, including the unexposed nonzero preparation. -/
theorem construct (partner : A) (kind reached : Bool) :
    ∃ r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) partner kind reached) hB,
      ∃ L : r.Regulator, ∃ E : CompleteExperiment (A := A) (N := fun _ ↦ 1)
        (n := fun _ ↦ 2) (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB,
        E.observed = L.observed ∧ A674GeneralNoise.FloorOnly E := by
  let G := group (μ := μ) (ℱ := ℱ) partner kind reached
  obtain ⟨r⟩ := G.exists_native_continuation hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  have hu : ∀ t ω a, ‖r.rawInput t ω a‖ ≤ (2 : ℝ≥0) := by
    intro t ω a
    rw [r.rawInput_horizon (le_refl t) ω]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    dsimp only [G, group, PrimitiveWorld.read, world]
    rcases UnconfinedLearning.bitRead_bounds
      (actionPast t (r.records t ω partner false).val) with he | he <;> norm_num [he]
  let p : A → ℕ := fun a ↦ if a = partner then ⌈‖start reached‖⌉₊ else 0
  have hp : ∀ a ω, GroupsWorld.startLevel (G.start a) ω = p a := by
    intro a ω
    dsimp only [GroupsWorld.startLevel, G, group, p]
    split_ifs <;> simp
  let E := Prepared.complete L p 2 hp hu
  refine ⟨r, L, E, rfl, ?_⟩
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

end
end MindFormal.A678NativeEncounter.ReceivedWitness
