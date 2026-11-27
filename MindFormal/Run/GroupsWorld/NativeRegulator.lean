import MindFormal.Run.GroupsWorld.NativePathCode
import MindFormal.Run.GroupsWorld.GlobalPush
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! The constructed group retains the actual minimal normal push of every
member's original equation. Neither paths nor regulators are primitive fields. -/

namespace MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

structure Regulator (r : NativeContinuation G hB) where
  equation : ∀ a, NativeGlobalRealization (extendMindData (G.member a).drift)
    (G.admission a).nativeLoading hB (G.start a)
    (fun t ω ↦ r.rawInput t ω a) (fun t ω ↦ r.rawMode t ω a)
  normal : ∀ a, (equation a).Regulator
  identifies : ∀ᵐ ω ∂μ, ∀ a t, (equation a).path t ω = r.path a t ω

theorem exists_regulator [ℱ.IsRightContinuous] (r : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) : Nonempty r.Regulator := by
  let sol := fun a ↦ (r.member_identification hnull a).choose
  let L : ∀ a, (sol a).Regulator := fun a ↦
    Classical.choice ((sol a).exists_regulator
      (progressive_group_apply r.rawInput_progressive a)
      (locallyBounded_group_apply r.rawInput_locallyBounded a)
      hnull (G.start_measurable a))
  exact ⟨⟨sol, L, ae_all_iff.mpr fun a ↦ (r.member_identification hnull a).choose_spec⟩⟩

def Regulator.pathCode {r : NativeContinuation G hB} (L : r.Regulator)
    (ω : Ω) : NativePathSpace A N n V Λ :=
  fun a ↦ GroupsWorld.pathCode (L.normal a).path (L.normal a).continuous ω

theorem Regulator.measurable_pathCode {r : NativeContinuation G hB} (L : r.Regulator) :
    Measurable L.pathCode :=
  Measurable.of_eval fun a ↦ GroupsWorld.measurable_pathCode
    (L.normal a).adapted (L.normal a).continuous

theorem Regulator.boundedVariation {r : NativeContinuation G hB} (L : r.Regulator) :
    ∀ᵐ ω ∂μ, ∀ a i H,
      BoundedVariationOn (fun t ↦ (L.normal a).path t ω i) (Icc 0 H) :=
  ae_all_iff.mpr fun a ↦ (L.normal a).boundedVariation
    (progressive_group_apply r.rawInput_progressive a)
    (locallyBounded_group_apply r.rawInput_locallyBounded a)

end
end MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
