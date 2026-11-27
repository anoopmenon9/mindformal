import MindFormal.Run.A876FoundationsRepair.NativeContinuation
import MindFormal.Run.GroupsWorld.NativePathCode
import MindFormal.Tools.A876FoundationsRepair.ReadRisk
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter ItoFiltration GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal Topology

/-- A later record starts at the matched episode end. It contains every
physical coordinate, both native clocks, actual causal receipts and the
entering releases/pulses; it has no earlier source-episode instrument. -/
abbrev NativeLaterRecord (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) :=
  NativePathSpace A N n V Λ × (NativeWindowCode A N ×
    ((ℝ≥0 → GroupInput A N) × (((a : A) → Bool → ℝ≥0) ×
      ((a : A) → Fin (N a) → ℝ≥0))))

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J}

def nativeLaterRecord (r : NativeContinuation G hB) (ω : Ω) :
    NativeLaterRecord A N n V Λ :=
  (r.pathCode ω, (r.windowCode ω, ((fun t ↦ r.rawInput t ω),
    ((fun a ↦ G.release a ω), (fun a ↦ G.pulseRemaining a ω)))))

theorem nativeLaterRecord_measurable (r : NativeContinuation G hB) :
    Measurable (nativeLaterRecord r) := by
  have hi : Measurable (fun ω t ↦ r.rawInput t ω) := by
    apply Measurable.of_eval
    intro t
    exact (measurable_progressive_joint r.rawInput_progressive).comp
      (measurable_const.prodMk measurable_id)
  have hr : Measurable (fun ω a ↦ G.release a ω) :=
    Measurable.of_eval fun a ↦ (G.release_measurable a).mono (ℱ.le 0) le_rfl
  have hq : Measurable (fun ω a ↦ G.pulseRemaining a ω) :=
    Measurable.of_eval fun a ↦ (G.pulse_measurable a).mono (ℱ.le 0) le_rfl
  exact r.measurable_pathCode.prodMk (r.measurable_windowCode.prodMk (hi.prodMk (hr.prodMk hq)))

theorem native_later_record_equality (r r' : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    nativeLaterRecord r =ᵐ[μ] nativeLaterRecord r' := by
  filter_upwards [native_complete_equality r r' hnull] with ω hω
  have hp : r.pathCode ω = r'.pathCode ω := by
    funext a
    apply ContinuousMap.ext
    exact hω.1 a
  have hr : r.windowCode ω = r'.windowCode ω := by
    funext k a c j
    exact congrArg (fun h : ClockHistories (N a) ↦ (h c).val.val j) (hω.2.1 k a)
  have hi : (fun t ↦ r.rawInput t ω) = fun t ↦ r'.rawInput t ω := by
    funext t
    unfold NativeContinuation.rawInput
    congr 1
    funext a
    exact congrFun (hω.2.1 ⌈t⌉₊ a) false
  exact Prod.ext hp (Prod.ext hr (Prod.ext hi rfl))

/-- The record equality is derived by native event induction, and only then
pushed through an arbitrary measurable later read. The shared context may
retain arbitrary matched conditional world/exogenous information. -/
theorem native_read_erasure {C Y : Type*} [MeasurableSpace C] [MeasurableSpace Y]
    (r r' : NativeContinuation G hB)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (context : Ω → C) (hc : Measurable context)
    (R : NativeLaterRecord A N n V Λ × C → Y) (hR : Measurable R) :
    μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω)) =
      μ.map (fun ω ↦ R (nativeLaterRecord r' ω, context ω)) ∧
    ∀ D : Set Y, MeasurableSet D →
      Page.binaryRisk (μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω)))
        (μ.map (fun ω ↦ R (nativeLaterRecord r' ω, context ω))) D = 1/2 := by
  have he := native_later_record_equality r r' hnull
  have hl : μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω)) =
      μ.map (fun ω ↦ R (nativeLaterRecord r' ω, context ω)) := by
    apply Measure.map_congr
    exact he.mono fun ω h ↦ congrArg (fun x ↦ R (x, context ω)) h
  let : IsProbabilityMeasure (μ.map (fun ω ↦ R (nativeLaterRecord r ω, context ω))) :=
    (Measure.isProbabilityMeasure_map_iff
      ((hR.comp ((nativeLaterRecord_measurable r).prodMk hc)).aemeasurable)).mpr inferInstance
  exact ⟨hl, fun _ hD ↦ CompanionFoundations.equal_law_half _ _ hl hD⟩

end
end MindFormal.A876FoundationsRepair
