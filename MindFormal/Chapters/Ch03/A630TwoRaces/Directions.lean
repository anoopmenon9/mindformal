import MindFormal.Example.A630TwoRaces.Direction
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- 03.20.58. P: complete admitted primitive minds, all positive original
noise rows, both complete writers and the benchmark given by the first
value element. H: only the original Brownian filtration and completion.
C: residue orientation, attention alignment and output alignment are
independent choices; each read can select either side of the same strict
benchmark order on the actual native run. The drift zero set admits
either benchmark value with both clocks quiet, and changing only residue
orientation removes a nonzero full balance. Thus neither race nor the
zero-drift set has an additional universal benchmark or residue direction.
The deterministic balances omit innovations solely to define drift zeros;
they assert no constant noisy state or invariant distribution. -/
@[clause "03.20" 58]
theorem result_03_20_58_L633 :
    (∀ (r y o : Bool) (noise : ℝ) (hn : 0 < noise),
      InstanceAdmission (directionMind r y o noise) ∧
      (directionMind r y o noise).residue (fun _ ↦ 1) =
        (if r then -(127 / 65) else 127 / 65) ∧
      mindValue directionInitial.val 1 0 () < mindValue directionInitial.val 0 0 () ∧
      (∀ᵐ ω ∂μ,
        (firstSearch (directionExperiment hB hnull r y o hn).observed 1 ω () true rfl).event =
          some (0,if y then 1 else 0) ∧
        (firstSearch (directionExperiment hB hnull r y o hn).observed 1 ω () false rfl).event =
          some (0,if o then 1 else 0)) ∧
      ∀ v, |v| < 1 / 2 →
        (∀ c, assembledDrift (directionMind r y o noise).drift 0 0 (directionQuiet v).val c = 0) ∧
        (∀ i, (directionMind r y o noise).reads.guards true (directionQuiet v) i < 0) ∧
        (∀ i, (directionMind r y o noise).reads.guards false (directionQuiet v) i < 0) ∧
        mindValue (directionQuiet v).val 0 0 () = v) ∧
    ∀ (y o : Bool) (noise : ℝ),
      (∀ c, assembledDrift (directionMind false y o noise).drift 0 0 directionBalance.val c = 0) ∧
      assembledDrift (directionMind true y o noise).drift 0 0 directionBalance.val
        (.inr (.inl 0)) = -(1 / 4) ∧
      (∀ i, (directionMind false y o noise).reads.guards true directionBalance i < 0) ∧
      (∀ i, (directionMind false y o noise).reads.guards false directionBalance i < 0) := by
  refine ⟨?_,direction_balance⟩
  intro r y o noise hn
  refine ⟨(directionData r y o).admission (direction_admissible r y o) hn,
    direction_residue r y o noise,?_,direction_native hB hnull r y o hn,
    fun v hv ↦ direction_quiet r y o noise v hv⟩
  norm_num [directionInitial,mindValue]

end
end MindFormal.A630TwoRaces
