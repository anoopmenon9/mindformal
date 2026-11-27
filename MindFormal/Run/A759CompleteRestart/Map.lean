import MindFormal.Run.A759CompleteRestart.Restart
import MindFormal.Run.A759CompleteRestart.Labels
import MindFormal.Tools.A759CompleteRestart.Variation

set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! OM2.1: the map from an actual preparation to the settled flows it
actually reaches, each with its native marked law, its complete record
channel from the same kernel and exactly the equilibrium labels whose tests
it passes.

The preparation is the native run before the first cut, on its stated
initial law; its acquired entering law is computed by the native dynamics,
and continuing under the play kernel gives the actual entering laws. A flow
is reached when its state law is invariant for that same kernel and the
actual entering laws converge to it in total variation; the limiting mixture
is itself the tested object, and the set can be empty. The stage flow is the
declared finite free-encounter instrument applied to the very same marked
law; the labels are exactly the passed tests; level-k is kept separately. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open Page (totalVariation)

variable {Z Rec R A C D : Type*} [MeasurableSpace Z] [MeasurableSpace Rec]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  [Fintype A] [Fintype C] [Nonempty C] [DecidableEq A] [LinearOrder C] [DecidableEq D]

/-- The finite stage marks of a probability law of records. -/
def stageMass (ν : Measure Rec) (hν : IsProbabilityMeasure ν) (mark : Rec → R)
    (hm : Measurable mark) : MarkedMass R := by
  haveI := hν
  exact MarkedMass.ofLaw ν mark hm

/-- The record channel of every finite window from a state law, obtained by
iterating the same kernel. -/
abbrev recordChannel (K : Kernel Z (Rec × Z)) (π : Measure Z) :
    (m : ℕ) → Measure (Z × ((Fin m → Rec) × Z)) :=
  fun m ↦ window K m ∘ₘ π

/-- One element of the map: the reached state law, its native marked flow,
its complete record channel, the stage flow, its labels and the separate
level-k comparison. -/
abbrev MapPoint (Z Rec R A C D : Type*) [MeasurableSpace Z] [MeasurableSpace Rec]
    [Fintype R] :=
  Measure Z × Measure (Z × (Rec × Z)) × ((m : ℕ) → Measure (Z × ((Fin m → Rec) × Z))) ×
    StageFlow R A (Option C) D × Set EquilibriumLabel × Prop

/-- OM2.1 for the actual entering laws `ϖ` under the play kernel `K`. -/
def equilibriumMap (K : Kernel Z (Rec × Z)) [IsMarkovKernel K] (ϖ : ℕ → Measure Z)
    (mark : Rec → R) (hm : Measurable mark) (instrument : StageInstrument R A (Option C) D)
    (d : GameDeclaration A C) : Set (MapPoint Z Rec R A C D) :=
  {v | ∃ (π : Measure Z) (_hπ : IsProbabilityMeasure π),
    stateKernel K ∘ₘ π = π ∧ Tendsto (fun j ↦ totalVariation (ϖ j) π) atTop (𝓝 0) ∧
    ∃ hpos : 0 < (stageMass (marks K ∘ₘ π) inferInstance mark hm).accepted
        instrument.free,
      v = (π, π ⊗ₘ K, recordChannel K π,
        ⟨stageMass (marks K ∘ₘ π) inferInstance mark hm, instrument, hpos⟩,
        declaredLabels ⟨stageMass (marks K ∘ₘ π) inferInstance mark hm,
          instrument, hpos⟩ d,
        declaredLevel ⟨stageMass (marks K ∘ₘ π) inferInstance mark hm,
          instrument, hpos⟩ d)}

variable {K : Kernel Z (Rec × Z)} [IsMarkovKernel K] {ϖ : ℕ → Measure Z}
  {mark : Rec → R} {hm : Measurable mark} {instrument : StageInstrument R A (Option C) D}
  {d : GameDeclaration A C}

/-- Every mapped point is an actually reached invariant flow, with its native
marked law, its record channel from the same kernel, the stage flow of that
same marked law, exactly the passed labels, and the separate level test. -/
theorem equilibriumMap_mem {v : MapPoint Z Rec R A C D}
    (hv : v ∈ equilibriumMap K ϖ mark hm instrument d) :
    IsProbabilityMeasure v.1 ∧ stateKernel K ∘ₘ v.1 = v.1 ∧
      Tendsto (fun j ↦ totalVariation (ϖ j) v.1) atTop (𝓝 0) ∧
      v.2.1 = v.1 ⊗ₘ K ∧ v.2.2.1 = recordChannel K v.1 ∧
      v.2.2.2.1.instrument = instrument ∧
      (∀ r, v.2.2.2.1.marks.mass r = (marks K ∘ₘ v.1).real (mark ⁻¹' {r})) ∧
      v.2.2.2.2.1 = declaredLabels v.2.2.2.1 d ∧ v.2.2.2.2.2 = declaredLevel v.2.2.2.1 d := by
  obtain ⟨π, hπ, hinv, hconv, hpos, rfl⟩ := hv
  exact ⟨hπ, hinv, hconv, rfl, rfl, rfl, fun r ↦ rfl, rfl, rfl⟩

/-- Every actually reached invariant flow with positive free stage mass is
in the map: the map is exactly the reached set. -/
theorem equilibriumMap_of_reached (π : Measure Z) [IsProbabilityMeasure π]
    (hinv : stateKernel K ∘ₘ π = π)
    (hconv : Tendsto (fun j ↦ totalVariation (ϖ j) π) atTop (𝓝 0))
    (hpos : 0 < (stageMass (marks K ∘ₘ π) inferInstance mark hm).accepted
      instrument.free) :
    ∃ v ∈ equilibriumMap K ϖ mark hm instrument d, v.1 = π :=
  ⟨_, ⟨π, inferInstance, hinv, hconv, hpos, rfl⟩, rfl⟩

/-- Under convergence of the actual laws the map has at most one point:
the limiting mixture itself is the tested object. -/
theorem equilibriumMap_subsingleton [∀ j, IsProbabilityMeasure (ϖ j)]
    {v w : MapPoint Z Rec R A C D}
    (hv : v ∈ equilibriumMap K ϖ mark hm instrument d)
    (hw : w ∈ equilibriumMap K ϖ mark hm instrument d) : v = w := by
  obtain ⟨π, hπ, -, hconv, hpos, rfl⟩ := hv
  obtain ⟨π', hπ', -, hconv', hpos', rfl⟩ := hw
  obtain rfl := limit_unique ϖ π π' hconv hconv'
  rfl

end
end MindFormal.A759CompleteRestart
