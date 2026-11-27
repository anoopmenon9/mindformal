import MindFormal.Run.A759CompleteRestart.Map
import MindFormal.Run.A765MapRepair.Controlled
import MindFormal.Run.A765MapRepair.Labels

set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! OM2.1 with its complete controlled record channel: the map from an actual
preparation to the settled flows it actually reaches, each with its native
marked law, its record channel `L` from the same kernel and exactly the
equilibrium labels whose tests it passes.

`L` has two parts: the free-play record channel of every finite window from
the reached state law, and the declared controlled experiments' complete
record channels, each run under the free play's world and return
specification, instrument and coupling, and so a chain of the same kernel
(`ControlledDeclaration.identified`). Self-confirmation is tested on the
controlled part. A flow is reached when its state law is invariant for the
kernel and the actual entering laws converge to it in total variation; the
limiting mixture is itself the tested object, and the set can be empty. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open scoped NNReal
open Page (totalVariation)

local instance {C : Type*} [LinearOrder C] : LinearOrder (Option C) := WithBot.linearOrder

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {τ : ℕ → Ω → ℝ≥0} {hτ : ∀ j, IsStoppingTime ℱ (fun ω ↦ (τ j ω : WithTop ℝ≥0))}
  {Zw Ξ Rec : Type*} [MeasurableSpace Zw] [MeasurableSpace Ξ] [MeasurableSpace Rec]
  [DecidableEq A]

/-- The declared game with its controlled experiments: on the original menu
(usable only with zero free no-act mass) or on the enlarged menu with every
outside payoff supplied. -/
inductive ControlledDeclaration (W : HomogeneousWorld hB E τ hτ Zw Ξ)
    (I : Instrument A N n V Λ Zw Ξ Rec) (C Control Y : Type*) [Fintype C] [MeasurableSpace Y]
  | original (game : ControlledGame A C Control)
      (runs : ControlledChannels W I (Profile A C) Control Y) (fallback : C)
  | enlarged (game : ControlledGame A (Option C) Control)
      (runs : ControlledChannels W I (Profile A (Option C)) Control Y)

/-- The controlled record channels on the original or the enlarged menu. -/
abbrev ControlledL (A C Control Y : Type*) [MeasurableSpace Y] :=
  ((i : A) → Control → Kernel (Profile A C i) Y) ⊕
    ((i : A) → Control → Kernel (Profile A (Option C) i) Y)

namespace ControlledDeclaration
variable {W : HomogeneousWorld hB E τ hτ Zw Ξ} {I : Instrument A N n V Λ Zw Ξ Rec}
  {R C D Control Y : Type*} [Fintype R] [Fintype C] [MeasurableSpace Y]

/-- The declared complete controlled record channels, computed from the
controlled experiments' actual native paths. -/
def channels : ControlledDeclaration W I C Control Y → ControlledL A C Control Y
  | .original _ F _ => .inl F.channel
  | .enlarged _ F => .inr F.channel

/-- The equilibrium labels at the declared game, self-confirmation on the
controlled channels; original-menu labels require the zero no-act test on
the native law. -/
def labels [LinearOrder C] (S : StageFlow R A (Option C) D) :
    ControlledDeclaration W I C Control Y → Set EquilibriumLabel
  | .original g F fallback => by
      letI : Nonempty C := ⟨fallback⟩
      exact {e | S.NoActZero ∧ e ∈ controlledLabels (S.originalView fallback) g F.channel}
  | .enlarged g F => controlledLabels S g F.channel

/-- Level-k is recorded alongside, and never among, equilibrium names. -/
def level [LinearOrder C] (S : StageFlow R A (Option C) D) :
    ControlledDeclaration W I C Control Y → Prop
  | .original g _ fallback => by
      letI : Nonempty C := ⟨fallback⟩
      exact S.NoActZero ∧ StageLevel (S.originalView fallback) g.payoff g.level g.depth
  | .enlarged g _ => StageLevel S g.payoff g.level g.depth

/-- Every declared controlled experiment is a chain of `K`, with its
complete record law and channel identified by the iteration of `K`. -/
def Identified (K : Kernel (MindsEntering A N n V Λ × Zw) (Rec × (MindsEntering A N n V Λ × Zw))) :
    ControlledDeclaration W I C Control Y → Prop
  | .original _ F _ => F.Identified K
  | .enlarged _ F => F.Identified K

/-- The declared controlled channels are identified with the iteration of the
free play's own kernel. -/
theorem identified [Finite J] (P : WellPosed hB E.observed.member W.respond I)
    (d : ControlledDeclaration W I C Control Y) : d.Identified (kernel W I P) := by
  cases d with
  | original g F fallback => exact F.identified P
  | enlarged g F => exact F.identified P

end ControlledDeclaration

/-- One element of the map: the reached state law, its native marked flow,
its record channel `L` (the free-play window channels and the controlled
channels), the stage flow, its labels and the separate level-k comparison. -/
abbrev ControlledPoint (Z Rec R A C D Control Y : Type*) [MeasurableSpace Z]
    [MeasurableSpace Rec] [Fintype R] [MeasurableSpace Y] :=
  Measure Z × Measure (Z × (Rec × Z)) ×
    (((m : ℕ) → Measure (Z × ((Fin m → Rec) × Z))) × ControlledL A C Control Y) ×
    StageFlow R A (Option C) D × Set EquilibriumLabel × Prop

variable {W : HomogeneousWorld hB E τ hτ Zw Ξ} {I : Instrument A N n V Λ Zw Ξ Rec}
  {R C D Control Y : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  [Fintype C] [LinearOrder C] [MeasurableSpace Y]

/-- OM2.1 for the actual entering laws `ϖ` under the play kernel `K`, with
the declared controlled experiments. -/
def controlledMap
    (K : Kernel (MindsEntering A N n V Λ × Zw) (Rec × (MindsEntering A N n V Λ × Zw)))
    [IsMarkovKernel K] (ϖ : ℕ → Measure (MindsEntering A N n V Λ × Zw))
    (mark : Rec → R) (hm : Measurable mark) (instrument : StageInstrument R A (Option C) D)
    (d : ControlledDeclaration W I C Control Y) :
    Set (ControlledPoint (MindsEntering A N n V Λ × Zw) Rec R A C D Control Y) :=
  {v | ∃ (π : Measure (MindsEntering A N n V Λ × Zw)) (_hπ : IsProbabilityMeasure π),
    stateKernel K ∘ₘ π = π ∧ Tendsto (fun j ↦ totalVariation (ϖ j) π) atTop (𝓝 0) ∧
    ∃ hpos : 0 < (stageMass (marks K ∘ₘ π) inferInstance mark hm).accepted
        instrument.free,
      v = (π, π ⊗ₘ K, (recordChannel K π, d.channels),
        ⟨stageMass (marks K ∘ₘ π) inferInstance mark hm, instrument, hpos⟩,
        d.labels ⟨stageMass (marks K ∘ₘ π) inferInstance mark hm, instrument, hpos⟩,
        d.level ⟨stageMass (marks K ∘ₘ π) inferInstance mark hm, instrument, hpos⟩)}

variable {K : Kernel (MindsEntering A N n V Λ × Zw) (Rec × (MindsEntering A N n V Λ × Zw))}
  [IsMarkovKernel K] {ϖ : ℕ → Measure (MindsEntering A N n V Λ × Zw)}
  {mark : Rec → R} {hm : Measurable mark} {instrument : StageInstrument R A (Option C) D}
  {d : ControlledDeclaration W I C Control Y}

omit [Countable J] in
/-- Every mapped point is an actually reached invariant flow, with its native
marked law, its record channel `L` (the free-play windows from the same
kernel and the declared controlled channels), the stage flow of that same
marked law, exactly the passed labels, and the separate level test. -/
theorem controlledMap_mem
    {v : ControlledPoint (MindsEntering A N n V Λ × Zw) Rec R A C D Control Y}
    (hv : v ∈ controlledMap K ϖ mark hm instrument d) :
    IsProbabilityMeasure v.1 ∧ stateKernel K ∘ₘ v.1 = v.1 ∧
      Tendsto (fun j ↦ totalVariation (ϖ j) v.1) atTop (𝓝 0) ∧
      v.2.1 = v.1 ⊗ₘ K ∧ v.2.2.1 = (recordChannel K v.1, d.channels) ∧
      v.2.2.2.1.instrument = instrument ∧
      (∀ r, v.2.2.2.1.marks.mass r = (marks K ∘ₘ v.1).real (mark ⁻¹' {r})) ∧
      v.2.2.2.2.1 = d.labels v.2.2.2.1 ∧ v.2.2.2.2.2 = d.level v.2.2.2.1 := by
  obtain ⟨π, hπ, hinv, hconv, hpos, rfl⟩ := hv
  exact ⟨hπ, hinv, hconv, rfl, rfl, rfl, fun r ↦ rfl, rfl, rfl⟩

omit [Countable J] in
/-- Every actually reached invariant flow with positive free stage mass is
in the map: the map is exactly the reached set. -/
theorem controlledMap_of_reached (π : Measure (MindsEntering A N n V Λ × Zw))
    [IsProbabilityMeasure π] (hinv : stateKernel K ∘ₘ π = π)
    (hconv : Tendsto (fun j ↦ totalVariation (ϖ j) π) atTop (𝓝 0))
    (hpos : 0 < (stageMass (marks K ∘ₘ π) inferInstance mark hm).accepted
      instrument.free) :
    ∃ v ∈ controlledMap K ϖ mark hm instrument d, v.1 = π :=
  ⟨_, ⟨π, inferInstance, hinv, hconv, hpos, rfl⟩, rfl⟩

omit [Countable J] in
/-- Under convergence of the actual laws the map has at most one point: the
limiting mixture itself is the tested object. -/
theorem controlledMap_subsingleton [∀ j, IsProbabilityMeasure (ϖ j)]
    {v w : ControlledPoint (MindsEntering A N n V Λ × Zw) Rec R A C D Control Y}
    (hv : v ∈ controlledMap K ϖ mark hm instrument d)
    (hw : w ∈ controlledMap K ϖ mark hm instrument d) : v = w := by
  obtain ⟨π, hπ, -, hconv, hpos, rfl⟩ := hv
  obtain ⟨π', hπ', -, hconv', hpos', rfl⟩ := hw
  obtain rfl := limit_unique ϖ π π' hconv hconv'
  rfl

end
end MindFormal.A759CompleteRestart
