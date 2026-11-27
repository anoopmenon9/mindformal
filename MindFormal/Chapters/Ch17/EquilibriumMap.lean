import MindFormal.Run.CompletedStage
import MindFormal.Run.StageNoAct
import MindFormal.Chapters.Ch17.StageTests
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Games FiniteDecision
open scoped NNReal ENNReal

namespace Games

local instance {C : Type*} [LinearOrder C] : LinearOrder (Option C) := WithBot.linearOrder

/-- The game is declared either on the original menu (usable only when
no-act has zero free mass), or on the enlarged Option menu with all outside
payoffs explicitly supplied. No missing outcomes are silently discarded. -/
inductive GameDeclaration (A C : Type*) [Fintype C]
  | original (comparison : StageComparison A C) (fallback : C)
  | enlarged (comparison : StageComparison A (Option C))

variable {R A C D : Type*} [Fintype R] [Fintype A] [Fintype C]
  [DecidableEq A] [LinearOrder C] [DecidableEq D]

/-- The equilibrium labels at the declared game. Original-menu labels
require the zero no-act test on the unaltered native parent law. -/
def declaredLabels (S : StageFlow R A (Option C) D) : GameDeclaration A C → Set EquilibriumLabel
  | .original d fallback => by
      letI : Nonempty C := ⟨fallback⟩
      exact {e | S.NoActZero ∧ e ∈ stageLabels (S.originalView fallback) d}
  | .enlarged d => stageLabels S d

/-- Level-k is recorded alongside, and never among, equilibrium names. -/
def declaredLevel (S : StageFlow R A (Option C) D) : GameDeclaration A C → Prop
  | .original d fallback => by
      letI : Nonempty C := ⟨fallback⟩
      exact S.NoActZero ∧ StageLevel (S.originalView fallback) d.payoff d.level d.depth
  | .enlarged d => StageLevel S d.payoff d.level d.depth

/-- One native object, its successful field tests, and the separate
finite-depth comparison. The object retains its complete finite record law. -/
structure StageClassification (R A C D : Type*) [Fintype R] where
  flow : StageFlow R A (Option C) D
  labels : Set EquilibriumLabel
  levelMatches : Prop

/-- Classify the constructed flow under the declared game and comparisons. -/
def classifyStage (S : StageFlow R A (Option C) D) (d : GameDeclaration A C) :
    StageClassification R A C D :=
  ⟨S, declaredLabels S d, declaredLevel S d⟩

/-- Every original-menu label certifies zero retained no-act mass, and
the scored original law is exactly the native law on actual menu profiles. -/
theorem original_label_noAct (S : StageFlow R A (Option C) D)
    (d : StageComparison A C) (fallback : C) (e : EquilibriumLabel)
    (passes : e ∈ declaredLabels S (.original d fallback)) :
    (∀ s : A → Option C, (∃ i, s i = none) → S.joint s = 0) ∧
      ∀ s : A → C, (S.originalView fallback).joint s = S.joint (fun i ↦ some (s i)) := by
  exact ⟨S.noAct_joint_zero passes.1, S.original_joint passes.1 fallback⟩

end Games

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "P" => W.program admission constant complete start
local notation "K" => W.completedKernel admission constant complete start

variable {R C D : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  [Fintype C] [Fintype D] [DecidableEq A] [LinearOrder C] [DecidableEq D]

/-- OM2.1: actual preparation maps to exactly its reached completed
flows, each with its native joint acts and finite feedback channel, the
labels whose tests pass, and a separate level-k comparison. The range can
be empty. No settling, calibration or optimality is manufactured. -/
def equilibriumMap (preparation : GroupPreparation G) (H : ℝ≥0) (participants : List A)
    (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark)
    (instrument : StageInstrument R A (Option C) D) (d : GameDeclaration A C) :
    Set (Measure (P H).State × StageClassification R A C D) :=
  Set.range fun r : W.ReachedStage admission constant complete start
      preparation H participants mark hm instrument ↦
    (r.law, classifyStage (W.reachedStage admission constant complete start r) d)

variable {preparation : GroupPreparation G} {H : ℝ≥0} {participants : List A}
  {mark : (W.program admission constant complete start H).Record × ℝ≥0 → R}
  {hm : Measurable mark}
  {instrument : StageInstrument R A (Option C) D} {d : GameDeclaration A C}

omit [Fintype D] in
/-- Every mapped flow was actually approached from this preparation,
and its labels and separate comparison are precisely the declared tests. -/
theorem equilibriumMap_reached {v : Measure (P H).State × StageClassification R A C D}
    (hv : v ∈ W.equilibriumMap admission constant complete start
      preparation H participants mark hm instrument d) :
    W.completedReached admission constant complete start preparation.time H participants v.1 ∧
      v.2.labels = declaredLabels v.2.flow d ∧
      v.2.levelMatches = declaredLevel v.2.flow d := by
  obtain ⟨r, rfl⟩ := hv
  exact ⟨r.reached, rfl, rfl⟩

/-- Each mapped object has normalized free joint acts and normalized
player record channels; each channel disintegrates that very same law. -/
theorem equilibriumMap_channel {v : Measure (P H).State × StageClassification R A C D}
    (hv : v ∈ W.equilibriumMap admission constant complete start
      preparation H participants mark hm instrument d) :
    Probability v.2.flow.joint ∧
      (∀ i s, Probability (v.2.flow.channel i s)) ∧
      ∀ i s r, v.2.flow.marks.price v.2.flow.instrument.free
        (fun x ↦ (v.2.flow.instrument.act x, v.2.flow.instrument.record x i)) (s,r) =
          v.2.flow.joint s * v.2.flow.channel i s r := by
  obtain ⟨r, rfl⟩ := hv
  let S := W.reachedStage admission constant complete start r
  exact ⟨S.joint_probability, S.channel_probability, S.channel_joint⟩

omit [Fintype D] in
/-- Uniform positive m-step minorization leaves at most one classified
reached flow. Existence of its invariant state law is completedReached_singleton;
positive free mass then constructs its ReachedStage and hence map element. -/
theorem equilibriumMap_unique
    (ν : Measure (P H).State) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ)
    (minor : ∀ x, ε • ν ≤ MinorizedInvariant.power (K H participants) m x)
    {v z : Measure (P H).State × StageClassification R A C D}
    (hv : v ∈ W.equilibriumMap admission constant complete start
      preparation H participants mark hm instrument d)
    (hz : z ∈ W.equilibriumMap admission constant complete start
      preparation H participants mark hm instrument d) : v = z := by
  obtain ⟨r, rfl⟩ := hv
  obtain ⟨s, rfl⟩ := hz
  have := r.reached.1
  have := s.reached.1
  have he := MinorizedInvariant.invariant_unique_blocks (K H participants) ν ε hε m hpos
    minor r.law s.law r.reached.2.1 s.reached.2.1
  have hrs : r = s := by
    cases r
    cases s
    cases he
    rfl
  rw [hrs]

omit [Fintype D] in
/-- OM1's minorization constructs the unique reached invariant law.
When its free mass is positive, OM2.1's classified map is exactly a
singleton with that state law; its free acts converge by reachedStage_joint_tendsto. -/
theorem equilibriumMap_singleton
    (ν : Measure (P H).State) [IsProbabilityMeasure ν] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ) (hmBlock : 0 < m)
    (minor : ∀ x, ε • ν ≤ MinorizedInvariant.power (K H participants) m x) :
    ∃ (π : Measure (P H).State) (hp : IsProbabilityMeasure π),
      W.completedReached admission constant complete start preparation.time H participants π ∧
      (letI := hp
       0 < (W.completedMarkedLaw admission constant complete start
         H participants π mark hm).accepted instrument.free →
       ∃ v, W.equilibriumMap admission constant complete start preparation H participants
         mark hm instrument d = {v} ∧ v.1 = π) := by
  obtain ⟨π, hr, _⟩ := W.completedReached_singleton admission constant complete start
    preparation.stopping H participants ν ε hε hpos m hmBlock minor
  refine ⟨π, hr.1, hr, ?_⟩
  intro positive
  let r : W.ReachedStage admission constant complete start
      preparation H participants mark hm instrument := ⟨π, hr, positive⟩
  let v := (π, classifyStage (W.reachedStage admission constant complete start r) d)
  have hv : v ∈ W.equilibriumMap admission constant complete start
      preparation H participants mark hm instrument d := ⟨r, rfl⟩
  refine ⟨v, ?_, rfl⟩
  ext z
  constructor
  · intro hz
    exact Set.mem_singleton_iff.mpr
      (W.equilibriumMap_unique admission constant complete start ν ε hε hpos m minor hz hv)
  · intro hz
    exact (Set.mem_singleton_iff.mp hz) ▸ hv

end HomogeneousGroupWorld
end
end MindFormal
