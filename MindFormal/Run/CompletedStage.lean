import MindFormal.Run.CompletedReach
import MindFormal.Run.FiniteStageLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- A preparation ends at a declared stopping time of the group's own
ground. Its acquired state is read from that run, never installed. -/
structure GroupPreparation {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (G : EquationGround Ω J) where
  time : Ω → ℝ≥0
  stopping : IsStoppingTime G.filtration (fun ω ↦ (time ω : WithTop ℝ≥0))

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "E" => W.group admission constant complete start
local notation "X" => W.currentState admission constant complete start
local notation "P" => W.program admission constant complete start

variable {R C D : Type*} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- An element of OM2.1's actually reached flows with positive free
mass. These are the entry's selection and normalization holds. The marked
law and record channel are computed below, not fields supplied by a caller. -/
structure ReachedStage (preparation : GroupPreparation G) (H : ℝ≥0) (participants : List A)
    (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark)
    (instrument : StageInstrument R A (Option C) D) where
  law : Measure (P H).State
  reached : W.completedReached admission constant complete start preparation.time H participants law
  positive : letI := reached.1
    0 < (W.completedMarkedLaw admission constant complete start H participants law mark hm).accepted
      instrument.free

variable {preparation : GroupPreparation G} {H : ℝ≥0} {participants : List A}
  {mark : (W.program admission constant complete start H).Record × ℝ≥0 → R}
  {hm : Measurable mark}
  {instrument : StageInstrument R A (Option C) D}

/-- The single native stage object of a reached flow. Option retains
no-act; player records and acts are projections of the same completed mark. -/
def reachedStage (r : W.ReachedStage admission constant complete start
    preparation H participants mark hm instrument) : StageFlow R A (Option C) D := by
  letI := r.reached.1
  exact ⟨W.completedMarkedLaw admission constant complete start H participants r.law mark hm,
    instrument, r.positive⟩

/-- Every finite parent mark used along the continuation is its actual
probability on the own-noise run, at every recursively declared completion. -/
theorem prepared_mark_actual (preparation : GroupPreparation G) (H : ℝ≥0)
    (participants : List A) (mark : (P H).Record × ℝ≥0 → R) (hm : Measurable mark)
    (k : ℕ) (r : R) :
    letI := G.probability
    (W.completedMarkedLaw admission constant complete start H participants
      (G.μ.map (X ((E).completionTimes preparation.time H participants k))) mark hm).mass r =
      G.μ.real ((mark ∘ W.actualCompletedRecord admission constant complete start
        ((E).completionTimes preparation.time H participants k) H participants) ⁻¹' {r}) :=
  W.completed_marked_mass_actual admission constant complete start
    (admitted_completionTimes_stopping E preparation.stopping H participants k)
    H participants mark hm r

/-- Native free joint-act laws converge to the reached stage object's
law. The preparation and all intermediate parent laws are identified by
prepared_mark_actual; only the limiting positive free mass is held. -/
theorem reachedStage_joint_tendsto [DecidableEq C]
    (r : W.ReachedStage admission constant complete start
      preparation H participants mark hm instrument) (s : A → Option C) :
    letI := G.probability
    Tendsto (fun k ↦ (W.completedMarkedLaw admission constant complete start H participants
      (G.μ.map (X ((E).completionTimes preparation.time H participants k))) mark hm).price
        instrument.free instrument.act s) atTop
      (𝓝 ((W.reachedStage admission constant complete start r).joint s)) := by
  have := G.probability
  have := r.reached.1
  exact W.completedReached_price_tendsto admission constant complete start H participants r.law
    r.reached mark hm instrument.free instrument.act s r.positive

end HomogeneousGroupWorld
end
end MindFormal
