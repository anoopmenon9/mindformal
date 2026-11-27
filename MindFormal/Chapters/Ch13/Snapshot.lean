import MindFormal.Chapters.Ch12.Nonclosure
import MindFormal.Example.SnapshotRun
import MindFormal.Chapters.Ch13.Requirement
set_option linter.style.header false

namespace MindFormal.Choice
noncomputable section
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*}

/-- A hidden relation to a currently silent sender leaves all current raw
supports, activities, traces and values unchanged. Thus it also leaves any
current-value requirement unchanged, without imposing a quiet mechanism. -/
theorem silent_sender_snapshot (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (δ : ℝ) (hj : mindActivity s j = 0) :
    assembledInputs d u q (Judgment.shiftRelation s i j δ) = assembledInputs d u q s ∧
    mindActivity (Judgment.shiftRelation s i j δ) = mindActivity s ∧
    mindValue (Judgment.shiftRelation s i j δ) = mindValue s ∧
    mindTrace (Judgment.shiftRelation s i j δ) = mindTrace s := by
  refine ⟨?_,rfl,rfl,rfl⟩
  funext k
  unfold assembledInputs
  rw [Judgment.raw_shiftRelation]
  simp [hj]

/-- The hidden relation separates the next raw-support directional test as
soon as its silent cue starts to move. This is exact coefficient algebra;
the admitted own-field identification and separation are proved below in
`own_noise_instantaneous_snapshot_separation`. Opposite native winner
probabilities are a separate side clause, not claimed here. -/
theorem silent_sender_direction (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s velocity : MindState (Fin N) n T Λ) (i j : Fin N) (δ t : ℝ)
    (hj : mindActivity s j = 0) :
    rawInput (fun k ↦ d.drive (u k) (q k)
      (mindValue (Judgment.shiftRelation (s + t • velocity) i j δ) k))
      (fun k ↦ d.residue (mindTrace (Judgment.shiftRelation (s + t • velocity) i j δ) k))
      (mindRelation (Judgment.shiftRelation (s + t • velocity) i j δ))
      (mindActivity (Judgment.shiftRelation (s + t • velocity) i j δ)) i -
    rawInput (fun k ↦ d.drive (u k) (q k) (mindValue (s + t • velocity) k))
      (fun k ↦ d.residue (mindTrace (s + t • velocity) k))
      (mindRelation (s + t • velocity)) (mindActivity (s + t • velocity)) i =
        δ * t * mindActivity velocity j := by
  rw [Judgment.raw_shiftRelation,ite_eq_left rfl]
  have hx : mindActivity (s + t • velocity) j = t * mindActivity velocity j := by
    change mindActivity s j + t * mindActivity velocity j = _
    rw [hj,zero_add]
  rw [hx]
  ring

open SnapshotMind
open MeasureTheory

/-- 16.12's instantaneous obstruction, with an admitted positive-own-noise
instance. Its two physical preparations have identical complete supports,
activities, values, traces and current requirements, but opposite nonzero
race accelerations along the complete vector field. `native_focus` derives
the common initial focus from IV. `mechanisms` retains nonconstant gain,
unequal learning rates, nonzero delivery and presence. This coefficient
statement does not assert twice differentiable noisy paths or opposite
winner probabilities; the latter is the entry's separate transfer clause. -/
theorem instantaneous_snapshot_separation (e : ℝ) (he : 0 < e) :
    InstanceAdmission (mind e) ∧
    ∃ s₁ s₂ : PhysicalState 4 2 Unit Unit,
      assembledInputs (mind e).drift input focus s₁.val =
        assembledInputs (mind e).drift input focus s₂.val ∧
      mindActivity s₁.val = mindActivity s₂.val ∧
      mindValue s₁.val = mindValue s₂.val ∧
      mindTrace s₁.val = mindTrace s₂.val ∧
      (∀ i, requirementTop
        (fun x ↦ physicalReadReal (mind e).reads.output x (mindValue s₁.val i))
          (mind e).reads.actionBar =
        requirementTop
          (fun x ↦ physicalReadReal (mind e).reads.output x (mindValue s₂.val i))
            (mind e).reads.actionBar) ∧
      0 < raceAcceleration e s₁.val ∧ raceAcceleration e s₂.val < 0 := by
  refine ⟨admission he, physicalState 1, physicalState (-1), ?_⟩
  obtain ⟨hs, hx, hv, hr⟩ := snapshot e 1
  refine ⟨hs, hx, hv, hr, fun _ ↦ rfl, ?_, ?_⟩ <;>
    norm_num [physicalState, acceleration_value]

/-- The instantaneous separation on two constructed ordinary-floor runs
on their own common positive noise, with the same causal returned-act world.
Almost surely their complete initial supports, activities, vector values,
traces and current requirements coincide while their full canonical-field
race accelerations have opposite signs. The native focus, world input and
canonical field identification are proved, not run hypotheses. -/
theorem own_noise_instantaneous_snapshot_separation
    {Ω : Type*} [MeasurableSpace Ω] {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      let R₁ := (experiment he 1 G hG).supportHistory ω
      let R₂ := (experiment he (-1) G hG).supportHistory ω
      R₁.J 0 = R₂.J 0 ∧ R₁.x 0 = R₂.x 0 ∧ R₁.v 0 = R₂.v 0 ∧ R₁.r 0 = R₂.r 0 ∧
      (∀ i, requirementTop
        (fun x ↦ physicalReadReal (mind e).reads.output x (R₁.v 0 i))
          (mind e).reads.actionBar =
        requirementTop
          (fun x ↦ physicalReadReal (mind e).reads.output x (R₂.v 0 i))
            (mind e).reads.actionBar) ∧
      runAcceleration R₁ = 7 / 180 ∧ runAcceleration R₂ = -(7 / 180) ∧
      0 < runAcceleration R₁ ∧ runAcceleration R₂ < 0 := by
  filter_upwards [physicalBrownian_good_ae (experiment he 1 G hG).own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae (experiment he (-1) G hG).own.data.toPhysicalNoiseData]
    with ω h₁ h₂
  dsimp only
  rw [own_support he 1 G hG ω h₁, own_support he (-1) G hG ω h₂,
    own_acceleration he 1 G hG ω h₁, own_acceleration he (-1) G hG ω h₂]
  simp only [PhysicalGlobalData.x, PhysicalGlobalData.v, PhysicalGlobalData.r, own_start]
  norm_num
  exact ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩


end
end MindFormal.Choice
