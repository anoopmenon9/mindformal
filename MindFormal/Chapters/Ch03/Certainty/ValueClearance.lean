import MindFormal.Chapters.Ch03.Certainty.RisingCorridor
set_option linter.style.header false

namespace MindFormal.Certainty
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal Topology BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 03.19 OC1/OC17: the fixed scalar weighting of ALL value elements,
shared by every output, as a continuous linear read on the complete state. -/
def weightedValue (w : Fin n → T → ℝ) (i : Fin N) :
    MindState (Fin N) n T Λ →L[ℝ] ℝ :=
  ∑ τ, ∑ b, w b τ • ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, τ))))

omit [Fintype Λ] in
/-- 03.19 OC17: the reference holds each weighted value at its initial
level while moving the selected activity and allowing the D4 traces to move. -/
theorem rising_weightedValue (w : Fin n → T → ℝ) (i : Fin N)
    (s₀ : MindState (Fin N) n T Λ) (rate : Λ → ℝ) (j : Fin N) (speed t : ℝ) :
    weightedValue w i (risingState s₀ rate j speed t) = weightedValue w i s₀ := by
  simp only [weightedValue, sum_apply, smul_apply]
  rfl

/-- 03.19 OC1/OC17: H is the unique weighted-value maximum on the
actual native output menu. A tie is excluded by strict inequalities. -/
def ValueBest (outputs : Fin N → Bool) (w : Fin n → T → ℝ) (H : Fin N)
    (s : MindState (Fin N) n T Λ) : Prop :=
  ∀ k, outputs k = true → k ≠ H → weightedValue w k s < weightedValue w H s

omit [Fintype Λ] in
/-- 03.19 OC17: strict weighted superiority on a finite output menu is
open in the full state; weights are fixed before any observed choice. -/
theorem isOpen_valueBest (outputs : Fin N → Bool) (w : Fin n → T → ℝ) (H : Fin N) :
    IsOpen {s : MindState (Fin N) n T Λ | ValueBest outputs w H s} := by
  simp only [ValueBest, ofPred_forall]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (weightedValue w k).continuous
      (weightedValue w H).continuous

/-- 03.19 OC17: the initial strict weighted gaps give a single positive
state radius preserving H's advantage around the ENTIRE explicit rising
reference. No actual value-gap preservation is assumed. -/
theorem value_radius (outputs : Fin N → Bool) (w : Fin n → T → ℝ) (H : Fin N)
    (s₀ : MindState (Fin N) n T Λ) (rate : Λ → ℝ) (j : Fin N) (speed : ℝ)
    (hb : ValueBest outputs w H s₀) :
    ∃ δ > 0, ∀ t (z : MindState (Fin N) n T Λ),
      ‖z - risingState s₀ rate j speed t‖ < δ → ValueBest outputs w H z := by
  let A : Set (MindState (Fin N) n T Λ) := {d | ValueBest outputs w H (s₀ + d)}
  have hA : IsOpen A := (isOpen_valueBest outputs w H).preimage
    (continuous_const.add continuous_id)
  have hzero : (0 : MindState (Fin N) n T Λ) ∈ A := by simpa [A] using hb
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hA 0 hzero
  refine ⟨δ, hδ, ?_⟩
  intro t z hz
  have hbest := hsub (show z - risingState s₀ rate j speed t ∈ Metric.ball 0 δ from by
    simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have he (k : Fin N) : weightedValue w k (s₀ + (z - risingState s₀ rate j speed t)) =
      weightedValue w k z := by
    rw [map_add, map_sub, rising_weightedValue]
    ring
  intro k hk hne
  simpa only [he k, he H] using hbest k hk hne

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℝ≥0}

/-- 03.19 OC17: shrinking a source corridor keeps every native strict
margin. The rising speed and all proposed state coordinates are unchanged. -/
def RisingCorridor.shrink {C : ConstantSetting L Ω N n T Λ} {j : Fin N}
    (P : RisingCorridor C j) (δ : ℝ) (hδ : 0 < δ) (hle : δ ≤ P.clearance) :
    RisingCorridor C j :=
  { P with
    clearance := δ
    clearance_pos := hδ
    focus_clearance := fun t z hz ↦ P.focus_clearance t z (hz.trans_le hle)
    rival_clearance := fun t z hz ↦ P.rival_clearance t z (hz.trans_le hle)
    terminal_qualification := fun z hz ↦ P.terminal_qualification z (hz.trans_le hle) }

/-- 03.19 OC17: derive a smaller native corridor that also protects the
initial unique weighted maximum H. No final gap or label is a source field. -/
theorem RisingCorridor.protected {C : ConstantSetting L Ω N n T Λ} {j : Fin N}
    (P : RisingCorridor C j) (w : Fin n → T → ℝ) (H : Fin N)
    (hb : ValueBest C.mind.reads.outputs w H C.start.val) :
    ∃ R : RisingCorridor C j, R.speed = P.speed ∧
      ∀ t (z : MindState (Fin N) n T Λ), ‖z - R.corridor.state t‖ < R.clearance →
        ValueBest C.mind.reads.outputs w H z := by
  obtain ⟨δ, hδ, hbest⟩ := value_radius C.mind.reads.outputs w H C.start.val C.mind.rate j
    P.speed hb
  let R := P.shrink (min P.clearance δ) (lt_min P.clearance_pos hδ) (min_le_left _ _)
  exact ⟨R, rfl, fun t z hz ↦ hbest t z (hz.trans_le (min_le_right _ _))⟩

end
end MindFormal.Certainty
