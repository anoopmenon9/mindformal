import MindFormal.Run.GroupsWorld.GroupGlobal
import MindFormal.Run.GroupsWorld.InputAeLocality
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MindFormal.A876FoundationsRepair
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter ItoFiltration GroupsWorld GroupsWorld.PrimitiveGroup
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {H : ℝ≥0}

/-- Accepted event information only. No equality of solutions or records
is part of this state of the finite native recursion. -/
structure Accepted (G : PrimitiveGroup μ ℱ A N n V Λ J) where
  time : Ω → WithTop ℝ≥0
  stopping : IsStoppingTime ℱ time
  hist : Ω → GroupClockHistories A N
  known : KnownAt ℱ time (emptyGroupClocks A N) hist

def Accepted.stage (r : FiniteNativeContinuation G hB H) (s : Accepted G) : G.Stage hB :=
  { r.carrier with time := s.time, stop := s.stopping, hist := s.hist, known := s.known }

def Accepted.next [ℱ.IsRightContinuous] (r : FiniteNativeContinuation G hB H)
    (s : Accepted G) : Accepted G where
  time := (s.stage r).nextTime H
  stopping := (s.stage r).nextTime_stop H
  hist := (s.stage r).nextHist H
  known := (s.stage r).nextHist_known H

def accepted [ℱ.IsRightContinuous] (r : FiniteNativeContinuation G hB H) : ℕ → Accepted G
  | 0 => ⟨fun _ ↦ 0, isStoppingTime_const ℱ 0, fun _ ↦ emptyGroupClocks A N,
      knownAt_const _ _⟩
  | k + 1 => (accepted r k).next r

def acceptedStage [ℱ.IsRightContinuous] (r : FiniteNativeContinuation G hB H) (k : ℕ) :
    G.Stage hB := (accepted r k).stage r

variable [ℱ.IsRightContinuous]

theorem accepted_inv (r : FiniteNativeContinuation G hB H) (k : ℕ) (ω : Ω) :
    (acceptedStage r k).Inv H ω := by
  cases k with
  | zero =>
    refine ⟨fun a c j hf ↦ ?_, fun a c j _ hlt ↦ ?_⟩
    · exact absurd hf (by simp [acceptedStage, accepted, Accepted.stage,
        emptyGroupClocks, emptyClocks, emptyHistory, SlotFull, emptyActionSlot])
    · exact absurd hlt (not_lt.mpr zero_le)
  | succ k =>
    refine ⟨fun a c j hf ↦ ?_, fun a c j hf hlt ↦ ?_⟩
    · change SlotFull ((censorHistory ((acceptedStage r k).nextTime H ω)
        ((acceptedStage r k).records H ω a c).val).val j) at hf
      change (censorHistory ((acceptedStage r k).nextTime H ω)
        ((acceptedStage r k).records H ω a c).val).val j =
          ((acceptedStage r k).records H ω a c).val.val j ∧
        slotTime ((censorHistory ((acceptedStage r k).nextTime H ω)
          ((acceptedStage r k).records H ω a c).val).val j) ≤
            (acceptedStage r k).nextTime H ω
      rw [censorHistory_val] at hf ⊢
      split_ifs at hf ⊢ with hle
      · exact ⟨rfl, hle⟩
      · exact absurd hf (by simp [SlotFull, emptyActionSlot])
    · change SlotFull ((censorHistory ((acceptedStage r k).nextTime H ω)
        ((acceptedStage r k).records H ω a c).val).val j)
      change slotTime (((acceptedStage r k).records H ω a c).val.val j) <
        (acceptedStage r k).nextTime H ω at hlt
      rw [censorHistory_val, ite_eq_left hlt.le]
      exact hf

theorem accepted_time_mono (r : FiniteNativeContinuation G hB H) (ω : Ω) :
    Monotone (fun k ↦ (acceptedStage r k).time ω) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (acceptedStage r k).le_nextTime H ω

theorem accepted_final_time (r : FiniteNativeContinuation G hB H)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) (ω : Ω) :
    (acceptedStage r (G.stageBound H)).time ω = ⊤ := by
  by_contra hne
  have hall : ∀ k < G.stageBound H, (acceptedStage r k).nextTime H ω ≠ ⊤ := by
    intro k hk ht
    have hm := accepted_time_mono r ω (show k + 1 ≤ G.stageBound H by omega)
    change (acceptedStage r k).nextTime H ω ≤ _ at hm
    rw [ht] at hm
    exact hne (top_le_iff.mp hm)
  have hcount : ∀ k ≤ G.stageBound H, k ≤ (acceptedStage r k).accCount H ω := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (by omega)).trans_lt ((acceptedStage r k).accCount_lt H hnull
        (accepted_inv r k ω) (hall k (by omega)))
  have hb := (hcount (G.stageBound H) le_rfl).trans
    ((acceptedStage r (G.stageBound H)).accCount_le H ω)
  simp [stageBound] at hb

/-- A candidate's accepted strict past determines its actual causal input
through its next switch, directly from its native feedback equation. -/
theorem accepted_input (r : FiniteNativeContinuation G hB H) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (acceptedStage r k).nextTime H ω →
      r.carrier.input t ω = G.world.read t (fun a ↦ (acceptedStage r k).hist ω a false) ω := by
  filter_upwards [r.input_own] with ω hi t ht
  rw [hi t]
  unfold PrimitiveWorld.read
  congr 1
  funext a
  exact (actionPast_eq_of_accept ((acceptedStage r k).hist ω a false).property
    ((acceptedStage r k).records H ω a false).property
    (fun j hf ↦ (accepted_inv r k ω).1 a false j hf |>.1)
    (fun j hf hlt ↦ (acceptedStage r k).accepted H (accepted_inv r k ω) a false j hf hlt)
    ht).symm

theorem ae_ne_clock (θ : WithTop ℝ≥0) :
    ∀ᵐ t : ℝ≥0 ∂MathFin.ItoIntegralL2.timeMeasure, (t : WithTop ℝ≥0) ≠ θ := by
  induction θ using WithTop.recTopCoe with
  | top => exact .of_forall fun _ ↦ WithTop.coe_ne_top
  | coe θ =>
    have h : ∀ᵐ t : ℝ≥0 ∂MathFin.ItoIntegralL2.timeMeasure, t ≠ θ := by
      refine ae_iff.mpr ?_
      simpa using MathFin.ItoIntegralL2.timeMeasure_singleton θ
    exact h.mono fun _ h ht ↦ h (WithTop.coe_injective ht)

/-- Only event endpoints are discarded in equation integrands; the native
records themselves retain hits at those endpoints. Entering pulses stay live. -/
theorem accepted_mode (r : FiniteNativeContinuation G hB H) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ≥0 ∂MathFin.ItoIntegralL2.timeMeasure,
      (t : WithTop ℝ≥0) ≤ (acceptedStage r k).nextTime H ω →
      r.carrier.mode t ω = fun a ↦ residualPulse (G.pulseRemaining a ω)
        ((G.member a).pause true) ((acceptedStage r k).hist ω a true).val t := by
  filter_upwards [r.mode_own] with ω hm
  filter_upwards [hm, ae_ne_clock ((acceptedStage r k).nextTime H ω)] with t hm hn ht
  rw [hm]
  funext a i
  have hh := historyPulse_eq_of_accept ((acceptedStage r k).records H ω a true).property
    (fun j hf ↦ (accepted_inv r k ω).1 a true j hf |>.1)
    (fun j hf hlt ↦ (acceptedStage r k).accepted H (accepted_inv r k ω) a true j hf hlt)
    ((G.member a).pause true) (lt_of_le_of_ne ht hn)
  simp only [residualPulse]
  rw [hh]
  rfl

end
end MindFormal.A876FoundationsRepair
