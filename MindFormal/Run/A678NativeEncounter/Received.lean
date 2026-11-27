import MindFormal.Run.A678NativeEncounter.Sharp
import MindFormal.Run.A678NativeEncounter.Group
import MindFormal.Tools.A678NativeEncounter.FloorIdentity
import MindFormal.Run.ResidualGroupUniqueness

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {H : ℝ} {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- The observer's own preparation and complete received forcing. The
innovation here is its actual integrated original loading, not a new noise
source. No partner state, partner parameter, or input-coding bits occur. -/
structure ReceivedFrame (H : ℝ) (N n : ℕ) (V Λ : Type*)
    [Fintype V] [Fintype Λ] where
  horizon_nonneg : 0 ≤ H
  member : PhysicalGroupMember H horizon_nonneg N n V Λ
  release : Bool → ℝ≥0
  pulse : Fin N → ℝ≥0
  input : ℝ → Fin N → ℝ
  measurable_input : Measurable input
  nonnegative_input : ∀ t ∈ Icc 0 H, 0 ≤ input t
  bounded_input : ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, ‖input t‖ ≤ U

namespace ReceivedFrame

def residual (F : ReceivedFrame H N n V Λ) :
    ResidualGroupData Unit H (fun _ ↦ N) (fun _ ↦ n) (fun _ ↦ V) (fun _ ↦ Λ) where
  equations := {
    horizon_nonneg := F.horizon_nonneg
    member := fun _ ↦ F.member
    world := {
      read := fun t _ _ ↦ F.input t
      measurable := fun _ _ _ ↦ F.measurable_input.comp (by fun_prop)
      nonnegative := fun _ _ _ t ht ↦ F.nonnegative_input t ht
      bounded := fun _ _ _ ↦ F.bounded_input } }
  releaseRemaining := fun c ↦ F.release c.2
  pulseRemaining := fun _ ↦ F.pulse

def observe (F : ReceivedFrame H N n V Λ)
    (x : C(HorizonTime H, PhysicalState N n V Λ)) (c : Bool) :=
  F.residual.observe (fun _ ↦ x) ((), c)

def Solution (F : ReceivedFrame H N n V Λ)
    (x : C(HorizonTime H, PhysicalState N n V Λ)) (h : ClockHistories N) : Prop :=
  PhysicalFixedSolution F.horizon_nonneg F.member.data
    (fun t ↦ F.input (max t 0))
    (residualPulse F.pulse (F.member.pause true) (h true).val)
    F.member.start.val F.member.driver (physicalPathValue x) ∧
  ∀ c, (h c).val = nativeActionHistory (F.observe x c)

/-- Deterministic replay is used only to prove uniqueness of the actual
received response. Inherited releases and unfinished pulses are retained. -/
theorem unique (F : ReceivedFrame H N n V Λ)
    (x y : C(HorizonTime H, PhysicalState N n V Λ)) (h k : ClockHistories N)
    (hx : F.Solution x h) (hy : F.Solution y k) : x = y ∧ h = k := by
  have lift {x : C(HorizonTime H, PhysicalState N n V Λ)} {h : ClockHistories N}
      (hs : F.Solution x h) : ResidualGroupSolution F.residual (fun _ ↦ x)
        (fun c ↦ h c.2) := by
    refine ⟨fun _ ↦ ?_, fun c ↦ hs.2 c.2⟩
    exact hs.1
  have h₁ := residual_group_unique F.residual _ _ (lift hx)
  have h₂ := residual_group_unique F.residual _ _ (lift hy)
  exact ⟨congrFun (h₁.2.trans h₂.2.symm) (),
    funext fun c ↦ congrFun (h₁.1.trans h₂.1.symm) ((), c)⟩

end ReceivedFrame

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {Ns ns : A → ℕ} {Vs Λs : A → Type*}
  [∀ a, Fintype (Vs a)] [∀ a, Fintype (Λs a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := Ns) (n := ns) (V := Vs) (Λ := Λs) hB)

def NativeReceivedRecord (a : A) (H : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂μ,
    ∃ (F : ReceivedFrame H (Ns a) (ns a) (Vs a) (Λs a))
      (x : C(HorizonTime H, PhysicalState (Ns a) (ns a) (Vs a) (Λs a))),
      F.member.data = (E.observed.member a).drift ∧
      F.member.start.val = E.observed.path a 0 ω ∧
      F.release = E.observed.release a ω ∧ F.pulse = E.observed.pulseRemaining a ω ∧
      (∀ t, F.input t = E.observed.input t.toNNReal ω a) ∧
      (∀ t c, F.member.driver t c =
        CountableScopeRepair.CompleteProjection.coordinateInnovation E a c
          ⟨t, t.property.1⟩ ω) ∧
      (∀ t, (x t).val = E.observed.path a ⟨t, t.property.1⟩ ω) ∧
      F.Solution x (E.observed.records H ω a)

/-- The abstract received-response uniqueness predicate is discharged on
the supplied actual complete continuation. All physical writers and native
clocks are the original ones, and its driver is the original innovation. -/
theorem native_received_frame (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (H : ℝ≥0) : NativeReceivedRecord E a H := by
  filter_upwards [floor_representation E floor a H, sharp_path E a floor,
    E.observed.physical, E.observed.input_locallyBounded] with ω hrep hsharp hphys hbound
  obtain ⟨hf, w, p, hw, he, _⟩ := hrep
  obtain ⟨G, hd, hs, hu, hq, hξ⟩ := hsharp
  let z := onHorizon (H := H) (nativePath E a ω)
  let x : C(HorizonTime H, PhysicalState (Ns a) (ns a) (Vs a) (Λs a)) :=
    ⟨fun t ↦ ⟨z t, hphys a ⟨t, t.property.1⟩⟩, z.continuous.subtype_mk _⟩
  have hw0 : w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    funext c
    rw [hw, ← hξ]
    exact congrFun G.driver_zero c
  have hwtrace : ∀ t i l, mindTrace (w t) i l = 0 := by
    intro t i l
    change w t (.inr (.inr (.inr (i, l)))) = 0
    rw [hw, ← hξ]
    exact G.driver_trace _ i l
  let M : PhysicalGroupMember H H.coe_nonneg (Ns a) (ns a) (Vs a) (Λs a) := {
    data := (E.observed.member a).drift
    regular := (E.admitted a).physical_regular
    rate_nonneg := fun l ↦ (E.admitted a).rate_positive l |>.le
    start := ⟨E.observed.path a 0 ω, hphys a 0⟩
    driver := w
    driver_zero := hw0
    driver_trace := hwtrace
    pause := (E.observed.member a).pause
    pause_pos := E.observed.pause_positive a
    guard := (E.observed.member a).reads.guards
    score := fun c s ↦ (E.observed.member a).reads.scores c s }
  let u : ℝ → Fin (Ns a) → ℝ := fun t ↦ E.observed.input t.toNNReal ω a
  have hum : Measurable u :=
    (measurable_pi_apply a).comp ((measurable_progressive_joint
      E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
  obtain ⟨U, hU⟩ := hbound H
  let F : ReceivedFrame H (Ns a) (ns a) (Vs a) (Λs a) := {
    horizon_nonneg := H.coe_nonneg
    member := M
    release := E.observed.release a ω
    pulse := E.observed.pulseRemaining a ω
    input := u
    measurable_input := hum
    nonnegative_input := fun t _ i ↦ E.observed.input_nonnegative _ _ a i
    bounded_input := ⟨max U 0, le_max_right _ _, fun t ht ↦
      (norm_le_pi_norm (E.observed.input t.toNNReal ω) a).trans
        ((hU _ (Real.toNNReal_le_iff_le_coe.mpr ht.2)).trans (le_max_left _ _))⟩ }
  refine ⟨F, x, rfl, rfl, rfl, rfl, fun _ ↦ rfl, hw, fun _ ↦ rfl, ?_, ?_⟩
  · let f := fun t ↦ assembledDrift M.data (u (max t 0))
      (residualPulse F.pulse (M.pause true) (E.observed.records H ω a true).val t)
      (z.IccExtend H.coe_nonneg t)
    have hfg : EqOn (nativeWriter E a ω) f (Icc 0 H) := by
      intro t ht
      dsimp only [f, nativeWriter, CountableScopeRepair.CompleteProjection.writer]
      rw [max_eq_left ht.1, E.observed.rawMode_horizon
        (Real.toNNReal_le_iff_le_coe.mpr ht.2) ω]
      dsimp only [M, F, u]
      rw [Real.coe_toNNReal t ht.1]
      congr 1
      rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg z ht]
      change E.observed.path a t.toNNReal ω = E.observed.path a ⟨t, ht.1⟩ ω
      congr 1
      ext
      exact Real.coe_toNNReal t ht.1
    have hfi := hf.congr (fun t ht ↦ hfg (by
      rw [uIoc_of_le H.coe_nonneg] at ht
      exact ⟨ht.1.le, ht.2⟩))
    have hnormal := normal_floor_identity H.coe_nonneg mindFloor
      (forcingInput H.coe_nonneg (nativeWriter E a ω) hf (E.observed.path a 0 ω) w)
      (by
        intro c hc
        simp only [forcingInput, horizonPrimitive, ContinuousMap.add_apply,
          ContinuousMap.coe_mk, ContinuousMap.const_apply, intervalIntegral.integral_same,
          add_zero, hw0]
        rcases c with ij | i | ibv | il
        · simp [mindFloor] at hc
        · exact (hphys a 0).1 i
        · simp [mindFloor] at hc
        · simp [mindFloor] at hc) z p he
    refine ⟨rfl, fun t ↦ hphys a _, hfi, ?_⟩
    change reflectedForcing H.coe_nonneg mindFloor f hfi (E.observed.path a 0 ω) w = z
    rw [← reflectedForcing_congr_on H.coe_nonneg mindFloor
      (nativeWriter E a ω) f hf hfi _ w hfg]
    exact hnormal
  · have hretract : retractPath (processPath (E.observed.continuous a) H ω) = x := by
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      change (physicalRetract (E.observed.path a (t : ℝ).toNNReal ω)).val =
        E.observed.path a ⟨t, t.property.1⟩ ω
      rw [physicalRetract_of_physical (hphys a _)]
      congr 1
      ext
      exact Real.coe_toNNReal _ t.property.1
    intro c
    change nativeActionHistory (carriedPathSchedule (E.observed.member a).reads
      (E.observed.member a).pause (E.observed.pause_positive a)
      (E.observed.release a ω) H.coe_nonneg _ c) = _
    apply native_history_eq_of_observations
    · intro t _
      exact congrArg (fun y : C(HorizonTime H,
        PhysicalState (Ns a) (ns a) (Vs a) (Λs a)) ↦
          residualGuard (E.observed.release a ω c)
            (fun s ↦ (E.observed.member a).reads.guards c
              (y.IccExtend H.coe_nonneg s)) t) hretract
    · intro t _
      exact congrArg (fun y : C(HorizonTime H,
        PhysicalState (Ns a) (ns a) (Vs a) (Λs a)) ↦
          (E.observed.member a).reads.scores c (y.IccExtend H.coe_nonneg t)) hretract

end
end MindFormal.A678NativeEncounter
