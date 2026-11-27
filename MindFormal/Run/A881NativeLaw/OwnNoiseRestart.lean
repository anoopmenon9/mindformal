import MindFormal.Run.A759CompleteRestart.CutNative
import MindFormal.Tools.BrownianStrongMarkov
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A restart interface on the same complete experiment. The carried
data include state, both residual releases, live focus and both records.
An arbitrary discovery prefix known at the cut can be adjoined. This is
an original-ground statement, not a universal measurable response kernel
or a uniform native response-probability certificate. -/

namespace MindFormal.A881NativeLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

abbrev CarriedNativeState (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) :=
  ((a : A) → MindState (Fin (N a)) (n a) (V a) (Λ a)) ×
    ((a : A) → Bool → ℝ≥0) × ((a : A) → Fin (N a) → ℝ≥0) ×
    GroupClockHistories A N

/-- Values and records of the actual run; there is no fresh preparation. -/
def carriedNativeState
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (τ : Ω → ℝ≥0) (ω : Ω) : CarriedNativeState A N n V Λ :=
  (fun a ↦ E.observed.path a (τ ω) ω,
    fun a ↦ cutRelease E.observed τ a ω,
    fun a ↦ cutPulse E.observed τ a ω,
    E.observed.records (τ ω) ω)

omit [Finite J] in
theorem carriedNativeState_measurable
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (carriedNativeState E τ) := by
  have hs (a : A) : Measurable[hτ.measurableSpace]
      (fun ω ↦ E.observed.path a (τ ω) ω) := by
    have h := ((cutObserved E.observed hτ).adapted a 0).measurable
    rw [cutFiltration_zero] at h
    simpa only [cutObserved, add_zero] using h
  have hr' (a : A) (c : Bool) : Measurable[hτ.measurableSpace]
      (fun ω ↦ cutRelease E.observed τ a ω c) :=
    cut_release_measurable E.observed hτ a c
  have hp (a : A) : Measurable[hτ.measurableSpace]
      (fun ω ↦ cutPulse E.observed τ a ω) := cut_pulse_measurable E.observed hτ a
  have hh := cut_records_measurable E.observed hτ
  let : MeasurableSpace Ω := hτ.measurableSpace
  have hr := fun a ↦ Measurable.of_eval (hr' a)
  exact (Measurable.of_eval hs).prodMk
    ((Measurable.of_eval hr).prodMk
      ((Measurable.of_eval hp).prodMk hh))

/-- At every finite stopping history, the SAME continuation satisfies
the native own-loading equations with its translated causal world. The
entire original future Brownian family is independent of all carried
native data and of any known discovery prefix; no independence of
future external-world randomness is asserted. The final identity
reconstructs the original records, including onset marks exactly once. -/
theorem same_run_restart
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {D : Type*} [MeasurableSpace D] (discovery : Ω → D)
    (hd : Measurable[hτ.measurableSpace] discovery) :
    CutNative hB E.observed.member hτ (cutObserved E.observed hτ)
        (cutEmit E.observed E.receipts τ) ∧
    Measurable[hτ.measurableSpace]
      (fun ω ↦ (carriedNativeState E τ ω, discovery ω)) ∧
    IndepFun (BrownianFiltration.futureAt B τ)
      (fun ω ↦ (carriedNativeState E τ ω, discovery ω)) μ ∧
    μ.map (BrownianFiltration.futureAt B τ) = μ.map (fun ω j t ↦ B j t ω) ∧
    ∀ H ω a c, joinHistory (τ ω)
      (actionPast (τ ω) (E.observed.records (τ ω) ω a c).val)
      ((cutObserved E.observed hτ).records H ω a c).val =
      (E.observed.records (τ ω + H) ω a c).val := by
  have hm := (carriedNativeState_measurable E hτ).prodMk hd
  refine ⟨actual_cutNative hB E floor hτ, hm, ?_, hB.map_futureAt_eq_paths hτ,
    cut_record_update E.observed hτ⟩
  exact indep_of_indep_of_le_right (hB.futureAt_indep hτ) hm.comap_le

end
end MindFormal.A881NativeLaw
