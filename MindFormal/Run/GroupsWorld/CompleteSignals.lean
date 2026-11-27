import MindFormal.Run.GroupsWorld.CompleteRecord
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Raw native receipts and focus pulses of the constructed whole group.
The finite-window representation preserves every point value, even a sample
at a native switch; only the equation's stage mode uses time-a.e. equality. -/

namespace MindFormal.GroupsWorld.ObservedContinuation
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem actionPast_horizon (r : ObservedContinuation μ ℱ A N n V Λ J) {t S T : ℝ≥0}
    (htS : t ≤ S) (htT : t ≤ T) (ω : Ω) (a : A) :
    actionPast t (r.records S ω a false).val = actionPast t (r.records T ω a false).val := by
  rcases le_total S T with hST | hTS
  · have hr := congrArg (fun h ↦ (h false).val) (r.records_prefix hST ω a)
    rw [hr]
    exact actionPast_censorHistory (r.records T ω a false).property htS
  · have hr := congrArg (fun h ↦ (h false).val) (r.records_prefix hTS ω a)
    rw [hr]
    exact (actionPast_censorHistory (r.records S ω a false).property htT).symm

theorem pulse_horizon (r : ObservedContinuation μ ℱ A N n V Λ J) {t S T : ℝ≥0}
    (htS : t ≤ S) (htT : t ≤ T) (ω : Ω) (a : A) :
    residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
        (r.records S ω a true).val t =
      residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
        (r.records T ω a true).val t := by
  rcases le_total S T with hST | hTS
  · have hr := congrArg (fun h ↦ (h true).val) (r.records_prefix hST ω a)
    rw [hr]
    exact congrArg (fun q : Fin (N a) → ℝ ↦ fun i ↦
      max (if (t : ℝ) < r.pulseRemaining a ω i then 1 else 0) (q i))
      (historyPulse_censorHistory (r.records T ω a true).val _ htS)
  · have hr := congrArg (fun h ↦ (h true).val) (r.records_prefix hTS ω a)
    rw [hr]
    exact (congrArg (fun q : Fin (N a) → ℝ ↦ fun i ↦
      max (if (t : ℝ) < r.pulseRemaining a ω i then 1 else 0) (q i))
      (historyPulse_censorHistory (r.records S ω a true).val _ htT)).symm

def rawMode (r : ObservedContinuation μ ℱ A N n V Λ J) (t : ℝ≥0) (ω : Ω) : GroupInput A N :=
  fun a ↦ residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
    (r.records ⌈t⌉₊ ω a true).val t

theorem rawMode_horizon (r : ObservedContinuation μ ℱ A N n V Λ J)
    {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    r.rawMode t ω = fun a ↦
      residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
        (r.records H ω a true).val t :=
  funext fun a ↦ r.pulse_horizon (Nat.le_ceil t) ht ω a

theorem rawMode_progressive (r : ObservedContinuation μ ℱ A N n V Λ J) :
    Progressive ℱ r.rawMode := by
  intro T
  have hm := r.measurable_records T
  have hrem a : Measurable[ℱ T] (r.pulseRemaining a) :=
    (r.pulse_measurable a).mono (ℱ.mono zero_le) le_rfl
  let ρ (a : A) := (r.member a).pause true
  have he : (fun p : Iic T × Ω ↦ r.rawMode p.1 p.2) = fun p a ↦
      residualPulse (r.pulseRemaining a p.2) ((r.member a).pause true)
        (r.records T p.2 a true).val ((p.1 : ℝ≥0) : ℝ) :=
    funext fun p ↦ r.rawMode_horizon p.1.property p.2
  rw [he]
  let : MeasurableSpace Ω := ℱ T
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro a
  exact (residualPulse_joint_measurable (ρ a)).comp
    ((((hrem a).comp measurable_snd).prodMk
      (measurable_subtype_coe.comp ((((measurable_pi_apply true).comp
        (measurable_pi_apply a)).comp hm).comp measurable_snd))).prodMk
        (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)))

theorem rawMode_binary (r : ObservedContinuation μ ℱ A N n V Λ J) (t : ℝ≥0) (ω : Ω)
    (a : A) (i : Fin (N a)) : r.rawMode t ω a i ∈ ({0, 1} : Set ℝ) := by
  exact residualPulse_binary _ _ _ _ i

end
end MindFormal.GroupsWorld.ObservedContinuation
