import MindFormal.Run.GroupsWorld.GroupGlobal
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Raw native receipts and focus pulses of the constructed whole group.
The finite-window representation preserves every point value, even a sample
at a native switch; only the equation's stage mode uses time-a.e. equality. -/

namespace MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

theorem records_prefix (r : NativeContinuation G hB) {S T : ℝ≥0} (hST : S ≤ T)
    (ω : Ω) (a : A) : r.records S ω a = cutClocks S (r.records T ω a) :=
  carriedProcRecords_prefix _ _ _ (G.release a) (r.continuous a)
    (r.continuous a) hST ω (fun _ _ ↦ rfl)

theorem actionPast_horizon (r : NativeContinuation G hB) {t S T : ℝ≥0}
    (htS : t ≤ S) (htT : t ≤ T) (ω : Ω) (a : A) :
    actionPast t (r.records S ω a false).val = actionPast t (r.records T ω a false).val := by
  rcases le_total S T with hST | hTS
  · have hr := congrArg (fun h ↦ (h false).val) (r.records_prefix hST ω a)
    rw [hr]
    exact actionPast_censorHistory (r.records T ω a false).property htS
  · have hr := congrArg (fun h ↦ (h false).val) (r.records_prefix hTS ω a)
    rw [hr]
    exact (actionPast_censorHistory (r.records S ω a false).property htT).symm

theorem pulse_horizon (r : NativeContinuation G hB) {t S T : ℝ≥0}
    (htS : t ≤ S) (htT : t ≤ T) (ω : Ω) (a : A) :
    residualPulse (G.pulseRemaining a ω) ((G.member a).pause true)
        (r.records S ω a true).val t =
      residualPulse (G.pulseRemaining a ω) ((G.member a).pause true)
        (r.records T ω a true).val t := by
  rcases le_total S T with hST | hTS
  · have hr := congrArg (fun h ↦ (h true).val) (r.records_prefix hST ω a)
    rw [hr]
    exact congrArg (fun q : Fin (N a) → ℝ ↦ fun i ↦
      max (if (t : ℝ) < G.pulseRemaining a ω i then 1 else 0) (q i))
      (historyPulse_censorHistory (r.records T ω a true).val _ htS)
  · have hr := congrArg (fun h ↦ (h true).val) (r.records_prefix hTS ω a)
    rw [hr]
    exact (congrArg (fun q : Fin (N a) → ℝ ↦ fun i ↦
      max (if (t : ℝ) < G.pulseRemaining a ω i then 1 else 0) (q i))
      (historyPulse_censorHistory (r.records S ω a true).val _ htT)).symm

def rawInput (r : NativeContinuation G hB) (t : ℝ≥0) (ω : Ω) : GroupInput A N :=
  G.world.read t (fun a ↦ r.records ⌈t⌉₊ ω a false) ω

def rawMode (r : NativeContinuation G hB) (t : ℝ≥0) (ω : Ω) : GroupInput A N :=
  fun a ↦ residualPulse (G.pulseRemaining a ω) ((G.member a).pause true)
    (r.records ⌈t⌉₊ ω a true).val t

theorem rawInput_horizon (r : NativeContinuation G hB) {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    r.rawInput t ω = G.world.read t (fun a ↦ r.records H ω a false) ω := by
  unfold rawInput PrimitiveWorld.read
  congr 1
  funext a
  exact r.actionPast_horizon (Nat.le_ceil t) ht ω a

theorem rawMode_horizon (r : NativeContinuation G hB) {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    r.rawMode t ω = fun a ↦
      residualPulse (G.pulseRemaining a ω) ((G.member a).pause true)
        (r.records H ω a true).val t :=
  funext fun a ↦ r.pulse_horizon (Nat.le_ceil t) ht ω a

theorem measurable_records (r : NativeContinuation G hB) (H : ℝ≥0) :
    Measurable[ℱ H] (r.records H) := by
  have hm : ∀ a c, Measurable[ℱ H] fun ω ↦ r.records H ω a c := fun a c ↦
    (measurable_carriedProcRecord _ _ _ (G.release a) (G.release_measurable a)
      (r.adapted a) (r.continuous a) H c).subtype_mk
  let : MeasurableSpace Ω := ℱ H
  exact Measurable.of_eval fun a ↦ Measurable.of_eval (hm a)

theorem rawInput_progressive (r : NativeContinuation G hB) : Progressive ℱ r.rawInput := by
  intro T
  have hm := r.measurable_records T
  have hw := G.world.progressive T
  have he : (fun p : Iic T × Ω ↦ r.rawInput p.1 p.2) =
      fun p ↦ G.world.read p.1 (fun a ↦ r.records T p.2 a false) p.2 :=
    funext fun p ↦ r.rawInput_horizon p.1.property p.2
  let f : GroupClockHistories A N → ActionHistories A N := fun h a ↦ h a false
  have hf : Measurable f := Measurable.of_eval fun a ↦
    (measurable_pi_apply false).comp (measurable_pi_apply a)
  have ha := hf.comp hm
  rw [he]
  let : MeasurableSpace Ω := ℱ T
  exact (hw.comp (measurable_fst.prodMk
    ((ha.comp measurable_snd).prodMk measurable_snd))).stronglyMeasurable

theorem rawMode_progressive (r : NativeContinuation G hB) : Progressive ℱ r.rawMode := by
  intro T
  have hm := r.measurable_records T
  have hrem a : Measurable[ℱ T] (G.pulseRemaining a) :=
    (G.pulse_measurable a).mono (ℱ.mono zero_le) le_rfl
  let ρ (a : A) := (G.member a).pause true
  have he : (fun p : Iic T × Ω ↦ r.rawMode p.1 p.2) = fun p a ↦
      residualPulse (G.pulseRemaining a p.2) ((G.member a).pause true)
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

theorem rawInput_locallyBounded (r : NativeContinuation G hB) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ U : ℝ, ∀ t ≤ H, ‖r.rawInput t ω‖ ≤ U := by
  filter_upwards [G.world.common_bound] with ω hω H
  obtain ⟨U, _, hb⟩ := hω (fun a ↦ r.records H ω a false) H
  refine ⟨U, fun t ht ↦ ?_⟩
  rw [r.rawInput_horizon ht ω]
  exact hb t ht

theorem rawInput_nonnegative (r : NativeContinuation G hB) (t : ℝ≥0) (ω : Ω) :
    0 ≤ r.rawInput t ω := G.world.nonnegative _ _ _

theorem rawInput_off_sensed (r : NativeContinuation G hB) (t : ℝ≥0) (ω : Ω)
    (a : A) (i : Fin (N a)) (hi : i ∉ (G.member a).sensed) : r.rawInput t ω a i = 0 :=
  G.world.off_sensed _ _ _ _ _ hi

theorem rawMode_binary (r : NativeContinuation G hB) (t : ℝ≥0) (ω : Ω)
    (a : A) (i : Fin (N a)) : r.rawMode t ω a i ∈ ({0, 1} : Set ℝ) := by
  exact residualPulse_binary _ _ _ _ i

end
end MindFormal.GroupsWorld.PrimitiveGroup.NativeContinuation
