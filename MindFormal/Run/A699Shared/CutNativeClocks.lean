import MindFormal.Run.A699Shared.CutObserved
import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem nativeGuard_at (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    r.nativeGuard H ω a c t =
      (r.member a).reads.guards c (physicalRetract (r.path a t.toNNReal ω)) := by
  unfold ObservedContinuation.nativeGuard
  rw [show (retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg t =
    retractPath (processPath (r.continuous a) H ω) ⟨t, ht⟩ from
    Set.IccExtend_val H.coe_nonneg (retractPath (processPath (r.continuous a) H ω)) ⟨t, ht⟩]
  rfl

theorem nativeScore_at (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    r.nativeScore H ω a c t =
      (r.member a).reads.scores c (physicalRetract (r.path a t.toNNReal ω)) := by
  unfold ObservedContinuation.nativeScore
  rw [show (retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg t =
    retractPath (processPath (r.continuous a) H ω) ⟨t, ht⟩ from
    Set.IccExtend_val H.coe_nonneg (retractPath (processPath (r.continuous a) H ω)) ⟨t, ht⟩]
  rfl

theorem strict_records_horizon (c H : ℝ≥0) (ω : Ω) (a : A) (k : Bool) :
    actionPast c (r.records c ω a k).val =
      actionPast c (r.records (c + H) ω a k).val := by
  rw [r.records_prefix (show c ≤ c + H from le_self_add) ω a]
  exact actionPast_censorHistory (r.records (c + H) ω a k).property le_rfl

theorem cut_nativeGuard {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    (cutObserved r hτ).nativeGuard H ω a c t =
      r.nativeGuard (τ ω + H) ω a c (τ ω + t) := by
  have hct : (τ ω : ℝ) + t ∈ Icc 0 ((τ ω + H : ℝ≥0) : ℝ) := by
    constructor
    · exact add_nonneg (τ ω).coe_nonneg ht.1
    · change (τ ω : ℝ) + t ≤ (τ ω : ℝ) + H
      linarith [ht.2]
  rw [nativeGuard_at _ _ _ _ _ _ ht, nativeGuard_at _ _ _ _ _ _ hct]
  change (r.member a).reads.guards c (physicalRetract (r.path a (τ ω + t.toNNReal) ω)) = _
  rw [Real.toNNReal_add (τ ω).coe_nonneg ht.1, Real.toNNReal_coe]

theorem cut_nativeScore {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    (cutObserved r hτ).nativeScore H ω a c t =
      r.nativeScore (τ ω + H) ω a c (τ ω + t) := by
  have hct : (τ ω : ℝ) + t ∈ Icc 0 ((τ ω + H : ℝ≥0) : ℝ) := by
    constructor
    · exact add_nonneg (τ ω).coe_nonneg ht.1
    · change (τ ω : ℝ) + t ≤ (τ ω : ℝ) + H
      linarith [ht.2]
  rw [nativeScore_at _ _ _ _ _ _ ht, nativeScore_at _ _ _ _ _ _ hct]
  change (r.member a).reads.scores c (physicalRetract (r.path a (τ ω + t.toNNReal) ω)) = _
  rw [Real.toNNReal_add (τ ω).coe_nonneg ht.1, Real.toNNReal_coe]

/-- Both reconstructed clocks of the actual elapsed continuation are
exactly the translated native suffixes. This is equality of complete
finite timed records, with priority, no-act, closed deadlines and onset
marks inherited from the original searches. -/
theorem cut_native_records {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) :
    ((cutObserved r hτ).records H ω a c).val =
      onsetHistory (τ ω) (r.records (τ ω + H) ω a c).val := by
  let S := r.nativeSchedule (τ ω + H) ω a c
  have hex : ∃ F : NativeSchedule _ _ _ _,
      nativeActionHistory F = onsetHistory (τ ω) (nativeActionHistory S) :=
    ⟨onsetSchedule S (τ ω) (τ ω).coe_nonneg,
      onsetSchedule_history S (τ ω) (τ ω).coe_nonneg
        (show (τ ω : ℝ) ≤ (τ ω + H : ℝ≥0) from by
          exact_mod_cast (le_self_add : τ ω ≤ τ ω + H))⟩
  have hH : ((τ ω + H : ℝ≥0) : ℝ) - τ ω = H := by
    simp only [NNReal.coe_add]
    ring
  rw [hH] at hex
  obtain ⟨F, he⟩ := hex
  have hh := native_history_order_eq F ((cutObserved r hτ).nativeSchedule H ω a c)
  refine (hh ?_ ?_).trans he
  · intro t ht i
    change (0 ≤ residualGuard _ (fun t ↦ residualGuard (r.release a ω c)
      (r.nativeGuard (τ ω + H) ω a c) (τ ω + t)) t i) ↔
      0 ≤ residualGuard (cutRelease r τ a ω c)
        ((cutObserved r hτ).nativeGuard H ω a c) t i
    rw [← onset_release_qualification (r.release a ω c)
      (actionPast (τ ω) (nativeActionHistory S)) (τ ω) (τ ω).coe_nonneg t ht.1 i]
    unfold residualGuard cutRelease
    rw [strict_records_horizon r (τ ω) H ω a c, cut_nativeGuard r hτ H ω a c t ht]
    rfl
  · intro t ht i j
    change r.nativeScore (τ ω + H) ω a c (τ ω + t) i ≤
      r.nativeScore (τ ω + H) ω a c (τ ω + t) j ↔
        (cutObserved r hτ).nativeScore H ω a c t i ≤
          (cutObserved r hτ).nativeScore H ω a c t j
    rw [cut_nativeScore r hτ H ω a c t ht]

/-- The elapsed native focus mode equals the original mode at every
time, including onset and half-open pulse endpoints. -/
theorem cut_rawMode {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) (ω : Ω) :
    (cutObserved r hτ).rawMode t ω = r.rawMode (τ ω + t) ω := by
  rw [(cutObserved r hτ).rawMode_horizon le_rfl, r.rawMode_horizon le_rfl]
  funext a i
  change residualPulse (cutPulse r τ a ω) ((r.member a).pause true)
    ((cutObserved r hτ).records t ω a true).val t i = _
  rw [cut_native_records r hτ t ω a true]
  unfold cutPulse
  rw [strict_records_horizon r (τ ω) t ω a true]
  let S := r.nativeSchedule (τ ω + t) ω a true
  change residualPulse
    (RetainedClock.remainingPulse (τ ω) ((r.member a).pause true) (r.pulseRemaining a ω)
      (actionPast (τ ω) (nativeActionHistory S))) ((r.member a).pause true)
      (onsetHistory (τ ω) (nativeActionHistory S)) t i =
    residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
      (nativeActionHistory S) ((τ ω : ℝ) + t) i
  symm
  rw [residualPulse_strict_split, strict_remainingPulse S (τ ω)
    (r.pulseRemaining a ω) t t.coe_nonneg i]
  rfl

/-- The full I–III/D4 native writer evaluated on the constructed elapsed
continuation is the translated original writer. Every coordinate and both
native clocks are retained in this identity. -/
theorem cut_assembledDrift {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) (ω : Ω) (a : A) :
    assembledDrift ((cutObserved r hτ).member a).drift
      ((cutObserved r hτ).input t ω a) ((cutObserved r hτ).rawMode t ω a)
      ((cutObserved r hτ).path a t ω) =
    assembledDrift (r.member a).drift (r.input (τ ω + t) ω a)
      (r.rawMode (τ ω + t) ω a) (r.path a (τ ω + t) ω) := by
  rw [cut_rawMode]
  rfl

end
end MindFormal.A699Shared
