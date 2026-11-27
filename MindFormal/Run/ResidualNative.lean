import MindFormal.Run.PhysicalSolverMeasurability
import MindFormal.Run.FiniteClockMeasurability
set_option linter.style.header false

/-! The native data retained at a restart. Residual times are durations,
not calendar times. No history or source path occurs in `CurrentMindState`. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- I, II, III and D4 carry the physical arrays. IV carries the remaining
pulse durations (zero at every inactive label); IV and V carry their two
remaining refractory durations. This ambient space contains no preparation,
absolute time, driver or record. Native reachability is a separate property. -/
abbrev CurrentMindState (N n : ℕ) (T Λ : Type*) :=
  PhysicalState N n T Λ × (Fin N → ℝ≥0) × (Bool → ℝ≥0)

/-- A physical current state with no unfinished native work exists at
every member size. This is state-space inhabitation, not a stationary law. -/
def emptyCurrentMind (N n : ℕ) (T Λ : Type*) : CurrentMindState N n T Λ :=
  (⟨0, by constructor <;> intros <;> exact le_rfl⟩, 0, 0)

/-- Carry an unfinished half-open pulse into the continuation and add the
future native selections. `max` keeps the coefficient binary even for a
prescribed history before its native consistency has been proved. -/
def residualPulse {C : Type*} (remaining : C → ℝ≥0) (pause : ℝ)
    (h : FiniteActionHistory C) (t : ℝ) (i : C) : ℝ :=
  max (if t < remaining i then 1 else 0) (historyPulse pause h t i)

/-- Every coefficient supplied to the physical solver stays binary. -/
theorem residualPulse_binary {C : Type*} (remaining : C → ℝ≥0) (pause : ℝ)
    (h : FiniteActionHistory C) (t : ℝ) (i : C) :
    residualPulse remaining pause h t i ∈ ({0, 1} : Set ℝ) := by
  unfold residualPulse
  rcases historyPulse_binary pause h t i with he | he
  · rw [he]; split_ifs <;> norm_num
  · rw [Set.mem_singleton_iff] at he
    rw [he]; split_ifs <;> norm_num

/-- The carried pulse and all new pulses are jointly measurable. -/
theorem residualPulse_joint_measurable {N : ℕ} (pause : ℝ) :
    Measurable (fun p : ((Fin N → ℝ≥0) × FiniteActionHistory (Fin N)) × ℝ ↦
      residualPulse p.1.1 pause p.1.2 p.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.max
  · exact Measurable.ite (measurableSet_lt measurable_snd
      (measurable_coe_nnreal_real.comp ((measurable_pi_apply i).comp measurable_fst.fst)))
      measurable_const measurable_const
  · exact (measurable_pi_apply i).comp (historyPulse_joint_measurable.comp
      ((measurable_const.prodMk measurable_fst.snd).prodMk measurable_snd))

/-- Equal strict future pasts give equal pulses before the comparison time;
the already live pulse is the same retained datum on both sides. -/
theorem residualPulse_before {C : Type*} (remaining : C → ℝ≥0) (pause : ℝ)
    (h k : FiniteActionHistory C) {a t : ℝ}
    (he : actionPast a h = actionPast a k) (ht : t < a) :
    residualPulse remaining pause h t = residualPulse remaining pause k t := by
  unfold residualPulse
  rw [historyPulse_before pause h k he ht]

/-- After its remaining duration, an old pulse has no further contribution. -/
theorem residualPulse_expired {C : Type*} (remaining : C → ℝ≥0) (pause : ℝ)
    (h : FiniteActionHistory C) (t : ℝ) (i : C) (ht : (remaining i : ℝ) ≤ t) :
    residualPulse remaining pause h t i = historyPulse pause h t i := by
  unfold residualPulse
  rw [ite_eq_right (not_lt.mpr ht), max_eq_right]
  rcases historyPulse_binary pause h t i with he | he
  · rw [he]
  · rw [Set.mem_singleton_iff] at he; rw [he]; norm_num

/-- A delayed first release is implemented without changing score priority:
the added guard excludes precisely times before the residual release. -/
def residualGuard {C : Type*} (remaining : ℝ≥0)
    (guard : ℝ → C → ℝ) (t : ℝ) (i : C) : ℝ :=
  min (guard t i) (t - remaining)

theorem residualGuard_qualifies {C : Type*} (remaining : ℝ≥0)
    (guard : ℝ → C → ℝ) (t : ℝ) (i : C) :
    0 ≤ residualGuard remaining guard t i ↔
      (remaining : ℝ) ≤ t ∧ 0 ≤ guard t i := by
  simp only [residualGuard, le_min_iff, sub_nonneg]
  exact and_comm

/-- A search with the extra guard is exactly an original-guard search
starting at the larger of its native release and the retained release.
Attainment, earliest qualification, all qualified rivals and fixed ties are
retained. This does not assume a winner or a separated score. -/
def NativeSearch.fromResidual {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H : ℝ} (remaining : ℝ≥0)
    (s : NativeSearch (residualGuard remaining guard) score release H)
    (hc : ∀ i, ContinuousOn (fun t ↦ guard t i) (Icc (max release remaining) H)) :
    NativeSearch guard score (max release remaining) H where
  continuous_guard := hc
  event := s.event
  attained := by
    intro t i he
    obtain ⟨hr, ht, hg⟩ := s.attained t i he
    obtain ⟨hd, hg⟩ := (residualGuard_qualifies remaining guard t i).mp hg
    exact ⟨max_le hr hd, ht, hg⟩
  earliest := by
    intro t i he u hu hut j
    have hd := (le_max_right release (remaining : ℝ)).trans hu
    have hs := s.earliest t i he u ((le_max_left _ _).trans hu) hut j
    by_contra hn
    exact (not_lt_of_ge ((residualGuard_qualifies remaining guard u j).mpr
      ⟨hd, le_of_not_gt hn⟩)) hs
  maximal := by
    intro t i he j hj
    have hd := ((residualGuard_qualifies remaining guard t i).mp
      (s.attained t i he).2.2).1
    exact s.maximal t i he j ((residualGuard_qualifies remaining guard t j).mpr ⟨hd, hj⟩)
  priority := by
    intro t i he j hj hv
    have hd := ((residualGuard_qualifies remaining guard t i).mp
      (s.attained t i he).2.2).1
    exact s.priority t i he j
      ((residualGuard_qualifies remaining guard t j).mpr ⟨hd, hj⟩) hv
  deferred := by
    intro hn t ht i
    have hd := (le_max_right release (remaining : ℝ)).trans ht.1
    have hs := s.deferred hn t ⟨(le_max_left _ _).trans ht.1, ht.2⟩ i
    by_contra hg
    exact (not_lt_of_ge ((residualGuard_qualifies remaining guard t i).mpr
      ⟨hd, le_of_not_gt hg⟩)) hs

end
end MindFormal
