import MindFormal.Run.A699Shared.OnsetCarry
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set RetainedClock
open scoped NNReal

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- Finite-window construction needs guard continuity only on that
window. Later unused release times do not extend the analytic premise. -/
def finiteSchedule (g f : ℝ → Fin N → ℝ) (H ρ : ℝ) (hp : 0 < ρ)
    (hc : ∀ i, ContinuousOn (fun t ↦ g t i) (Icc 0 H)) :
    NativeSchedule g f H ρ := by
  classical
  let chooseSearch (r : {r : ℝ // 0 ≤ r}) : NativeSearch g f r H :=
    Classical.choice (native_search_exists g f r H fun i ↦
      (hc i).mono fun _ ht ↦ ⟨r.property.trans ht.1, ht.2⟩)
  let step (r : {r : ℝ // 0 ≤ r}) : {r : ℝ // 0 ≤ r} :=
    match he : (chooseSearch r).event with
    | none => ⟨max H 0 + ρ, by positivity⟩
    | some (t, i) => ⟨t + ρ,
        add_nonneg (r.property.trans ((chooseSearch r).attained t i he).1) hp.le⟩
  let r : ℕ → {r : ℝ // 0 ≤ r} := fun n ↦ step^[n] ⟨0, le_rfl⟩
  have hr (n : ℕ) : r (n + 1) = step (r n) := Function.iterate_succ_apply' _ _ _
  refine {
    positive_pause := hp
    release := fun n ↦ r n
    initial_release := rfl
    search := fun n ↦ chooseSearch (r n)
    next_release := ?_
    terminal := ?_
  }
  · intro n t i he
    simp only [hr, step]
    split <;> simp_all
  · intro n he
    have hrel : (r (n + 1) : ℝ) = max H 0 + ρ := by
      simp only [hr, step]
      split <;> simp_all
    cases hn : (chooseSearch (r (n + 1))).event with
    | none => rfl
    | some p =>
      have ht := (chooseSearch (r (n + 1))).attained p.1 p.2 hn
      rw [hrel] at ht
      have := le_max_left H 0
      linarith [ht.1, ht.2.1]

/-- Construct the entire elapsed native clock directly from its actual
original guard and score paths, with its computed strict-prefix release. -/
def onsetSchedule (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) :
    NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (actionPast c (nativeActionHistory S)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ := by
  have hg i : ContinuousOn (fun t ↦ g t i) (Icc 0 H) := by
    simpa only [S.initial_release] using (S.search 0).continuous_guard i
  apply finiteSchedule _ _ _ _ S.positive_pause
  intro i
  apply ContinuousOn.inf
  · exact (hg i).comp (continuous_const.add continuous_id).continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1, ht.2])
  · exact (continuous_id.sub continuous_const).continuousOn

theorem onsetSchedule_history (S : NativeSchedule g f H ρ) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c ≤ H) :
    nativeActionHistory (onsetSchedule S c hc0) = onsetHistory c (nativeActionHistory S) :=
  onset_future_history S c hc0 hc _

/-- Carrying an initial release and carrying the releases created by
past events commute. This is an equivalence of actual qualification
tests; a change of negative guard magnitudes does not change priority. -/
theorem onset_release_qualification (enter : ℝ≥0) (h : FiniteActionHistory (Fin N))
    (c : ℝ) (hc : 0 ≤ c) (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    (0 ≤ residualGuard (remainingRelease c ρ enter h) (fun t ↦ g (c + t)) t i) ↔
      0 ≤ residualGuard (remainingRelease c ρ 0 h)
        (fun t ↦ residualGuard enter g (c + t)) t i := by
  have hct : 0 ≤ t + c := add_nonneg ht hc
  simp only [residualGuard_qualifies, remainingRelease, Real.coe_toNNReal',
    NNReal.coe_zero, max_le_iff, sub_le_iff_le_add, ht, hct, and_true, true_and]
  rw [add_comm t c]
  tauto

/-- An arbitrary original inherited release is retained in the new
clock. This identifies the constructed native future, including no-act,
ties, onset marks and closed deadlines, with the translated actual record. -/
theorem carried_onset_history (enter : ℝ≥0)
    (S : NativeSchedule (residualGuard enter g) f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H)
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ enter (actionPast c (nativeActionHistory S)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ) :
    nativeActionHistory F = onsetHistory c (nativeActionHistory S) := by
  have he := native_history_order_eq (onsetSchedule S c hc0) F
    (fun t ht i ↦ (onset_release_qualification enter
      (actionPast c (nativeActionHistory S)) c hc0 t ht.1 i).symm)
    (fun _ _ _ _ ↦ Iff.rfl)
  exact he.trans (onsetSchedule_history S c hc0 hc)

/-- Retaining initial pulses and both releases reproduces the actual
future attention mode. No pulse or focus event is supplied by a consumer. -/
theorem carried_onset_mode (enter : ℝ≥0)
    (S : NativeSchedule (residualGuard enter g) f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H) (pulse : Fin N → ℝ≥0)
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ enter (actionPast c (nativeActionHistory S)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    residualPulse pulse ρ (nativeActionHistory S) (c + t) i =
      residualPulse (remainingPulse c ρ pulse (actionPast c (nativeActionHistory S)))
        ρ (nativeActionHistory F) t i := by
  rw [carried_onset_history enter S c hc0 hc F,
    residualPulse_strict_split pulse c ρ t i, strict_remainingPulse S c pulse t ht i]
  rfl

end
end MindFormal.A699Shared
