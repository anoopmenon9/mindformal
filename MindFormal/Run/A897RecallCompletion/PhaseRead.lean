import MindFormal.Equations.A897RecallCompletion.PhaseSlot
import MindFormal.Tools.A897RecallCompletion.PhaseComparison
import MindFormal.Run.A881NativeBudgets.IntervalActivity
import MindFormal.Run.A881RecallReports.Clock

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! A native V phase from the original scalar equation. The coefficient
and original innovation bounds end at the first answer, of any label,
or at phase end. The entering activity and both clocks are retained. -/
namespace MindFormal.A897RecallCompletion
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds A881NativeBudgets
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The conservative printed error, valid on every interval of one
original full-horizon null set, including random phase starts. -/
theorem native_list_tracking (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 32 →
      ∀ x target e₀ dT b : ℝ, 0 ≤ e₀ → 0 ≤ dT → 0 ≤ b →
      |activityPath E a i ω s - x| ≤ e₀ →
      (∀ u ∈ Icc s t, |targetPath E a i ω u - target| ≤ dT) →
      (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
      |activityPath E a i ω t -
        listTrajectory (E.observed.member a).activity.ν x target (t - s)| ≤ e₀ + dT + 4 * b := by
  filter_upwards [native_interval_tracking E a i 32 hlo hup]
    with ω hω s t hs hst ht x target e₀ dT b he hd hb hi htarget hnoise
  have h := hω s t hs hst ht (fun _ ↦ target) x e₀ dT b
    intervalIntegrable_const hb hi htarget hnoise
  rw [listTrajectory_expConv (E.observed.member a).activity.ν_pos] at h
  have he1 : Real.exp (-(E.observed.member a).activity.ν * (t - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [(E.observed.member a).activity.ν_pos])
  have he0 := (Real.exp_pos (-(E.observed.member a).activity.ν * (t - s))).le
  nlinarith [mul_le_mul_of_nonneg_left he1 he,
    mul_nonneg hd he0]

/-- Both printed V implications for the first actual slot after an
arbitrary phase start. Rival exclusion is a native guard condition, not
a supplied event or desired word. Post-answer suppression is separate. -/
theorem native_list_phase (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ (e : ℝ≥0), e ≤ 32 → ∀ s : ℝ, 0 ≤ s →
      s + (E.observed.member a).pause false < e →
      E.observed.release a ω false ≤ s + (E.observed.member a).pause false →
      ∀ x target e₀ dT b : ℝ, 0 ≤ e₀ → 0 ≤ dT → 0 ≤ b →
      x + (e₀ + dT + 4 * b) < (E.observed.member a).reads.actionBar →
      (E.observed.member a).reads.outputs i = true →
      |activityPath E a i ω s - x| ≤ e₀ →
      (∀ u ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
        |targetPath E a i ω u - target| ≤ dT) →
      (∀ u ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
        |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
      (∀ u ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
        nativeOutput E a ω i u.toNNReal = activityPath E a i ω u) →
      (∀ u ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
        ∀ j, j ≠ i → nativeActionGuard E a ω j u.toNNReal < 0) →
      let S := nativeClock E a e ω false
      let endpoint := listTrajectory (E.observed.member a).activity.ν x target ((e : ℝ) - s)
      let error := e₀ + dT + 4 * b
      ((E.observed.member a).reads.actionBar + error ≤ endpoint →
        ∃ t ∈ Icc s e, (S.search (phaseSlot S s)).event = some (t, i)) ∧
      ((∃ t, (S.search (phaseSlot S s)).event = some (t, i)) →
        (E.observed.member a).reads.actionBar - error ≤ endpoint) := by
  filter_upwards [native_list_tracking E a i hlo hup]
    with ω htrack e he s hs hroom hcarry x target e₀ dT b he₀ hdT hb
      hinitial hen hstart htarget hnoise houtput hrivals
  let S := nativeClock E a e ω false
  let error := e₀ + dT + 4 * b
  have hse : s ≤ e := by linarith [E.observed.pause_positive a false]
  have hstop := phaseStop_bounds S hse
  have ht (t : ℝ) (hst : t ∈ Icc s (phaseStop S s)) :
      |activityPath E a i ω t - listTrajectory (E.observed.member a).activity.ν x target (t - s)| ≤ error :=
    htrack s t hs hst.1 (hst.2.trans (hstop.2.trans (by exact_mod_cast he)))
      x target e₀ dT b he₀ hdT hb hstart
      (fun u hu ↦ htarget u ⟨hu.1, hu.2.trans hst.2⟩)
      (fun u hu ↦ hnoise u ⟨hu.1, hu.2.trans hst.2⟩)
  constructor
  · intro habove
    apply phaseSlot_event_of_qualified S i
    · exact (phaseSlot_release S hs).trans hroom.le
    · intro hnone
      have hsend : phaseStop S s = e := by simp [phaseStop, hnone]
      have heu : (e : ℝ) ∈ Icc s (phaseStop S s) := ⟨hse, hsend.symm.le⟩
      have hx := (abs_le.mp (ht e heu)).1
      change 0 ≤ residualGuard _ _ (e : ℝ) i
      rw [native_action_clock_guard E a e ω e ⟨e.coe_nonneg, le_rfl⟩,
        native_action_guard, hen, ite_eq_left rfl, houtput e heu]
      exact le_min (by dsimp [error] at hx ⊢; linarith)
        (by linarith)
    · intro t hst j hji
      rw [native_action_clock_guard E a e ω t ⟨hs.trans hst.1, hst.2.trans hstop.2⟩]
      exact (min_le_left _ _).trans_lt (hrivals t hst j hji)
  · rintro ⟨t, ht_event⟩
    change (S.search (phaseSlot S s)).event = some (t, i) at ht_event
    have ha := (S.search (phaseSlot S s)).attained t i ht_event
    have hst : t ∈ Icc s (phaseStop S s) :=
      ⟨phaseSlot_after S s t i ht_event, by simp [phaseStop, ht_event]⟩
    have hqual := ha.2.2
    change 0 ≤ residualGuard _ _ t i at hqual
    rw [native_action_clock_guard E a e ω t ⟨hs.trans hst.1, ha.2.1⟩,
      native_action_guard, hen, ite_eq_left rfl, houtput t hst] at hqual
    have hx := (abs_le.mp (ht t hst)).2
    have hm := listTrajectory_le_endpoints (x := x) (b := target)
      (E.observed.member a).activity.ν_pos.le (sub_nonneg.mpr hst.1)
      (show t - s ≤ (e : ℝ) - s by linarith [ha.2.1])
    have hm' : (E.observed.member a).reads.actionBar - error ≤
        max x (listTrajectory (E.observed.member a).activity.ν x target ((e : ℝ) - s)) := by
      linarith [(le_min_iff.mp hqual).1]
    rcases le_max_iff.mp hm' with h | h
    · exact False.elim (by dsimp [error] at h; linarith)
    · exact h

end
end MindFormal.A897RecallCompletion
