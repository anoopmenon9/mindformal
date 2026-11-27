import MindFormal.Run.A881RecallReports.Clock
import MindFormal.Run.A881NativeBudgets.IntervalActivity
import MindFormal.Equations.A881RecallReports.FullPool

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A lower full target gives a latest native answer. The actual slot's
release is paid, and every other answer is excluded on the same run. -/
theorem native_recall_latest (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ (s z L b : ℝ) (k : ℕ), 0 ≤ s → 0 ≤ b →
      z ≤ activityPath E a i ω s →
      z < (E.observed.member a).reads.actionBar + 4 * b →
      (E.observed.member a).reads.actionBar + 4 * b < L →
      let hi := referenceLatency (E.observed.member a).activity.ν L z
        ((E.observed.member a).reads.actionBar + 4 * b)
      s + hi ≤ H →
      s ≤ (nativeClock E a H ω false).release k →
      (nativeClock E a H ω false).release k ≤ s + hi →
      E.observed.release a ω false ≤ s + hi →
      (E.observed.member a).reads.outputs i = true →
      (∀ t ∈ Icc s H, nativeOutput E a ω i t.toNNReal = activityPath E a i ω t) →
      (∀ t ∈ Icc s H, L ≤ targetPath E a i ω t) →
      (∀ t ∈ Icc s H, |innovationPath E a i ω t - innovationPath E a i ω s| ≤ b) →
      (∀ t ∈ Icc s H, ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0) →
      ∃ t ∈ Icc s (s + hi), ((nativeClock E a H ω false).search k).event = some (t, i) := by
  filter_upwards [A881NativeBudgets.native_interval_lower E a i H hlo hup]
    with ω hl s z L b k hs hb hz hbelow habove
  dsimp only
  intro hH hrel hrelhi hcarry hen hout htarget hnoise hrivals
  let hi := referenceLatency (E.observed.member a).activity.ν L z
    ((E.observed.member a).reads.actionBar + 4 * b)
  have hhi : 0 < hi := reference_hit_pos (E.observed.member a).activity.ν_pos hbelow habove
  have hbnd := hl s (s + hi) hs (by linarith) hH L b hb
    (fun u hu ↦ htarget u ⟨hu.1, hu.2.trans hH⟩)
    (fun u hu ↦ hnoise u ⟨hu.1, hu.2.trans hH⟩)
  simp only [add_sub_cancel_left] at hbnd
  have hx : referenceActivity (E.observed.member a).activity.ν L z hi - 4 * b ≤
      activityPath E a i ω (s + hi) := by
    have hh := mul_le_mul_of_nonneg_left hz
      (Real.exp_pos (-(E.observed.member a).activity.ν * hi)).le
    dsimp only [referenceActivity]
    nlinarith
  rw [reference_hit_level (E.observed.member a).activity.ν_pos hbelow habove] at hx
  let S := nativeClock E a H ω false
  have hguard : 0 ≤ residualGuard (E.observed.release a ω false)
      (fun u ↦ (E.observed.member a).reads.guards false
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg u))
      (s + hi) i := by
    rw [native_action_clock_guard E a H ω (s + hi) ⟨by linarith, hH⟩,
      native_action_guard, hen, ite_eq_left rfl, hout (s + hi) ⟨by linarith, hH⟩]
    exact le_min (by linarith) (sub_nonneg.mpr hcarry)
  obtain ⟨t, ht, he⟩ := search_selects_by (S.search k) i hrelhi hH hguard (by
    intro t ht j hj
    have hts : s ≤ t := hrel.trans ht.1
    rw [native_action_clock_guard E a H ω t ⟨hs.trans hts, ht.2.trans hH⟩]
    exact (min_le_left _ _).trans_lt (hrivals t ⟨hts, ht.2.trans hH⟩ j hj))
  exact ⟨t, ⟨hrel.trans ht.1, ht.2⟩, he⟩

/-- An independent upper full target excludes every earlier answer.
The below-limit branch excludes the response through the whole deadline. -/
theorem native_recall_earliest (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ (s z U b : ℝ) (k : ℕ), 0 ≤ s → 0 ≤ b →
      activityPath E a i ω s ≤ z →
      z < (E.observed.member a).reads.actionBar - 4 * b →
      s ≤ (nativeClock E a H ω false).release k →
      (E.observed.member a).reads.outputs i = true →
      (∀ t ∈ Icc s H, nativeOutput E a ω i t.toNNReal = activityPath E a i ω t) →
      (∀ t ∈ Icc s H, targetPath E a i ω t ≤ U) →
      (∀ t ∈ Icc s H, |innovationPath E a i ω t - innovationPath E a i ω s| ≤ b) →
      (∀ t ∈ Icc s H, ∀ j, j ≠ i → nativeActionGuard E a ω j t.toNNReal < 0) →
      (∀ t j, ((nativeClock E a H ω false).search k).event = some (t, j) →
        j = i ∧ s + referenceLatency (E.observed.member a).activity.ν U z
          ((E.observed.member a).reads.actionBar - 4 * b) ≤ t) ∧
      (U ≤ (E.observed.member a).reads.actionBar - 4 * b →
        ((nativeClock E a H ω false).search k).event = none) := by
  filter_upwards [A881NativeBudgets.native_interval_upper E a i H hlo hup]
    with ω hu s z U b k hs hb hz hbelow hrel hen hout htarget hnoise hrivals
  let S := nativeClock E a H ω false
  have event_bound (t : ℝ) (j : Fin (N a)) (he : (S.search k).event = some (t, j)) :
      j = i ∧ (E.observed.member a).reads.actionBar - 4 * b ≤
        referenceActivity (E.observed.member a).activity.ν U z (t - s) := by
    have ha := (S.search k).attained t j he
    have hts : s ≤ t := hrel.trans ha.1
    have hguard := ha.2.2
    rw [native_action_clock_guard E a H ω t ⟨hs.trans hts, ha.2.1⟩] at hguard
    have hj : j = i := by
      by_contra hj
      exact (not_lt_of_ge hguard) ((min_le_left _ _).trans_lt
        (hrivals t ⟨hts, ha.2.1⟩ j hj))
    subst j
    rw [native_action_guard, hen, ite_eq_left rfl, hout t ⟨hts, ha.2.1⟩] at hguard
    have hq := (le_min_iff.mp hguard).1
    have hbnd := hu s t hs hts ha.2.1 U b hb
      (fun u hu ↦ htarget u ⟨hu.1, hu.2.trans ha.2.1⟩)
      (fun u hu ↦ hnoise u ⟨hu.1, hu.2.trans ha.2.1⟩)
    have hx : activityPath E a i ω t ≤
        referenceActivity (E.observed.member a).activity.ν U z (t - s) + 4 * b := by
      have hh := mul_le_mul_of_nonneg_left hz
        (Real.exp_pos (-(E.observed.member a).activity.ν * (t - s))).le
      dsimp only [referenceActivity]
      nlinarith
    exact ⟨rfl, by linarith⟩
  have none_of_limit (hU : U ≤ (E.observed.member a).reads.actionBar - 4 * b) :
      (S.search k).event = none := by
    cases he : (S.search k).event with
    | none => rfl
    | some p =>
      have ha := (S.search k).attained p.1 p.2 he
      have hh := (event_bound p.1 p.2 he).2
      exact False.elim ((not_lt_of_ge hh) (reference_below_limit
        (E.observed.member a).activity.ν_pos hbelow hU (sub_nonneg.mpr (hrel.trans ha.1))))
  refine ⟨?_, none_of_limit⟩
  intro t j he
  obtain ⟨hj, hbnd⟩ := event_bound t j he
  refine ⟨hj, ?_⟩
  by_cases hU : U ≤ (E.observed.member a).reads.actionBar - 4 * b
  · rw [none_of_limit hU] at he
    cases he
  · have hh := (qualification_iff (E.observed.member a).activity.ν_pos hbelow
      (lt_of_not_ge hU)).mp hbnd
    change referenceLatency (E.observed.member a).activity.ν U z
      ((E.observed.member a).reads.actionBar - 4 * b) ≤ t - s at hh
    linarith

end
end MindFormal.A881RecallReports
