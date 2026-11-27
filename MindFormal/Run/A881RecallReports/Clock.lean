import MindFormal.Run.CompanionAttention.ActionLatency

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_action_clock_score (a : A) (H : ℝ≥0) (ω : Ω) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) H) (i : Fin (N a)) :
    (E.observed.member a).reads.scores false
      ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg t) i =
        nativeOutput E a ω i t.toNNReal := by
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ ht]
  rfl

/-- Selection at a literal later release; no earlier slot or clock is reset. -/
theorem native_action_at_release (a : A) (H : ℝ≥0) (ω : Ω) (k : ℕ)
    (r : ℝ) (i : Fin (N a))
    (hr : (nativeClock E a H ω false).release k = r)
    (hr0 : 0 ≤ r) (hrH : r ≤ H) (hcarry : E.observed.release a ω false ≤ r)
    (hen : (E.observed.member a).reads.outputs i = true)
    (hqual : (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω i r.toNNReal)
    (hwins : ∀ j, j ≠ i →
      nativeOutput E a ω j r.toNNReal < nativeOutput E a ω i r.toNNReal) :
    ((nativeClock E a H ω false).search k).event = some (r, i) := by
  let S := nativeClock E a H ω false
  have hrel : S.release k = r := hr
  have hguard : 0 ≤ residualGuard (E.observed.release a ω false)
      (fun u ↦ (E.observed.member a).reads.guards false
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg u)) r i := by
    rw [native_action_clock_guard E a H ω r ⟨hr0, hrH⟩,
      native_action_guard, hen, ite_eq_left rfl]
    exact le_min (sub_nonneg.mpr hqual) (sub_nonneg.mpr hcarry)
  have hh := search_at_release (S.search k) i (by simpa only [hrel] using hrH)
    (by simpa only [hrel] using hguard) (by
      intro j hj _
      simpa only [hrel, native_action_clock_score E a H ω r ⟨hr0, hrH⟩] using hwins j hj)
  simpa only [hrel] using hh

/-- Only enabled, qualifying outputs participate in V's score race. -/
theorem native_action_at_release_qualified (a : A) (H : ℝ≥0) (ω : Ω) (k : ℕ)
    (r : ℝ) (i : Fin (N a))
    (hr : (nativeClock E a H ω false).release k = r)
    (hr0 : 0 ≤ r) (hrH : r ≤ H) (hcarry : E.observed.release a ω false ≤ r)
    (hen : (E.observed.member a).reads.outputs i = true)
    (hqual : (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω i r.toNNReal)
    (hwins : ∀ j, j ≠ i → (E.observed.member a).reads.outputs j = true →
      (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω j r.toNNReal →
      nativeOutput E a ω j r.toNNReal < nativeOutput E a ω i r.toNNReal) :
    ((nativeClock E a H ω false).search k).event = some (r, i) := by
  let S := nativeClock E a H ω false
  have hrel : S.release k = r := hr
  have hguard : 0 ≤ residualGuard (E.observed.release a ω false)
      (fun u ↦ (E.observed.member a).reads.guards false
        ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg u)) r i := by
    rw [native_action_clock_guard E a H ω r ⟨hr0, hrH⟩,
      native_action_guard, hen, ite_eq_left rfl]
    exact le_min (sub_nonneg.mpr hqual) (sub_nonneg.mpr hcarry)
  have hh := search_at_release (S.search k) i (by simpa only [hrel] using hrH)
    (by simpa only [hrel] using hguard) (by
      intro j hj hgj
      have hjg : 0 ≤ residualGuard (E.observed.release a ω false)
          (fun u ↦ (E.observed.member a).reads.guards false
            ((retractPath (processPath (E.observed.continuous a) H ω)).IccExtend H.coe_nonneg u)) r j := by
        simpa only [hrel] using hgj
      rw [native_action_clock_guard E a H ω r ⟨hr0, hrH⟩] at hjg
      by_cases hjout : (E.observed.member a).reads.outputs j = true
      · rw [native_action_guard, hjout, ite_eq_left rfl] at hjg
        have hq : (E.observed.member a).reads.actionBar ≤ nativeOutput E a ω j r.toNNReal :=
          sub_nonneg.mp (le_min_iff.mp hjg).1
        simpa only [hrel, native_action_clock_score E a H ω r ⟨hr0, hrH⟩] using hwins j hj hjout hq
      · simp only [native_action_guard, ite_eq_right hjout] at hjg
        have hh : (0 : ℝ) ≤ -1 := (le_min_iff.mp hjg).1
        norm_num at hh)
  simpa only [hrel] using hh

end
end MindFormal.A881RecallReports
