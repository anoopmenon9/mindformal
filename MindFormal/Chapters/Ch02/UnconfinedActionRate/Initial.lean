import MindFormal.Chapters.Ch02.UnconfinedActionRate.Clock
set_option linter.style.header false

namespace MindFormal.UnconfinedActionRate
noncomputable section
open Set MeasureTheory UnconfinedLearning
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_search {g v : ℝ → Fin 1 → ℝ} (H : ℝ≥0)
    (s : NativeSchedule g v H 2) (hg : 0 ≤ g 0 0) :
    (s.search 0).event = some (0,0) := by
  obtain ⟨a,i,he,ha⟩ := (search_before (s.search 0) H.coe_nonneg).mpr
    ⟨0,by rw [s.initial_release],le_rfl,0,hg⟩
  have ha0 : 0 ≤ a := by
    simpa only [s.initial_release] using ((s.search 0).attained a i he).1
  have heq : a=0 := le_antisymm ha ha0
  have hi : i=0 := Subsingleton.elim _ _
  simpa only [heq,hi] using he

theorem initial_prefix {g v : ℝ → Fin 1 → ℝ} {H : ℝ}
    (s : NativeSchedule g v H 2) (hz : (s.search 0).event = some (0, 0))
    (t : ℝ) (ht : 0 < t) (ht2 : t ≤ 2) :
    actionPast t (nativeActionHistory s) =
      recordAction (emptyHistory (Fin 1)) 0 0 0 := by
  apply Subtype.ext
  funext k
  by_cases hk : k=0
  · subst k
    simp [actionPast,nativeActionHistory,hz,recordAction,ht]
  · cases he : (s.search k).event with
    | none =>
      simp [actionPast,nativeActionHistory,he,recordAction,hk,emptyActionSlot,emptyHistory]
    | some p =>
      have hlow := native_event_time_lower s k p.1 p.2 he
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have htp : t ≤ p.1 := by nlinarith
      simp [actionPast,nativeActionHistory,he,not_lt.mpr htp,recordAction,hk,emptyHistory]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem source_initial_search (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (((global ε hε G hG ω).native H false).search 0).event = some (0,0) := by
  apply initial_search H
  change contrast ((global ε hε G hG ω).state 0)-0 ≥ 0
  rw [global_zero]
  simp [contrast,mindValue]

theorem source_initial_event (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global ε hε G hG ω).event false 0 = some (0,0) := by
  have he := source_initial_search ε hε G hG ω 0
  rw [physicalGlobal_native_event,physicalGlobal_event_eq] at he
  exact ((censorNativeEvent_some 0 _ (0,0)).mp he).1

theorem source_finite_history (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (((global ε hε G hG ω).toFinite H).coupledHistory false).val =
      nativeActionHistory ((global ε hε G hG ω).native H false) := by
  rw [(physical_coupled_solution ((global ε hε G hG ω).toFinite H)).2 false]
  apply Subtype.ext
  funext k
  simp only [nativeActionHistory]
  rw [physicalGlobal_native_event]
  rfl

/-- The source's eligible act at zero toggles its actual input strictly
after zero, throughout the whole first refractory interval. -/
theorem source_input_after_zero (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hw : ∀ t h, (global ε hε G hG ω).read t h = bitWorld t h ω)
    (t : ℝ) (ht : 0 < t) (ht2 : t ≤ 2) :
    (global ε hε G hG ω).input t = fun _ ↦ 2 := by
  rw [input_from_prefix ε hε G hG ω hw 2 t ⟨ht.le,ht2⟩,
    source_finite_history]
  funext i
  exact (congrArg bitRead
    (initial_prefix _ (source_initial_search ε hε G hG ω 2) t ht ht2)).trans (bitRead_single 0)

end
end MindFormal.UnconfinedActionRate
