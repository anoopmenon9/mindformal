import MindFormal.Equations.NativeCompletion
import MindFormal.Equations.NativeRecursion
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set

/-- A deterministic native clock consequence, used only after the complete
physical equations establish the guard inequalities. -/
theorem two_immediate_releases {g v : ℝ → Fin 6 → ℝ} {p : ℝ}
    (S : NativeSchedule g v (21 / 100) p) (hp : p = 1 / 5)
    (hstart : ∀ i, g 0 i < 0)
    (hother : ∀ t ∈ Icc (0 : ℝ) (21 / 100), ∀ i, i ≠ 2 → g t i < 0)
    (hqual : ∀ t ∈ Icc (1 / 100 : ℝ) (21 / 100), 0 ≤ g t 2) :
    ∃ t, 0 < t ∧ t ≤ 1 / 100 ∧
      (S.search 0).event = some (t,2) ∧
      (S.search 1).event = some (t+1 / 5,2) ∧
      ∀ k, 2 ≤ k → (S.search k).event = none := by
  subst p
  obtain ⟨t,i,he,ht⟩ := native_qualified_by (S.search 0)
    (show (1 / 100 : ℝ) ∈ Icc (S.release 0) (21 / 100) by
      rw [S.initial_release]; norm_num) 2 (hqual _ ⟨le_rfl,by norm_num⟩)
  have ha := (S.search 0).attained t i he
  rw [S.initial_release] at ha
  have hi : i = 2 := by
    by_contra hi
    exact (not_lt_of_ge ha.2.2) (hother t ⟨ha.1,ha.2.1⟩ i hi)
  subst i
  have ht0 : 0 < t := by
    by_contra hh
    have hz : t = 0 := le_antisymm (le_of_not_gt hh) ha.1
    rw [hz] at ha
    exact (not_lt_of_ge ha.2.2) (hstart 2)
  have hrel := S.next_release 0 t 2 he
  have hrH : S.release 1 ≤ 21 / 100 := by rw [hrel]; linarith
  have hr0 : (1 / 100 : ℝ) ≤ S.release 1 := by rw [hrel]; linarith
  have hc : ∀ j, 0 ≤ g (S.release 1) j → j = 2 := by
    intro j hj
    by_contra hh
    exact (not_lt_of_ge hj) (hother _ ⟨by linarith,hrH⟩ j hh)
  have he1 := (native_release_iff (S.search 1) hrH 2).mpr
    ⟨hqual _ ⟨hr0,hrH⟩,fun j hj ↦ by rw [hc j hj],
      fun j hj _ ↦ by rw [hc j hj]⟩
  have he1' : (S.search 1).event = some (t+1 / 5,2) := by
    simpa only [hrel] using he1
  refine ⟨t,ht0,ht,he,he1',?_⟩
  intro k hk
  cases heK : (S.search k).event with
  | none => rfl
  | some p =>
    have hlo := native_event_time_lower S k p.1 p.2 heK
    have hhi := ((S.search k).attained p.1 p.2 heK).2.1
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num at hlo
    nlinarith

end
end MindFormal.CompanionNativeSupport
