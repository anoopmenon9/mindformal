import MindFormal.Example.CashDirect.Supports
import MindFormal.Example.CashDirect.Values

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def frame (changed : Bool) (j : Fin 3) : Bool := changed && decide (j=2)

theorem start_nonneg (j : Fin 3) : 0 ≤ queryStart j := by
  have hg := calendar_gaps
  fin_cases j
  · change 0 ≤ queryStart 0
    rw [start_zero]
  · change 0 ≤ queryStart 1
    linarith [hg.1]
  · change 0 ≤ queryStart 2
    linarith [hg.1,hg.2.1]

theorem window_horizon (j : Fin 3) : queryStart j+queryLength < (horizon:ℝ) := by
  have hg := calendar_gaps
  have hh := complete_horizon
  fin_cases j
  · norm_num [start_zero,queryLength,horizon]
  · change queryStart 1+queryLength < (horizon:ℝ)
    linarith [hg.2.1]
  · change queryStart 2+queryLength < (horizon:ℝ)
    linarith

theorem frame_time (j : Fin 3) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j+queryLength)) :
    queryStart 2 ≤ t ↔ j=2 := by
  have hg := calendar_gaps
  fin_cases j <;> norm_num at ⊢
  · have hs := ht.2
    change t ≤ queryStart 0+queryLength at hs
    rw [start_zero] at hs
    norm_num [queryLength] at hs
    linarith [hg.1,hg.2.1]
  · have hs := ht.2
    change t ≤ queryStart 1+queryLength at hs
    norm_num [queryLength] at hs
    linarith [hg.2.1]
  · exact ht.1.le

theorem presentation_query (changed : Bool) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j+queryLength)) :
    presentation changed t = fullSupport (frame changed j) := by
  funext i
  unfold presentation
  rw [ite_eq_left (show ∃ k : Fin 3,
    t ∈ Ioc (queryStart k) (queryStart k+queryLength) from ⟨j,ht⟩)]
  simp only [frame_time j ht,frame]

theorem presentation_quiet (changed : Bool) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j.castSucc+queryLength) (queryStart j.succ)) :
    presentation changed t = 0 := by
  have hg := calendar_gaps
  have hn : ¬ ∃ k : Fin 3, t ∈ Ioc (queryStart k) (queryStart k+queryLength) := by
    rintro ⟨k,hk⟩
    fin_cases j <;> fin_cases k <;>
      norm_num [Fin.castSucc,Fin.succ,start_zero,queryLength] at ht hk <;>
      linarith [hg.1,hg.2.1]
  funext i
  unfold presentation
  rw [ite_eq_right hn]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (changed : Bool) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG changed) ω

theorem query_target (hω : GoodRun G hG changed ω) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j+queryLength)) (i : Fin 2) :
    |(R).target (i.castAdd 2) t-target (frame changed j) i| ≤ 1/10000000000 := by
  have h := run_target_error G hG changed ω hω
    (show t ∈ Icc (0:ℝ) horizon from
      ⟨(start_nonneg j).trans ht.1.le,ht.2.trans (window_horizon j).le⟩) (i.castAdd 2)
  rwa [presentation_query changed j ht,full_support_targets] at h

theorem quiet_target (hω : GoodRun G hG changed ω) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j.castSucc+queryLength) (queryStart j.succ)) (i : Content) :
    (R).target i t ≤ 1/10000000000 := by
  have ht0 : 0 ≤ t := by
    have h := start_nonneg j.castSucc
    have hq : 0 ≤ queryLength := by norm_num [queryLength]
    linarith [ht.1]
  have hth : queryStart j.succ ≤ (horizon:ℝ) := by
    have hh := window_horizon j.succ
    have hq : 0 ≤ queryLength := by norm_num [queryLength]
    linarith
  have h := run_target_error G hG changed ω hω ⟨ht0,ht.2.trans hth⟩ i
  rw [presentation_quiet changed j ht] at h
  norm_num [normalizedTarget,pool] at h
  exact (le_abs_self _).trans h

end
end MindFormal.CashDirect
