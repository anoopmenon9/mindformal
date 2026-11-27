import MindFormal.Example.A695LearningValue.HelpfulTargets

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def Safe (eps t : ℝ) : Prop :=
  ∀ i, 1/5 ≤ x eps i t ∧ 1/10 ≤ r eps i t ∧
    6 ≤ w eps i 0 t ∧ w eps i 0 t ≤ 11

theorem plateau_of_safe (eps : ℝ) {T : ℝ}
    (hS : ∀ s ∈ Icc (1 / 10) T, Safe eps s) :
    ∀ s ∈ Icc 0 T, ∀ i, actualPresence (R eps) i s = 10 := by
  intro s hs i
  by_cases hsa : s ≤ 1/10
  · exact early_plateau eps i hs.1 hsa
  · apply Holding.presence_plateau
    have hr := (hS s ⟨(lt_of_not_ge hsa).le,hs.2⟩ i).2.1
    change 1 ≤ 10*r eps i s
    linarith

theorem full_weights_of_safe (eps : ℝ) {T : ℝ}
    (hS : ∀ s ∈ Icc (1 / 10) T, Safe eps s) {s : ℝ} (hs : s ∈ Icc (1 / 10) T)
    (i j : Fin 2) : 6 ≤ w eps i j s ∧ w eps i j s ≤ 11 := by
  have hP := plateau_of_safe eps hS
  rw [columns_equal eps (by linarith [hs.1])
    (fun z hz k ↦ hP z ⟨hz.1,hz.2.trans hs.2⟩ k) i j 0]
  exact (hS s hs i).2.2

theorem r_increment (eps : ℝ) (i : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    r eps i t-r eps i s=∫ z in s..t, x eps i z-r eps i z := by
  have hh := zeroReference_increment (R eps) rfl hs hst (.inr (.inr (.inr (i,()))))
  change r eps i t-r eps i s=∫ z in s..t, (R eps).data.rate ()*(x eps i z-r eps i z) at hh
  simpa only [data_rate,one_mul] using hh

/-- Every potentially reached boundary is strictly improved from the acquired
state. The hypotheses here are the closed prefix used by first contact. -/
theorem strict_faces (eps : ℝ) {T : ℝ} (hT : 1 / 10 ≤ T)
    (hS : ∀ s ∈ Icc (1 / 10) T, Safe eps s) (i : Fin 2) :
    11/50 ≤ x eps i T ∧ 1/5 ≤ r eps i T ∧
      61/10 ≤ w eps i 0 T ∧ w eps i 0 T ≤ 10 := by
  have hP := plateau_of_safe eps hS
  have hPs (s : ℝ) (hs : s ∈ Icc (1/10) T) :
      ∀ z ∈ Icc 0 s, ∀ k, actualPresence (R eps) k z = 10 :=
    fun z hz k ↦ hP z ⟨hz.1,hz.2.trans hs.2⟩ k
  have hx : 11/50 ≤ x eps i T := by
    apply integral_lower_from hT (x eps i) (fun z ↦ target eps i z-x eps i z)
      (x_continuous eps i) (x_drift_integrable eps i (by norm_num) hT)
      (fun s hs ↦ x_increment eps i (by linarith [hs.1]) hs.2)
      (by linarith [(early_lower eps i (by norm_num : (0:ℝ) ≤ 1/10) le_rfl).1])
    intro s hs hb
    have hh := target_lower_during eps (by linarith [hs.1])
      (fun k ↦ (hS s hs k).1) (full_weights_of_safe eps hS hs) i
    linarith
  have hr : 1/5 ≤ r eps i T := by
    apply integral_lower_from hT (r eps i) (fun z ↦ x eps i z-r eps i z)
      (r_continuous eps i) (((x_continuous eps i).sub (r_continuous eps i)).intervalIntegrable _ _)
      (fun s hs ↦ r_increment eps i (by linarith [hs.1]) hs.2)
      (by linarith [(early_lower eps i (by norm_num : (0:ℝ) ≤ 1/10) le_rfl).2])
    intro s hs hb
    linarith [(hS s hs i).1]
  have hwl : 61/10 ≤ w eps i 0 T := by
    apply integral_lower_from hT (w eps i 0) (wd eps i 0) (w_continuous eps i 0)
      (wd_integrable eps i 0 (by norm_num) hT)
      (fun s hs ↦ w_increment eps i 0 (by linarith [hs.1]) hs.2)
      (le_trans lowerW_at_stop.le (early_w_lower eps (by norm_num) le_rfl i 0))
    intro s hs hb
    have hh := writer_lower eps (by linarith [hs.1]) (hPs s hs) i 0
      (hS s hs i).1 (by linarith [(hS s hs i).2.2.1]) (by linarith)
    linarith
  have hwu : w eps i 0 T ≤ 10 := by
    apply integral_upper_from hT (w eps i 0) (wd eps i 0) (w_continuous eps i 0)
      (wd_integrable eps i 0 (by norm_num) hT)
      (fun s hs ↦ w_increment eps i 0 (by linarith [hs.1]) hs.2)
      (early_w_upper eps (by norm_num) le_rfl i 0)
    intro s hs hb
    exact writer_upper eps (by linarith [hs.1]) (hPs s hs) (fun k ↦ (hS s hs k).1) i 0 hb
  exact ⟨hx,hr,hwl,hwu⟩

end
end MindFormal.A695LearningValue.Helpful
