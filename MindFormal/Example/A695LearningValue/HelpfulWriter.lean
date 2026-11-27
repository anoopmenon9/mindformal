import MindFormal.Example.A695LearningValue.HelpfulBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Helpful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def wd (eps : ℝ) (i j : Fin 2) (t : ℝ) : ℝ :=
  100*((1/100)*actualPresence (R eps) j t*actualError (R eps) i t+
    (99/100)*x eps i t*(actualPresence (R eps) j t-w eps i j t))

theorem wd_original (eps : ℝ) (i j : Fin 2) (t : ℝ) :
    assembledDrift (R eps).data ((R eps).input t) ((R eps).pulse t) ((R eps).state t)
      (.inl (i,j))=wd eps i j t := by
  rw [actual_writer_drift]
  norm_num [actualGain,writerFactor,wd,R,mind,Holding.withClock,data,
    RationalMind.toInstance,EquationInstance.drift,x,w]

theorem w_increment (eps : ℝ) (i j : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    w eps i j t-w eps i j s=∫ z in s..t,wd eps i j z := by
  have hh := zeroReference_increment (R eps) rfl hs hst (.inl (i,j))
  simpa only [wd_original,w,mindRelation] using hh

theorem wd_integrable (eps : ℝ) (i j : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (wd eps i j) volume s t := by
  simpa only [wd_original] using physicalGlobal_drift_coordinate_integrable
    (R eps) (.inl (i,j)) hs hst

/-- Constant equal traced presences preserve equality of a receiver's
columns under BOTH writers, even while their sender activities differ. -/
theorem columns_equal (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s ∈ Icc 0 t, ∀ j, actualPresence (R eps) j s = 10) (i j k : Fin 2) :
    w eps i j t=w eps i k t := by
  have hone (j k : Fin 2) : w eps i j t-w eps i k t ≤ 0 := by
    apply integral_upper_from (K := 0) ht
      (fun s ↦ w eps i j s-w eps i k s) (fun s ↦ wd eps i j s-wd eps i k s)
      ((w_continuous eps i j).sub (w_continuous eps i k))
      ((wd_integrable eps i j le_rfl ht).sub (wd_integrable eps i k le_rfl ht))
      (by
        intro s hs
        rw [intervalIntegral.integral_sub (wd_integrable eps i j hs.1 hs.2)
          (wd_integrable eps i k hs.1 hs.2)]
        linarith [w_increment eps i j hs.1 hs.2,w_increment eps i k hs.1 hs.2])
      (by rw [initial_w,initial_w]; norm_num)
    intro s hs hp
    have he : wd eps i j s-wd eps i k s=
        -99*x eps i s*(w eps i j s-w eps i k s) := by
      unfold wd
      rw [hP s hs j,hP s hs k]
      ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (x_nonnegative eps i s)) hp.le
  linarith [hone j k,hone k j]

theorem pulse_bounds (eps : ℝ) (i : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (R eps).pulse t i ∧ (R eps).pulse t i ≤ 1 := by
  rw [physicalGlobal_pulse_eq _ ⟨t,ht⟩ t ⟨ht,le_rfl⟩]
  rcases historyPulse_binary ((R eps).pause true)
      (((R eps).toFinite ⟨t,ht⟩).coupledHistory true).val t i with h | h <;>
    simp_all

theorem error_row (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s ∈ Icc 0 t, ∀ j, actualPresence (R eps) j s = 10) (i j : Fin 2) :
    actualError (R eps) i t=(9/16)*(R eps).pulse t i-
      (x eps 0 t+x eps 1 t)*w eps i j t := by
  have he (k : Fin 2) := columns_equal eps ht hP i k j
  unfold actualError
  have hd : (R eps).data.drive ((R eps).input t i) ((R eps).pulse t i)
      (mindValue ((R eps).state t) i)=(9/16)*(R eps).pulse t i := by
    rw [R_input]
    norm_num [R,mind,Holding.withClock,data,RationalMind.toInstance,EquationInstance.drift]
  rw [hd]
  change (9/16)*(R eps).pulse t i-∑ k,w eps i k t*x eps k t=_
  simp only [he,Fin.sum_univ_two]
  ring

theorem wd_row (eps : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ s ∈ Icc 0 t, ∀ j, actualPresence (R eps) j s = 10) (i j : Fin 2) :
    wd eps i j t=100*((1/10)*((9/16)*(R eps).pulse t i-
      (x eps 0 t+x eps 1 t)*w eps i j t)+(99/100)*x eps i t*(10-w eps i j t)) := by
  unfold wd
  rw [hP t ⟨ht,le_rfl⟩ j,error_row eps ht hP i j]
  ring

end
end MindFormal.A695LearningValue.Helpful
