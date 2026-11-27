import MindFormal.Tools.A695GamesRoles.RetainedCalendar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles.RetainedCalendar
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def windowWeight (s : Set ℝ) (t : ℝ) : ℝ := s.indicator (fun _ ↦ 1) t

theorem windowWeight_integrable {s : Set ℝ} (hs : MeasurableSet s) (a b : ℝ) :
    IntervalIntegrable (windowWeight s) volume a b :=
  ⟨intervalIntegrable_const.1.indicator hs,intervalIntegrable_const.2.indicator hs⟩

theorem windowWeight_integral {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    (∫ s in (0:ℝ)..t,windowWeight (Ioc a b) s)=b-a := by
  have hs : Function.support (windowWeight (Ioc a b)) ⊆ Ioc 0 t := by
    intro s hs
    by_cases hmem : s ∈ Ioc a b
    · exact ⟨ha.trans_lt hmem.1,hmem.2.trans hbt⟩
    · simp [Function.mem_support,windowWeight,hmem] at hs
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs]
  change (∫ x : ℝ,(Ioc a b).indicator (fun _ ↦ (1:ℝ)) x ∂volume)=b-a
  rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le hab]
  simp

theorem freeTime_mono {rate : ℝ} (hr : 0 < rate) {j k : ℕ} (hjk : j ≤ k) :
    freeTime rate j ≤ freeTime rate k := by
  have hp := period_gt hr
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) (by linarith : 0 ≤ period rate)

theorem training_end_before {rate : ℝ} (hr : 0 < rate) {j k : ℕ} (hjk : j < k) :
    freeTime rate j+6+duration rate < freeTime rate k := by
  have hh := freeTime_mono hr (Nat.succ_le_of_lt hjk)
  rw [← training_before_next] at hh
  linarith

theorem training_disjoint {rate : ℝ} (hr : 0 < rate) {j k : ℕ} (hne : j ≠ k) :
    Disjoint (trainingReceipt rate j) (trainingReceipt rate k) := by
  apply Set.disjoint_left.mpr
  intro t hj hk
  change freeTime rate j+6 < t ∧ t ≤ freeTime rate j+6+duration rate at hj
  change freeTime rate k+6 < t ∧ t ≤ freeTime rate k+6+duration rate at hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [training_end_before hr hlt]
  · linarith [training_end_before hr hgt]

def trainingMask (rate : ℝ) (count : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range count,windowWeight (trainingReceipt rate j) t

theorem trainingMask_integrable (rate : ℝ) (count : ℕ) (a b : ℝ) :
    IntervalIntegrable (trainingMask rate count) volume a b := by
  convert IntervalIntegrable.sum (Finset.range count) (fun j _ ↦
      windowWeight_integrable (trainingReceipt_measurable rate j) a b) using 1
  funext t
  simp [trainingMask,Finset.sum_apply]

theorem trainingMask_bounds {rate : ℝ} (hr : 0 < rate) (count : ℕ) (t : ℝ) :
    trainingMask rate count t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro j _
    by_cases hj : t∈trainingReceipt rate j <;> simp [windowWeight,hj]
  · by_cases hh : ∃ j ∈ Finset.range count,t∈trainingReceipt rate j
    · obtain ⟨j,hj,htj⟩ := hh
      have he : trainingMask rate count t=1 := by
        rw [trainingMask,Finset.sum_eq_single j]
        · simp [windowWeight,htj]
        · intro k hk hkj
          have hn : t∉trainingReceipt rate k := by
            intro ht
            exact Set.disjoint_left.mp (training_disjoint hr hkj) ht htj
          simp [windowWeight,hn]
        · exact fun hn ↦ (hn hj).elim
      rw [he]
    · have he : trainingMask rate count t=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hn : t∉trainingReceipt rate j := fun ht ↦ hh ⟨j,hj,ht⟩
        simp [windowWeight,hn]
      rw [he]
      norm_num

theorem trainingMask_integral {rate t : ℝ} (hr : 0 < rate) (count : ℕ)
    (ht : freeTime rate count ≤ t) :
    (∫ s in (0:ℝ)..t,trainingMask rate count s)=(count:ℝ)*duration rate := by
  change (∫ s in (0:ℝ)..t,∑ j ∈ Finset.range count,windowWeight (trainingReceipt rate j) s)=_
  rw [intervalIntegral.integral_finsetSum]
  · have he : ∀ j ∈ Finset.range count,
        (∫ s in (0:ℝ)..t,windowWeight (trainingReceipt rate j) s)=duration rate := by
      intro j hj
      have h0 : 0 ≤ freeTime rate j := by
        dsimp [freeTime]
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith [period_gt hr])
      have he := training_end_before hr (Finset.mem_range.mp hj)
      have hd := (duration_positive hr).le
      rw [trainingReceipt,windowWeight_integral (by linarith) (by linarith) (by linarith)]
      ring
    calc
      _ = ∑ _j ∈ Finset.range count,duration rate := Finset.sum_congr rfl he
      _ = _ := by simp
  · intro j _
    exact windowWeight_integrable (trainingReceipt_measurable rate j) 0 t

end
end MindFormal.A695GamesRoles.RetainedCalendar
