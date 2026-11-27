import MindFormal.Example.A617PaperConsumers.FormationSmallCalendar
import MindFormal.Example.A617PaperConsumers.FormationSmallNegativeWriter
import MindFormal.Example.A617PaperConsumers.FormationWeakRefinedEnd

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def smallStart (stage : Fin 3) : ℝ := if stage = 0 then 0 else 14000

theorem smallStart_nonneg (stage : Fin 3) : 0 ≤ smallStart stage := by
  unfold smallStart
  split_ifs <;> norm_num

theorem smallStart_ready (stage : Fin 3) : smallStart stage + 10 ≤ ready := by
  unfold smallStart
  split_ifs <;> norm_num [ready]

theorem smallStart_preparation (stage : Fin 3) : stage = 0 ∨ 14000 ≤ smallStart stage := by
  by_cases hs : stage = 0
  · exact Or.inl hs
  · exact Or.inr (by simp [smallStart, hs])

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem small_preparation_seed (hs : stage ≠ 1) : SmallSeed G (smallStart stage) := by
  fin_cases stage
  · exact naive_seed
  · exact False.elim (hs rfl)
  · exact rehearsed_seed Q

theorem small_preparation_upper (hs : stage ≠ 1) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) : (G).W (smallStart stage) i j ≤ 3291 / 10000 := by
  by_cases h0 : stage = 0
  · subst stage
    rw [show smallStart 0 = (0 : ℝ) by simp [smallStart]]
    dsimp only [PhysicalGlobalData.W]
    rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω]
    unfold initialRelation
    split_ifs <;> norm_num
  · have h2 : stage = 2 := by omega
    subst stage
    rw [show smallStart 2 = (14000 : ℝ) by simp [smallStart]]
    exact (weak_endpoint_refined Q i j hi hj).2.le

theorem small_preparation_lower (hs : stage ≠ 1) (i j : Fin 6)
    (hi : i.val < 2) (hj : j.val < 2) : -(4 : ℝ) ≤ (G).W (smallStart stage) i j := by
  by_cases h0 : stage = 0
  · subst stage
    rw [show smallStart 0 = (0 : ℝ) by simp [smallStart]]
    dsimp only [PhysicalGlobalData.W]
    rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω]
    unfold initialRelation
    split_ifs <;> norm_num
  · have h2 : stage = 2 := by omega
    subst stage
    rw [show smallStart 2 = (14000 : ℝ) by simp [smallStart]]
    exact (by norm_num : -(4 : ℝ) ≤ -(1 / 1000)).trans (weak_endpoint Q i j hi hj).1.le

theorem small_preparation_C (hs : stage ≠ 1) (j : Fin 6) (hj : j.val < 2) :
    (G).W (smallStart stage) 2 j ≤ -(6 / 100 : ℝ) := by
  by_cases h0 : stage = 0
  · subst stage
    rw [show smallStart 0 = (0 : ℝ) by simp [smallStart]]
    dsimp only [PhysicalGlobalData.W]
    rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω]
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl | rfl <;> norm_num [initialRelation]
  · have h2 : stage = 2 := by omega
    subst stage
    rw [show smallStart 2 = (14000 : ℝ) by simp [smallStart]]
    exact (weak_C_upper Q (by norm_num) (weak_preparation_box Q (by norm_num)) j hj).le

theorem small_prepared_entry (hs : stage ≠ 1) : SmallSeed G ready ∧
    ∀ i : Fin 6, i.val < 2 → (G).x ready i ≤ 1 / 10 ^ 10 ∧ (G).r ready i () ≤ 1 / 10 ^ 8 :=
  small_query_seed Q (smallStart_nonneg stage) (smallStart_ready stage)
    (smallStart_preparation stage) (small_preparation_seed Q hs)
    (small_preparation_upper Q hs) (small_preparation_lower Q hs) (small_preparation_C Q hs)

theorem small_complete_query (hs : stage ≠ 1) {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ)) :
    SmallBox G ready t (301 / 1000) := by
  have E := small_prepared_entry Q hs
  apply small_query_box Q ht E.1
  have h0 := (E.2 0 (by norm_num)).1
  have h1 := (E.2 1 (by norm_num)).1
  linarith only [h0, h1]

theorem small_complete_prefix (hs : stage ≠ 1) {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ)) :
    SmallBox G (smallStart stage) t (601 / 1000) := by
  have ha := smallStart_nonneg stage
  have har : smallStart stage ≤ ready := by linarith only [smallStart_ready stage]
  have Rb := small_blank_box Q ha ⟨har, le_rfl⟩
    (smallStart_preparation stage) (small_preparation_seed Q hs)
  have Rq := small_complete_query Q hs ht
  refine ⟨Rq.global, ?_, ?_⟩
  · intro r hr i j hi hj
    by_cases hrq : r ≤ ready
    · exact Rb.upper r ⟨hr.1, hrq⟩ i j hi hj
    · exact Rq.upper r ⟨(not_le.mp hrq).le, hr.2⟩ i j hi hj
  · intro r hr
    by_cases hrq : r ≤ ready
    · exact Rb.total r ⟨hr.1, hrq⟩
    · exact (Rq.total r ⟨(not_le.mp hrq).le, hr.2⟩).trans (by norm_num)

theorem small_complete_dose (hs : stage ≠ 1) {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ)) :
    (∫ s in smallStart stage..t, (G).x s 0 + (G).x s 1) ≤ 311 / 1000 := by
  have ha := smallStart_nonneg stage
  have har : smallStart stage ≤ ready := by linarith only [smallStart_ready stage]
  have Rb := small_blank_box Q ha ⟨har, le_rfl⟩
    (smallStart_preparation stage) (small_preparation_seed Q hs)
  have db := small_blank_dose Q ha har (by norm_num [ready, horizon]) Rb
    (fun r hr i hi ↦ small_calendar_blank Q ha le_rfl (smallStart_preparation stage) hr i hi)
    (small_preparation_seed Q hs).total
  have dq := small_query_dose Q ht (small_complete_query Q hs ht)
  have hc : Continuous (fun s ↦ (G).x s 0 + (G).x s 1) := by
    unfold PhysicalGlobalData.x mindActivity
    fun_prop
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (smallStart stage) ready) (hc.intervalIntegrable ready t)
  linarith only [db, dq, he]

theorem small_late_lower (hs : stage ≠ 1) {t : ℝ} (ht : t ∈ Icc ready (horizon : ℝ))
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2)
    {u : ℝ} (hu : u ≤ 0) (hstart : u ≤ (G).W (smallStart stage) i j) :
    u - 1 / 5000 < (G).W t i j := by
  have ha := smallStart_nonneg stage
  have hat : smallStart stage ≤ t := by linarith only [smallStart_ready stage, ht.1]
  have hh := small_AB_lower_budget Q ha hat ht.2 (small_complete_prefix Q hs ht)
    i j hi hj hu hstart
  have hdose := small_complete_dose Q hs ht
  have hlen : t - smallStart stage ≤ horizon := by linarith only [ht.2, ha]
  norm_num [innovationAllowance, deliveryAmplitude, horizon] at hh hlen
  linarith only [hh, hdose, hlen]

end
end MindFormal.A617PaperConsumers.Formation
