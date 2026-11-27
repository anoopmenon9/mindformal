import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One uniform four-valued input choice, independent of the original
noise realization. It changes no coefficient or loading between arms. -/
def fourLottery (μ : Measure Ω) : Measure (Fin 4 × Ω) :=
  (uniformOn (univ : Set (Fin 4))).prod μ

instance fourLottery_probability (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (fourLottery μ) := by unfold fourLottery; infer_instance

def fourEvent (A : Fin 4 → Set Ω) : Set (Fin 4 × Ω) := ⋃ i, ({i} ×ˢ A i)

omit [MeasurableSpace Ω] in
theorem fourEvent_mem (A : Fin 4 → Set Ω) (z : Fin 4 × Ω) :
    z ∈ fourEvent A ↔ z.2 ∈ A z.1 := by simp [fourEvent]

theorem fourEvent_measurable (A : Fin 4 → Set Ω) (hm : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (fourEvent A) := MeasurableSet.iUnion (fun i ↦ (measurableSet_singleton i).prod (hm i))

theorem fourEvent_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin 4 → Set Ω) (hm : ∀ i, MeasurableSet (A i)) :
    (fourLottery μ).real (fourEvent A) = (1 / 4) * ∑ i, μ.real (A i) := by
  have hd : Pairwise (fun i j : Fin 4 ↦ Disjoint ({i} ×ˢ A i) ({j} ×ˢ A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have h1 : z.1 = i := hzi.1
    have h2 : z.1 = j := hzj.1
    exact hij (h1.symm.trans h2)
  have hU (i : Fin 4) : (uniformOn (univ : Set (Fin 4))).real {i} = (1 / 4 : ℝ) := by
    rw [measureReal_def, uniformOn_univ]
    norm_num
  rw [fourEvent, measureReal_iUnion_fintype hd (fun i ↦ (measurableSet_singleton i).prod (hm i))]
  simp only [fourLottery, measureReal_prod_prod, hU, Finset.mul_sum]

def fourPrepared (d : Fin 4) : Fin 4 → Set Ω := fun i ↦ if d.val ≤ i.val then univ else ∅

theorem fourPrepared_measurable (d i : Fin 4) : MeasurableSet (fourPrepared (Ω := Ω) d i) := by
  unfold fourPrepared
  split_ifs <;> measurability

theorem fourPrepared_probability (μ : Measure Ω) [IsProbabilityMeasure μ] (d : Fin 4) :
    (fourLottery μ).real (fourEvent (fourPrepared d)) = 1 - (d.val : ℝ) / 4 := by
  rw [fourEvent_probability μ _ (fourPrepared_measurable d)]
  fin_cases d <;> norm_num [fourPrepared, Fin.sum_univ_succ]

theorem four_probability_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin 4 → Set Ω) (hm : ∀ i, MeasurableSet (A i)) (d : Fin 4) {ε : ℝ}
    (hε : ∀ i, |μ.real (A i) - (if d.val ≤ i.val then 1 else 0)| ≤ ε) :
    |(fourLottery μ).real (fourEvent A) - (1 - (d.val : ℝ) / 4)| ≤ ε := by
  have hid : (1 / 4 : ℝ) * ∑ i : Fin 4, (if d.val ≤ i.val then (1 : ℝ) else 0) =
      1 - (d.val : ℝ) / 4 := by
    fin_cases d <;> simp only [Fin.sum_univ_succ] <;> norm_num
  rw [fourEvent_probability μ A hm, ← hid, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc
    _ ≤ (1 / 4) * ∑ i, |μ.real (A i) - (if d.val ≤ i.val then 1 else 0)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 4) * ∑ _i : Fin 4, ε := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ ↦ hε i)) (by norm_num)
    _ = ε := by simp

end
end MindFormal.A695LearningValue
