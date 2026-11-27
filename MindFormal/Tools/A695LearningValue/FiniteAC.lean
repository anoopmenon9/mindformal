import Mathlib

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped BigOperators

theorem ac_sum {ι E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).fun_add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 800000 in
-- Elaborating the finite L2 sum and its scalar-action instances needs a larger limit.
theorem ac_toLp {ι : Type*} [Fintype ι] {a b : ℝ} (v : ℝ → ι → ℝ)
    (hv : ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ v t i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ WithLp.toLp 2 (v t)) a b := by
  classical
  have he (t : ℝ) : WithLp.toLp 2 (v t) =
      ∑ i : ι, v t i • (WithLp.toLp 2 (Pi.single i 1)) := by
    ext j
    simp [Pi.single_apply]
  simp_rw [he]
  apply ac_sum
  intro i _
  have hc : AbsolutelyContinuousOnInterval
      (fun _ : ℝ ↦ (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ ι)) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  exact (hv i).fun_smul hc

end
end MindFormal.A695LearningValue
