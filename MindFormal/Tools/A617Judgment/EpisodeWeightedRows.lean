import MindFormal.Tools.A617Judgment.EpisodeWeightedOccupation
set_option linter.style.header false

/-! Finite row version of the cumulative integration-by-parts estimate. -/
namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem sum_cumulative_mul_bound {T K : ℝ} (hT : 0 ≤ T)
    (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (c w : I → ℝ → ℝ)
    (hc : ∀ i, IntervalIntegrable (c i) volume 0 T)
    (hw : ∀ i, AbsolutelyContinuousOnInterval (w i) 0 T)
    (hprimitive : ∀ i t, t ∈ Icc 0 T → |∫ s in 0..t, c i s| ≤ J i)
    (hvalue : ∀ i, |w i T| ≤ K)
    (hvariation : ∀ i, (∫ s in 0..T, |deriv (w i) s|) ≤ K) :
    |∫ s in 0..T, ∑ i, c i s*w i s| ≤ 2*(∑ i, J i)*K := by
  have hi (i : I) : IntervalIntegrable (fun s ↦ c i s*w i s) volume 0 T :=
    (hc i).mul_continuousOn (hw i).continuousOn
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hi i)]
  calc
    _ ≤ ∑ i, |∫ s in 0..T, c i s*w i s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2*J i*K := Finset.sum_le_sum fun i _ ↦
      cumulative_mul_bound hT (hJ i) (c i) (w i) (hc i) (hw i)
        (hprimitive i) (hvalue i) (hvariation i)
    _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum]

end
end MindFormal.A617Judgment
