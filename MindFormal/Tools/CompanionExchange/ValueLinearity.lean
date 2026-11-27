import MindFormal.Tools.CompanionExchange.IndependentPresence

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open MeasureTheory
open scoped NNReal BigOperators

theorem weightedBrownian_add (H : ℝ≥0) (f f' : ℝ → ℝ) (hf' : Continuous f')
    (w v : C(ℝ≥0, ℝ)) :
    weightedBrownian H f f' (w + v : C(ℝ≥0, ℝ)) =
      weightedBrownian H f f' w + weightedBrownian H f f' v := by
  have hi (z : C(ℝ≥0, ℝ)) : IntervalIntegrable
      (fun s ↦ (z s.toNNReal - z 0) * f' s) volume 0 H :=
    (((z.continuous.comp continuous_real_toNNReal).sub continuous_const).mul hf').intervalIntegrable
      _ _
  unfold weightedBrownian
  simp only [ContinuousMap.add_apply]
  have he (s : ℝ) : (w s.toNNReal + v s.toNNReal - (w 0 + v 0)) * f' s =
      (w s.toNNReal - w 0) * f' s + (v s.toNNReal - v 0) * f' s := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (hi w) (hi v)]
  ring

theorem weightedBrownian_smul (H : ℝ≥0) (f f' : ℝ → ℝ)
    (a : ℝ) (w : C(ℝ≥0, ℝ)) :
    weightedBrownian H f f' (a • w : C(ℝ≥0, ℝ)) = a * weightedBrownian H f f' w := by
  unfold weightedBrownian
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  have he (s : ℝ) : (a * w s.toNNReal - a * w 0) * f' s =
      a * ((w s.toNNReal - w 0) * f' s) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem pathValue_sum {J : Type*} [Fintype J] (η τ : ℝ) (H : ℝ≥0)
    (p : PresenceCode) (a : J → ℝ) (w : J → C(ℝ≥0, ℝ)) :
    pathValue η τ p.1 p.2 H (∑ j, a j • w j : C(ℝ≥0, ℝ)) =
      ∑ j, a j * pathValue η τ p.1 p.2 H (w j) := by
  have hc : Continuous (inverseFactorRate η τ p.1 p.2) :=
    (inverseFactorRate_joint_continuous η τ).comp
      (f := fun s : ℝ ↦ (p,s)) (continuous_const.prodMk continuous_id)
  have hsum (s : Finset J) : weightedBrownian H
      (fun t ↦ (learningFactor η τ p.1 t)⁻¹) (inverseFactorRate η τ p.1 p.2)
      (∑ j ∈ s, a j • w j : C(ℝ≥0, ℝ)) =
      ∑ j ∈ s, a j * weightedBrownian H
        (fun t ↦ (learningFactor η τ p.1 t)⁻¹) (inverseFactorRate η τ p.1 p.2) (w j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [weightedBrownian]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [weightedBrownian_add _ _ _ hc, weightedBrownian_smul, ih]
  unfold pathValue
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end MindFormal.CompanionExchange
