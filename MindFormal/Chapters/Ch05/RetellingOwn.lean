import MindFormal.Chapters.Ch05.RetellingHistory
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem own_presence_nonneg (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (c : Fin N) (t : ℝ) : 0 ≤ (E.supportHistory ω).p t c :=
  E.admission.presence_nonnegative _ (((E.supportHistory ω).realPath t).property.2 c)

theorem own_detailMu_nonneg (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (d c : Fin N) (t : ℝ) : 0 ≤ detailMu (E.supportHistory ω) d c t := by
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr E.admission.binding_lt_one.le)
      (own_presence_nonneg E ω c t)) (((E.supportHistory ω).realPath t).property.1 c)
  · exact mul_nonneg E.admission.binding_positive.le
      (((E.supportHistory ω).realPath t).property.1 d)

theorem own_detailLoss_nonneg (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (d c : Fin N) (t : ℝ) : 0 ≤ detailLoss (E.supportHistory ω) d c t :=
  mul_nonneg (ProjectedHistory.own_gain_pos E ω t).le (own_detailMu_nonneg E ω d c t)

/-- The innovations are the original two own-driver coordinates, on the
common full-measure construction event. They may be correlated. -/
theorem own_noise_ident (E : StateExperiment Ω N n T Λ J) (d b c i j l : Fin N) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ,
      detailNoise (E.supportHistory ω) d b c t =
        E.ownPath t.toNNReal ω (.inl (d,c))-E.ownPath t.toNNReal ω (.inl (b,c)) ∧
      sourceNoise (E.supportHistory ω) i j l t =
        E.ownPath t.toNNReal ω (.inl (i,j))-E.ownPath t.toNNReal ω (.inl (i,l)) := by
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hω t
  simp [detailNoise,sourceNoise,E.own_driver_eq hω]

/-- The receiver exposure clock is constructed from its actual gain and
activity. Equal source presences cancel only the forcing. -/
theorem source_equal_presence_history (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (i j l : Fin N) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ s ∈ Icc 0 t, (E.supportHistory ω).p s j = (E.supportHistory ω).p s l) :
    let G := E.supportHistory ω
    source G i j l t = doseRetention (ProjectedHistory.loss G i) t*source G i j l 0+
      (sourceNoise G i j l t-∫ s in (0 : ℝ)..t,
        doseKernel (ProjectedHistory.loss G i) t s*ProjectedHistory.loss G i s*sourceNoise G i j l s) := by
  dsimp only
  rw [source_history _ _ _ _ ht]
  have hz : (∫ s in (0 : ℝ)..t,
      doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s *
        sourceForcing (E.supportHistory ω) i j l s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        dsimp only
        rw [source_equal_presence (E.supportHistory ω) i j l s (hp s hs),mul_zero]
      _ = 0 := by simp
  rw [hz,add_zero]

end
end MindFormal.Retelling
