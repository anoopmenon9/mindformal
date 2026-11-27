import MindFormal.Chapters.Ch05.RetellingWriter
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem detail_continuous (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) :
    Continuous (detail G d b c) := by
  unfold detail PhysicalGlobalData.W mindRelation
  fun_prop

theorem detailNoise_continuous (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) :
    Continuous (detailNoise G d b c) := by unfold detailNoise; fun_prop

theorem detailLoss_integrable (G : PhysicalGlobalData N n T Λ) (d c : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (detailLoss G d c) volume 0 t :=
  nativeWriterLoss_integrable G d c ht

theorem detailForcing_integrable (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (detailForcing G d b c) volume 0 t := by
  have h := ((physicalGlobal_drift_coordinate_integrable G (.inl (d,c)) le_rfl ht).sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (b,c)) le_rfl ht)).add
    ((detailLoss_integrable G d c ht).mul_continuousOn
      (detail_continuous G d b c).continuousOn)
  apply h.congr
  intro s _
  dsimp only
  rw [detail_drift_loss]
  ring

/-- F2.2 on every later interval of the original continuous physical run.
The noise is the difference of the two actual relation innovations. -/
theorem detail_increment (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    detail G d b c t-detail G d b c a =
      (∫ s in a..t, detailForcing G d b c s-detailLoss G d c s*detail G d b c s)+
        (detailNoise G d b c t-detailNoise G d b c a) := by
  have hd := physicalGlobal_increment G (.inl (d,c)) rfl ha hat
  have hb := physicalGlobal_increment G (.inl (b,c)) rfl ha hat
  have hi := intervalIntegral.integral_sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (d,c)) ha hat)
    (physicalGlobal_drift_coordinate_integrable G (.inl (b,c)) ha hat)
  simp_rw [detail_drift_loss] at hi
  dsimp only [detail, detailNoise, PhysicalGlobalData.W, mindRelation] at hi ⊢
  linarith

/-- F2.3 in the exact by-parts notation. The endpoint factor stays
inside the identity; no mean or predictable future factor is assumed. -/
theorem detail_history (G : PhysicalGlobalData N n T Λ) (d b c : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    detail G d b c t = doseRetention (detailLoss G d c) t*detail G d b c 0+
      (∫ s in (0 : ℝ)..t, doseKernel (detailLoss G d c) t s*detailForcing G d b c s)+
      (detailNoise G d b c t-∫ s in (0 : ℝ)..t,
        doseKernel (detailLoss G d c) t s*detailLoss G d c s*detailNoise G d b c s) := by
  apply linear_variation_kernel ht _ _ _ _ (detailLoss_integrable G d c ht)
    (detailForcing_integrable G d b c ht) (detail_continuous G d b c)
    (detailNoise_continuous G d b c)
  intro s hs
  have he := detail_increment G d b c le_rfl hs.1
  have hz : detailNoise G d b c 0 = 0 := by simp [detailNoise,G.driver_zero]
  rw [hz] at he
  linarith

theorem source_continuous (G : PhysicalGlobalData N n T Λ) (i j l : Fin N) :
    Continuous (source G i j l) := by unfold source PhysicalGlobalData.W mindRelation; fun_prop

theorem sourceNoise_continuous (G : PhysicalGlobalData N n T Λ) (i j l : Fin N) :
    Continuous (sourceNoise G i j l) := by unfold sourceNoise; fun_prop

theorem sourceForcing_integrable (G : PhysicalGlobalData N n T Λ) (i j l : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (sourceForcing G i j l) volume 0 t := by
  have h := ((physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl ht).sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,l)) le_rfl ht)).add
    ((ProjectedHistory.loss_integrable G i ht).mul_continuousOn
      (source_continuous G i j l).continuousOn)
  apply h.congr
  intro s _
  dsimp only
  rw [source_drift]
  ring

/-- F2.5 with every receiver/source coefficient and the original two
innovation increments, derived from the physical equations, not supplied. -/
theorem source_increment (G : PhysicalGlobalData N n T Λ) (i j l : Fin N)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    source G i j l t-source G i j l a =
      (∫ s in a..t, sourceForcing G i j l s-ProjectedHistory.loss G i s*source G i j l s)+
        (sourceNoise G i j l t-sourceNoise G i j l a) := by
  have hj := physicalGlobal_increment G (.inl (i,j)) rfl ha hat
  have hl := physicalGlobal_increment G (.inl (i,l)) rfl ha hat
  have hi := intervalIntegral.integral_sub
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) ha hat)
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,l)) ha hat)
  simp_rw [source_drift] at hi
  dsimp only [source,sourceNoise,PhysicalGlobalData.W,mindRelation] at hi ⊢
  linarith

/-- Source contrast, F2.5, with the receiver's actual exposure clock and
the true source-innovation difference. No equal-clock or report inference. -/
theorem source_history (G : PhysicalGlobalData N n T Λ) (i j l : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    source G i j l t = doseRetention (ProjectedHistory.loss G i) t*source G i j l 0+
      (∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss G i) t s*sourceForcing G i j l s)+
      (sourceNoise G i j l t-∫ s in (0 : ℝ)..t,
        doseKernel (ProjectedHistory.loss G i) t s*ProjectedHistory.loss G i s*sourceNoise G i j l s) := by
  apply linear_variation_kernel ht _ _ _ _ (ProjectedHistory.loss_integrable G i ht)
    (sourceForcing_integrable G i j l ht) (source_continuous G i j l)
    (sourceNoise_continuous G i j l)
  intro s hs
  have he := source_increment G i j l le_rfl hs.1
  have hz : sourceNoise G i j l 0 = 0 := by simp [sourceNoise,G.driver_zero]
  rw [hz] at he
  linarith

end
end MindFormal.Retelling
