import MindFormal.Run.A641Practice.Contrast
import MindFormal.Tools.A595Carried.LinearStep

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The constant-rate, zero-contrast-innovation comparison. Constancy is
required of the actual complete coefficients on the entire comparison
interval, rather than of the primitive gain or the other native writers. -/
theorem constant_contrast (G : PhysicalGlobalData N n T Λ) (i j k : Fin N)
    {t γ root : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ)
    (hloss : ∀ s ∈ Icc 0 t, contrastLoss G i s = γ)
    (hforce : ∀ s ∈ Icc 0 t, contrastForcing G i j k s = γ*root)
    (hnoise : ∀ s ∈ Icc 0 t, contrastNoise G i j k s = 0) :
    contrast G i j k t = root+(contrast G i j k 0-root)*Real.exp (-γ*t) := by
  let D := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))-
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,k))
  have hc : Continuous (contrast G i j k) := by
    unfold contrast PhysicalGlobalData.W mindRelation
    fun_prop
  have inc (z : ℝ) (hz : z ∈ Icc 0 t) :
      contrast G i j k t-contrast G i j k z = ∫ s in z..t, D s := by
    have hj := physicalGlobal_increment G (.inl (i,j)) rfl hz.1 hz.2
    have hk := physicalGlobal_increment G (.inl (i,k)) rfl hz.1 hz.2
    have hi := intervalIntegral.integral_sub
      (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) hz.1 hz.2)
      (physicalGlobal_drift_coordinate_integrable G (.inl (i,k)) hz.1 hz.2)
    have hn0 := hnoise z hz
    have hn1 := hnoise t ⟨ht,le_rfl⟩
    dsimp only [contrastNoise] at hn0 hn1
    dsimp only [contrast, PhysicalGlobalData.W, mindRelation]
    linarith only [hj, hk, hi, hn0, hn1]
  have hf (s : ℝ) (hs : s ∈ Ioo 0 t) : D s = γ*(root-contrast G i j k s) := by
    dsimp only [D]
    rw [contrast_drift, hloss s ⟨hs.1.le,hs.2.le⟩, hforce s ⟨hs.1.le,hs.2.le⟩]
    ring
  simpa only [sub_zero] using A595Carried.linear_step ht hγ (contrast G i j k) D hc inc hf

end
end MindFormal.A641Practice
