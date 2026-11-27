import MindFormal.Chapters.Ch12.StationaryWriterRows.Moments
import MindFormal.Tools.StationaryWriterRows.Derivative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open ContinuousLinearMap
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem native_fixed_statistics (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i)
    (hA : Function.Bijective
      (rowMap ((nativeRow E i).G E.ground.μ).mulVecLin
        ((nativeRow E i).d E.ground.μ i) E.mind.drift.β)) :
    let R := nativeRow E i
    let μ := E.ground.μ
    let G := (R.G μ).mulVecLin.toContinuousLinearMap
    let A := continuousRowMap G (R.d μ i) E.mind.drift.β
    let u := (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv.toUnit
    HasDerivAt (fun b ↦ Ring.inverse (continuousRowMap G (R.d μ i) b)
      (rowRHS (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) b))
      ((↑(u⁻¹) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
        ((R.h μ i - R.Kbind μ i) - (R.f μ - R.Kcor μ) -
          (R.d μ i • ContinuousLinearMap.id ℝ (Fin N → ℝ) - G) (R.mean μ)))
      E.mind.drift.β := by
  dsimp only
  let R := nativeRow E i
  let μ := E.ground.μ
  let G := (R.G μ).mulVecLin.toContinuousLinearMap
  let A := continuousRowMap G (R.d μ i) E.mind.drift.β
  let u := (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv.toUnit
  have hb : A (R.mean μ) =
      rowRHS (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) E.mind.drift.β :=
    native_balance E t i H
  have hm : (↑(u⁻¹) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
      (rowRHS (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) E.mind.drift.β) = R.mean μ := by
    rw [← hb]
    exact (LinearEquiv.ofBijective A.toLinearMap hA).symm_apply_apply _
  have hu : A = (u : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) := by ext v j; rfl
  simpa only [hm] using fixed_statistics_derivative G (R.d μ i)
    (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) E.mind.drift.β u hu

theorem native_correction_comparison (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i)
    (hG : Function.Bijective ((nativeRow E i).G E.ground.μ).mulVecLin)
    (hA : Function.Bijective
      (rowMap ((nativeRow E i).G E.ground.μ).mulVecLin
        ((nativeRow E i).d E.ground.μ i) E.mind.drift.β)) :
    let R := nativeRow E i
    let μ := E.ground.μ
    let cor := (LinearEquiv.ofBijective (R.G μ).mulVecLin hG).symm (R.f μ - R.Kcor μ)
    R.mean μ - cor = E.mind.drift.β •
      (LinearEquiv.ofBijective (rowMap (R.G μ).mulVecLin (R.d μ i) E.mind.drift.β) hA).symm
        (R.h μ i - R.Kbind μ i - R.d μ i • cor) := by
  dsimp only
  exact correction_comparison _ _ _ _ _ _ _ (native_balance E t i H)
    ((LinearEquiv.ofBijective _ hG).apply_symm_apply _) hA

/-- Instantaneous full-native directions, before any state, value, focus,
returned-input or moment response is allowed to move. Their signs are the
signs of the displayed brackets; no eventual probability sign follows. -/
theorem native_instantaneous_directions (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t : ℝ) (i j : Fin N) :
    let G := E.supportHistory ω
    let M := currentGain G.data (G.input t) (G.state t)
    let prediction := ∑ k, G.W t i k * G.x t k
    HasDerivAt (fun m ↦ m * structuralBracket G.data (G.input t) (G.pulse t) (G.state t) i j)
      (structuralBracket G.data (G.input t) (G.pulse t) (G.state t) i j) M ∧
    HasDerivAt (fun b ↦ M * ((1 - b) * G.p t j * (G.e t i - prediction) +
      b * G.x t i * (G.p t j - G.W t i j)))
      (M * (G.x t i * (G.p t j - G.W t i j) - G.p t j * (G.e t i - prediction)))
      G.data.β := by
  dsimp only
  exact instantaneous_derivatives _ _ _ _ _ _ _

end
end MindFormal.StationaryWriterRows
