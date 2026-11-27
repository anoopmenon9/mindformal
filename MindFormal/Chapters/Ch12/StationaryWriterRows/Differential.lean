import MindFormal.Chapters.Ch12.StationaryWriterRows.Conclusions
set_option linter.style.header false

namespace MindFormal.StationaryWriterRows
noncomputable section
open ContinuousLinearMap
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def FixedStatistics (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (hA : Function.Bijective (nativeA E i)) : Prop :=
  let R := nativeRow E i
  let μ := E.ground.μ
  let G := (R.G μ).mulVecLin.toContinuousLinearMap
  let A := continuousRowMap G (R.d μ i) E.mind.drift.β
  let u := (LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv.toUnit
  HasDerivAt (fun b ↦ Ring.inverse (continuousRowMap G (R.d μ i) b)
    (rowRHS (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) b))
    ((↑(u⁻¹) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
      ((R.h μ i - R.Kbind μ i) - (R.f μ - R.Kcor μ) -
        (R.d μ i • ContinuousLinearMap.id ℝ (Fin N → ℝ) - G) (R.mean μ))) E.mind.drift.β

structure DifferentialConclusions (E : StateExperiment Ω N n T Λ J) (i : Fin N) : Prop where
  fixed : ∀ hA : Function.Bijective (nativeA E i), FixedStatistics E i hA
  correction : ∀ (hG : Function.Bijective ((nativeRow E i).G E.ground.μ).mulVecLin)
    (hA : Function.Bijective (nativeA E i)),
    let R := nativeRow E i
    let μ := E.ground.μ
    let cor := (LinearEquiv.ofBijective (R.G μ).mulVecLin hG).symm (R.f μ - R.Kcor μ)
    R.mean μ - cor = E.mind.drift.β • (LinearEquiv.ofBijective (nativeA E i) hA).symm
      (R.h μ i - R.Kbind μ i - R.d μ i • cor)
  total : ∀ (A : ℝ → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (rhs w : ℝ → Fin N → ℝ)
    (b : ℝ) (A' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (rhs' w' : Fin N → ℝ),
    HasDerivAt A A' b → HasDerivAt rhs rhs' b → HasDerivAt w w' b →
    (∀ᶠ t in nhds b, A t (w t) = rhs t) →
    ∀ u : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ))ˣ, A b = u →
    w' = (↑(u⁻¹) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (rhs' - A' (w b))
  localDirections : ∀ ω s j,
    let G := E.supportHistory ω
    let M := currentGain G.data (G.input s) (G.state s)
    let prediction := ∑ k, G.W s i k * G.x s k
    HasDerivAt (fun m ↦ m * structuralBracket G.data (G.input s) (G.pulse s) (G.state s) i j)
      (structuralBracket G.data (G.input s) (G.pulse s) (G.state s) i j) M ∧
    HasDerivAt (fun b ↦ M * ((1 - b) * G.p s j * (G.e s i - prediction) +
      b * G.x s i * (G.p s j - G.W s i j)))
      (M * (G.x s i * (G.p s j - G.W s i j) - G.p s j * (G.e s i - prediction))) G.data.β
  moments : ∀ (β d : ℝ → ℝ) (G : ℝ → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (F H : ℝ → Fin N → ℝ) (b β' d' : ℝ) (G' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (F' H' : Fin N → ℝ),
    HasDerivAt β β' b → HasDerivAt d d' b → HasDerivAt G G' b →
    HasDerivAt F F' b → HasDerivAt H H' b →
    HasDerivAt (fun t ↦ continuousRowMap (G t) (d t) (β t))
      ((1 - β b) • G' - β' • G b +
        (β' * d b + β b * d') • ContinuousLinearMap.id ℝ (Fin N → ℝ)) b ∧
    HasDerivAt (fun t ↦ rowRHS (F t) (H t) (β t))
      ((1 - β b) • F' + β b • H' + β' • (H b - F b)) b

theorem complete_differential (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) : DifferentialConclusions E i where
  fixed := native_fixed_statistics E t i H
  correction := native_correction_comparison E t i H
  total := total_balance_differential
  localDirections := fun ω s j ↦ native_instantaneous_directions E ω s i j
  moments := moving_statistics_derivatives

end
end MindFormal.StationaryWriterRows
