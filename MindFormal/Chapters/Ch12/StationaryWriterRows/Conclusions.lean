import MindFormal.Chapters.Ch12.StationaryWriterRows.Norm
import MindFormal.Chapters.Ch12.StationaryWriterRows.Reference
import MindFormal.Chapters.Ch12.StationaryWriterRows.Derivative
import MindFormal.Chapters.Ch12.StationaryWriterRows.Innovation
import MindFormal.Tools.StationaryWriterRows.Regression
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open Set MeasureTheory ProbabilityTheory WithLp Matrix
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

abbrev nativeA (E : StateExperiment Ω N n T Λ J) (i : Fin N) :=
  rowMap ((nativeRow E i).G E.ground.μ).mulVecLin
    ((nativeRow E i).d E.ground.μ i) E.mind.drift.β
abbrev nativeRHS (E : StateExperiment Ω N n T Λ J) (i : Fin N) :=
  rowRHS ((nativeRow E i).f E.ground.μ - (nativeRow E i).Kcor E.ground.μ)
    ((nativeRow E i).h E.ground.μ i - (nativeRow E i).Kbind E.ground.μ i) E.mind.drift.β

/-- Output bundle: none of these conclusions is an admission field. -/
structure BalanceConclusions (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0) (i : Fin N) : Prop where
  timed : ∀ ω s, 0 ≤ s → ∀ j,
    let G := E.supportHistory ω
    G.W s i j - G.W 0 i j =
      (∫ r in (0 : ℝ)..s, currentGain G.data (G.input r) (G.state r) *
        (G.p r j * ((1 - G.data.β) * G.e r i + G.data.β * G.x r i) -
          ((1 - G.data.β) * G.p r j * (∑ k, G.x r k * G.W r i k) +
            G.data.β * G.x r i * G.W r i j))) + G.driver s.toNNReal (.inl (i, j))
  balance : nativeA E i ((nativeRow E i).mean E.ground.μ) = nativeRHS E i
  range : nativeRHS E i ∈ LinearMap.range (nativeA E i)
  kernel : ∀ w, nativeA E i w = nativeRHS E i ↔
    w - (nativeRow E i).mean E.ground.μ ∈ LinearMap.ker (nativeA E i)
  inverse : ∀ hA : Function.Bijective (nativeA E i),
    (nativeRow E i).mean E.ground.μ =
      (LinearEquiv.ofBijective (nativeA E i) hA).symm (nativeRHS E i)

theorem complete_balance (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) : BalanceConclusions E t i where
  timed := fun ω s hs j ↦ Judgment.row_accounting_own E ω s hs i j
  balance := native_balance E t i H
  range := (native_solutions E t i H).1
  kernel := (native_solutions E t i H).2.1
  inverse := (native_solutions E t i H).2.2

structure ResidualConclusions (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (proposed : Fin N → ℝ) : Prop where
  expansion : nativeRHS E i - nativeA E i proposed =
    (1 - E.mind.drift.β) • ((nativeRow E i).f E.ground.μ -
      ((nativeRow E i).G E.ground.μ).mulVecLin proposed - (nativeRow E i).Kcor E.ground.μ) +
    E.mind.drift.β • ((nativeRow E i).h E.ground.μ i -
      (nativeRow E i).d E.ground.μ i • proposed - (nativeRow E i).Kbind E.ground.μ i)
  error : nativeA E i ((nativeRow E i).mean E.ground.μ - proposed) =
    nativeRHS E i - nativeA E i proposed
  compatibility : nativeRHS E i - nativeA E i proposed = 0 ↔
    nativeA E i proposed = nativeA E i ((nativeRow E i).mean E.ground.μ)
  inverse : ∀ hA : Function.Bijective (nativeA E i),
    (nativeRow E i).mean E.ground.μ - proposed =
      (LinearEquiv.ofBijective (nativeA E i) hA).symm (nativeRHS E i - nativeA E i proposed) ∧
    (nativeRHS E i - nativeA E i proposed = 0 ↔ (nativeRow E i).mean E.ground.μ = proposed)

theorem complete_residual (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (i : Fin N) (H : RowRegime E t i) (proposed : Fin N → ℝ) :
    ResidualConclusions E i proposed where
  expansion := (native_residual E t i H proposed).1
  error := (native_residual E t i H proposed).2.1
  compatibility := (native_residual E t i H proposed).2.2.1
  inverse := (native_residual E t i H proposed).2.2.2

/-- A separately stipulated regression comparison, on its own sample space.
It preserves the complete predictor family, including the receiver. -/
def RegressionConclusions (μ : Measure Ω) (R : RowData Ω (Fin N)) (i : Fin N)
    (U X : ℝ) : Prop :=
  let w : Fin N → ℝ := Pi.single i (U / X)
  (∀ ω, R.e ω - ∑ j, R.x ω j * w j = 0) ∧
    (R.G μ).mulVecLin w = R.f μ ∧
    (∀ v, (R.G μ).mulVecLin v = R.f μ ↔ v = w)

/-- Reflection remains a rate in the unconditional native activity balance. -/
structure ActivityRegime (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0) (i : Fin N) : Prop where
  positive : 0 < t
  initial : Integrable (fun ω ↦ (E.supportHistory ω).x 0 i) E.ground.μ
  target : Integrable (fun ω ↦ (E.supportHistory ω).target i 0) E.ground.μ
  drift : Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
    ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
    ((E.supportHistory p.1).state p.2) (.inr (.inl i)))
    (E.ground.μ.prod (volume.restrict (Ioc 0 t)))
  push : Integrable (fun ω ↦ (E.supportHistory ω).realPush t i) E.ground.μ
  stationary : IdentDistrib (fun ω ↦ (E.supportHistory ω).x t i)
    (fun ω ↦ (E.supportHistory ω).x 0 i) E.ground.μ E.ground.μ
  stationaryDrift : ∀ s ∈ Ioc (0 : ℝ) t, IdentDistrib
    (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
      ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inr (.inl i)))
    (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
      ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inr (.inl i)))
    E.ground.μ E.ground.μ

structure ReferenceClaims (E : StateExperiment Ω N n T Λ J) : Prop where
  reference : ∀ ω s,
    assembledDrift E.mind.drift ((E.supportHistory ω).input s)
      ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) = 0 →
    ReferenceConclusions E ω s
  activity : ∀ t i, ActivityRegime E t i →
    E.mind.activity.ν * ((∫ ω, (E.supportHistory ω).target i 0 ∂E.ground.μ) -
      (∫ ω, (E.supportHistory ω).x 0 i ∂E.ground.μ)) +
      (∫ ω, (E.supportHistory ω).realPush t i ∂E.ground.μ) / t = 0
  flux : ∀ cue₀ cue₁ x₀ x₁ : ℝ,
    cue₁ * x₁ - cue₀ * x₀ = cue₀ * (x₁ - x₀) + (cue₁ - cue₀) * x₁
  regression : ∀ (μ : Measure Ω) (R : RowData Ω (Fin N)) (i : Fin N)
    (outcome : Ω → Bool) (U X : ℝ), 0 < X →
    (∀ ω, 0 < R.M ω) → (∀ ω j, R.C ω j = R.x ω j) →
    (∀ ω, R.x ω i = X * (if outcome ω then 1 else 0)) →
    (∀ ω, R.e ω = U * (if outcome ω then 1 else 0)) → (R.G μ).PosDef →
    RegressionConclusions μ R i U X
  fourCombinations : ∀ (μ : Measure Ω) (cue outcome : Ω → Bool),
    (∀ z : Bool × Bool, 0 < μ {ω | (cue ω, outcome ω) = z}) →
    ∀ (a b c : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 → ∀ v : Fin 3 → ℝ,
    (∀ᵐ ω ∂μ, a * v 0 + (if cue ω then b else 0) * v 1 +
      (if outcome ω then c else 0) * v 2 = 0) ↔ v = 0
  weightedGram : ∀ (p gain : Bool × Bool → ℝ),
    (∀ z, 0 < p z) → (∀ z, 0 < gain z) →
    ∀ (a b c : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((cueDesign a b c)ᴴ * Matrix.diagonal (fun z ↦ p z * gain z) *
      cueDesign a b c).PosDef

theorem complete_reference (E : StateExperiment Ω N n T Λ J) : ReferenceClaims E where
  reference := native_reference E
  activity := by
    intro t i H
    have hh := activity_reflection E t H.positive i H.initial H.drift
      H.push H.stationary H.stationaryDrift
    change (∫ ω, E.mind.activity.ν * ((E.supportHistory ω).target i 0 -
      (E.supportHistory ω).x 0 i) ∂E.ground.μ) +
      (∫ ω, (E.supportHistory ω).realPush t i ∂E.ground.μ) / t = 0 at hh
    rw [integral_const_mul, integral_sub H.target H.initial] at hh
    exact hh
  flux := cue_flux
  regression := indicator_regression
  fourCombinations := four_combinations_full_rank
  weightedGram := four_atom_gram

end
end MindFormal.StationaryWriterRows
