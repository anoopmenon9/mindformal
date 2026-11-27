import MindFormal.Tools.CompanionObservation.PairedPaths
import MindFormal.Run.SupportHistory
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false

namespace MindFormal.CompanionObservation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology BrownianFiltration
open scoped NNReal ENNReal
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def relationPath (E : StateExperiment Ω N n T Λ J) (i j : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ := (E.supportHistory ω).state t (.inl (i, j))

/-- The entire native II writer, including both activity factors,
value/presence terms, the full pool and the actual world/focus input. -/
def relationWriter (E : StateExperiment Ω N n T Λ J) (i j : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  let G := E.supportHistory ω
  G.state 0 (.inl (i, j)) +
    ∫ s in (0 : ℝ)..(t : ℝ), assembledDrift G.data (G.input s) (G.pulse s)
      (G.state s) (.inl (i, j))

/-- The printed paired additive calibration on actual admitted runs.
No equality of brackets, path laws, or separating events is a field.
The row identity is required only through the observation deadline. -/
structure NativeRelationPair (Ω : Type*) [MeasurableSpace Ω]
    (N n : ℕ) (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (H : ℝ≥0) (ε c : ℝ) where
  experiment : Fin 2 → StateExperiment Ω N n T Λ J
  same_ground : ∀ k, (experiment k).ground = (experiment 0).ground
  i : Fin 2 → Fin N
  j : Fin 2 → Fin N
  row : Fin 2 → J → ℝ
  row_energy : ∀ k, loadNormSq (row k) = ε ^ 2
  row_cross : (∑ l, row 0 l * row 1 l) = ε ^ 2 * c
  additive : ∀ k, ∀ᵐ ω ∂(experiment 0).ground.μ, ∀ t : ℝ≥0, t ≤ H →
    ((experiment k).supportHistory ω).driver t (.inl (i k, j k)) =
      loadedSum (row k) (experiment 0).ground.brownian t ω
  writer_measurable : ∀ k t, Measurable (relationWriter (experiment k) (i k) (j k) t)
  writer_continuous : ∀ k, ∀ᵐ ω ∂(experiment 0).ground.μ,
    ContinuousOn (fun t ↦ relationWriter (experiment k) (i k) (j k) t ω) (Icc 0 H)
  writer_variation : ∀ k, ∀ᵐ ω ∂(experiment 0).ground.μ,
    BoundedVariationOn (fun t ↦ relationWriter (experiment k) (i k) (j k) t ω) (Icc 0 H)
  observation_measurable : Measurable (fun ω ↦
    ((fun t ↦ relationPath (experiment 0) (i 0) (j 0) t ω),
      (fun t ↦ relationPath (experiment 1) (i 1) (j 1) t ω)))

namespace NativeRelationPair
variable {H : ℝ≥0} {ε c : ℝ} (P : NativeRelationPair Ω N n T Λ J H ε c)

def observation (ω : Ω) : PairedPath :=
  ((fun t ↦ relationPath (P.experiment 0) (P.i 0) (P.j 0) t ω),
    (fun t ↦ relationPath (P.experiment 1) (P.i 1) (P.j 1) t ω))

def law : Measure PairedPath := (P.experiment 0).ground.μ.map P.observation

instance : IsProbabilityMeasure P.law :=
  (Measure.isProbabilityMeasure_map_iff P.observation_measurable.aemeasurable).mpr
    (P.experiment 0).ground.probability

theorem relation_decomposition (k : Fin 2) :
    ∀ᵐ ω ∂(P.experiment 0).ground.μ, ∀ t : ℝ≥0, t ≤ H →
      relationPath (P.experiment k) (P.i k) (P.j k) t ω =
        (loadedSum (P.row k) (P.experiment 0).ground.brownian +
          relationWriter (P.experiment k) (P.i k) (P.j k)) t ω := by
  filter_upwards [P.additive k] with ω hω
  intro t ht
  have he := physicalGlobal_coordinate_equation ((P.experiment k).supportHistory ω)
    t t.coe_nonneg (.inl (P.i k, P.j k))
  simp only [Real.toNNReal_coe, add_zero] at he
  change relationPath (P.experiment k) (P.i k) (P.j k) t ω = _
  dsimp only [relationPath, relationWriter, Pi.add_apply]
  rw [he, hω t ht]
  ring

/-- First native consumer: the actual signed relations of the full own
run, not substituted Brownian proxies, have the calibrated bracket. -/
theorem covariation :
    TendstoInMeasure (P.experiment 0).ground.μ
      (fun n ω ↦ pathCovariation H n (P.observation ω)) atTop
      (fun _ ↦ ε ^ 2 * c * H) := by
  have := (P.experiment 0).ground.probability
  let G := (P.experiment 0).ground
  have hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  have h := additive_covariation hB (P.row 0) (P.row 1)
    (relationWriter (P.experiment 0) (P.i 0) (P.j 0))
    (relationWriter (P.experiment 1) (P.i 1) (P.j 1)) H
    (P.writer_measurable 0) (P.writer_measurable 1)
    (P.writer_continuous 0) (P.writer_variation 0)
    (P.writer_continuous 1) (P.writer_variation 1)
  rw [P.row_cross] at h
  apply h.congr_left
  intro n
  filter_upwards [P.relation_decomposition 0, P.relation_decomposition 1] with ω h0 h1
  unfold pathCovariation covariationSum
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < n := Finset.mem_range.mp hk
  change _ = (relationPath (P.experiment 0) (P.i 0) (P.j 0) (unifPart H n (k + 1)) ω -
    relationPath (P.experiment 0) (P.i 0) (P.j 0) (unifPart H n k) ω) *
    (relationPath (P.experiment 1) (P.i 1) (P.j 1) (unifPart H n (k + 1)) ω -
    relationPath (P.experiment 1) (P.i 1) (P.j 1) (unifPart H n k) ω)
  rw [← h0 (unifPart H n (k + 1)) (unifPart_le_T (by omega)),
    ← h0 (unifPart H n k) (unifPart_le_T (by omega)),
    ← h1 (unifPart H n (k + 1)) (unifPart_le_T (by omega)),
    ← h1 (unifPart H n k) (unifPart_le_T (by omega))]

theorem law_covariation : TendstoInMeasure P.law (pathCovariation H) atTop
    (fun _ ↦ ε ^ 2 * c * H) :=
  tendstoInMeasure_map_stat _ P.observation P.observation_measurable
    (pathCovariation H) (measurable_pathCovariation H) _ P.covariation

end NativeRelationPair
end
end MindFormal.CompanionObservation
