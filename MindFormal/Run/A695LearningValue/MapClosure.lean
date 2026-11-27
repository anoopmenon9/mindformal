import MindFormal.Run.A695LearningValue.Mean
import MindFormal.Tools.A630NativeMargins.Time
import MindFormal.Tools.A695LearningValue.LinearEvolution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair Filter
open scoped NNReal Topology BigOperators Matrix
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

@[instance_reducible] def rowInformation (a : A) (i : Fin (N a)) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω j ↦ mindRelation (E.observed.path a t ω) i j) inferInstance

theorem rowInformation_le (a : A) (i : Fin (N a)) (t : ℝ≥0) :
    rowInformation E a i t ≤ mΩ := by
  apply (measurable_iff_comap_le).mp
  apply Measurable.of_eval
  intro j
  exact (continuous_apply (.inl (i, j))).measurable.comp
    ((E.observed.adapted a t).mono (ℱ.le t)).measurable

theorem rowInformation_measurable (a : A) (i j : Fin (N a)) (t : ℝ≥0) :
    StronglyMeasurable[rowInformation E a i t]
      (fun ω ↦ mindRelation (E.observed.path a t ω) i j) := by
  apply Measurable.stronglyMeasurable
  have hm : Measurable[rowInformation E a i t]
      (fun ω k ↦ mindRelation (E.observed.path a t ω) i k) :=
    measurable_iff_comap_le.mpr le_rfl
  exact (measurable_pi_apply j).comp hm

/-- The printed closure and integrability assumptions, applied to the
native full row. The time field is the finite-horizon Fubini condition;
innovations are the actual original coordinate innovations. -/
structure ConditionalRowMoments (a : A) (i : Fin (N a))
    (A₀ : Matrix (Fin (N a)) (Fin (N a)) ℝ) (b₀ : Fin (N a) → ℝ) : Prop where
  initial : ∀ j, Integrable (fun ω ↦ mindRelation (E.observed.path a 0 ω) i j) μ
  time : ∀ H j, Integrable (fun z : Ω × ℝ≥0 ↦
    CompleteProjection.writer E a z.2 z.1 (.inl (i, j)))
    (μ.prod (timeMeasure.restrict (Ioc 0 H)))
  innovation : ∀ j, Martingale
    (CompleteProjection.coordinateInnovation E a (.inl (i, j))) ℱ μ
  matrix : ∀ t j k, Integrable (A617Market.rowMatrix E a i j k t) μ
  force : ∀ t j, Integrable (A617Market.rowForce E a i j t) μ
  products : ∀ t j k, Integrable (fun ω ↦ A617Market.rowMatrix E a i j k t ω *
    mindRelation (E.observed.path a t ω) i k) μ
  matrix_cond : ∀ t j k, μ[A617Market.rowMatrix E a i j k t | rowInformation E a i t]
    =ᵐ[μ] fun _ ↦ A₀ j k
  force_cond : ∀ t j, μ[A617Market.rowForce E a i j t | rowInformation E a i t]
    =ᵐ[μ] fun _ ↦ b₀ j

def rowMean (a : A) (i : Fin (N a)) (t : ℝ) (j : Fin (N a)) : ℝ :=
  ∫ ω, mindRelation (E.observed.path a t.toNNReal ω) i j ∂μ

def rowMeanDrift (a : A) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  ∫ ω, CompleteProjection.writer E a t.toNNReal ω (.inl (i, j)) ∂μ

theorem row_mean_drift (a : A) (i : Fin (N a))
    (A₀ : Matrix (Fin (N a)) (Fin (N a)) ℝ) (b₀ : Fin (N a) → ℝ)
    (h : ConditionalRowMoments E a i A₀ b₀) (t : ℝ) (j : Fin (N a)) :
    rowMeanDrift E a i j t = b₀ j - ∑ k, A₀ j k * rowMean E a i t k := by
  unfold rowMeanDrift
  simp_rw [A617Market.full_row_writer]
  exact affine_writer_mean_drift (rowInformation_le E a i t.toNNReal)
    (fun j k ↦ A617Market.rowMatrix E a i j k t.toNNReal)
    (fun j ω ↦ mindRelation (E.observed.path a t.toNNReal ω) i j)
    (fun j ↦ A617Market.rowForce E a i j t.toNNReal) A₀ b₀
    (fun j ↦ rowInformation_measurable E a i j t.toNNReal) (h.matrix t.toNNReal)
    (h.force t.toNNReal) (h.products t.toNNReal)
    (h.matrix_cond t.toNNReal) (h.force_cond t.toNNReal) j

theorem row_mean_integral (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (i : Fin (N a)) (A₀ : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (b₀ : Fin (N a) → ℝ) (h : ConditionalRowMoments E a i A₀ b₀)
    (t : ℝ) (ht : 0 ≤ t) (j : Fin (N a)) :
    rowMean E a i t j = rowMean E a i 0 j + ∫ s in (0 : ℝ)..t, rowMeanDrift E a i j s := by
  have hp : (fun ω ↦ E.observed.push a t.toNNReal ω (.inl (i, j))) =ᵐ[μ] fun _ ↦ 0 :=
    (A674GeneralNoise.floor_only_push E floor).mono fun ω hf ↦ (hf a t.toNNReal).1 i j
  have he := native_mean_increment E a (.inl (i, j)) t.toNNReal (h.initial j)
    (h.time t.toNNReal j) ((integrable_const (0 : ℝ)).congr hp.symm)
    ((h.innovation j).integrable t.toNNReal)
  rw [integral_congr_ae hp, integral_zero,
    native_innovation_mean_zero E a (.inl (i, j)) (h.innovation j), add_zero, add_zero,
    A630NativeMargins.integral_time_eq, Real.coe_toNNReal _ ht] at he
  simpa only [rowMean, rowMeanDrift, Real.toNNReal_zero, mindRelation] using he

theorem row_mean_drift_integrable (a : A) (i : Fin (N a))
    (A₀ : Matrix (Fin (N a)) (Fin (N a)) ℝ) (b₀ : Fin (N a) → ℝ)
    (h : ConditionalRowMoments E a i A₀ b₀) (H : ℝ≥0) (j : Fin (N a)) :
    IntervalIntegrable (rowMeanDrift E a i j) volume 0 H :=
  GivenCompleteHistory.intervalIntegrable_of_time (h.time H j).integral_prod_right

theorem row_mean_continuous (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (i : Fin (N a)) (A₀ : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (b₀ : Fin (N a) → ℝ) (h : ConditionalRowMoments E a i A₀ b₀) (H : ℝ≥0) :
    ContinuousOn (rowMean E a i) (Icc 0 (H : ℝ)) := by
  apply continuousOn_pi.mpr
  intro j
  have hc := ((continuousOn_const (c := rowMean E a i 0 j)).add
    (intervalIntegral.continuousOn_primitive_interval' (row_mean_drift_integrable E a i A₀ b₀ h H j)
      left_mem_uIcc))
  rw [uIcc_of_le H.coe_nonneg] at hc
  exact hc.congr fun t ht ↦ (row_mean_integral E floor a i A₀ b₀ h t ht.1 j)

/-- The closed mean ODE is a conclusion, obtained by native II, actual
innovation centering and conditional expectation. The complete matrix
includes both writers and the gain, presence and activity correlations. -/
theorem row_mean_deriv (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (i : Fin (N a)) (A₀ : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (b₀ : Fin (N a) → ℝ) (h : ConditionalRowMoments E a i A₀ b₀)
    (H : ℝ≥0) (t : ℝ) (ht : t ∈ Ico 0 (H : ℝ)) :
    HasDerivWithinAt (rowMean E a i)
      (b₀ - A₀ *ᵥ rowMean E a i t) (Ici t) t := by
  apply hasDerivWithinAt_pi.mpr
  intro j
  have hc := row_mean_continuous E floor a i A₀ b₀ h H
  have hf : ContinuousOn (rowMeanDrift E a i j) (Icc 0 (H : ℝ)) := by
    have heq : rowMeanDrift E a i j =
        fun s ↦ b₀ j - ∑ k, A₀ j k * rowMean E a i s k :=
      funext fun s ↦ row_mean_drift E a i A₀ b₀ h s j
    rw [heq]
    exact continuousOn_const.sub (continuousOn_finsetSum _ fun k _ ↦
      continuousOn_const.mul ((continuousOn_pi.mp hc) k))
  have hmem : Icc (0 : ℝ) H ∈ 𝓝[Ici t] t := Icc_mem_nhdsGE_of_mem ht
  have hmemGT : Icc (0 : ℝ) H ∈ 𝓝[Ioi t] t := Icc_mem_nhdsGT_of_mem ht
  have hm : StronglyMeasurableAtFilter (rowMeanDrift E a i j) (𝓝[Ioi t] t) :=
    ⟨Icc 0 H, hmemGT, hf.aestronglyMeasurable measurableSet_Icc⟩
  have hle : 𝓝[Ioi t] t ≤ 𝓝[Icc (0 : ℝ) H] t :=
    le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hmemGT)
  have hi : IntervalIntegrable (rowMeanDrift E a i j) volume 0 t := by
    simpa only [Real.coe_toNNReal _ ht.1] using
      row_mean_drift_integrable E a i A₀ b₀ h t.toNNReal j
  have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t) hi hm
    ((hf t ⟨ht.1, ht.2.le⟩).mono_left hle)).const_add (rowMean E a i 0 j)
  have heq : (fun s ↦ rowMean E a i s j) =ᶠ[𝓝[Ici t] t]
      (fun s ↦ rowMean E a i 0 j + ∫ u in (0 : ℝ)..s, rowMeanDrift E a i j u) := by
    filter_upwards [hmem] with s hs
    exact row_mean_integral E floor a i A₀ b₀ h s hs.1 j
  have hh := hd.congr_of_eventuallyEq heq
    (row_mean_integral E floor a i A₀ b₀ h t ht.1 j)
  simpa only [row_mean_drift E a i A₀ b₀ h, Pi.sub_apply, Matrix.mulVec,
    dotProduct] using hh

end
end MindFormal.A695LearningValue
