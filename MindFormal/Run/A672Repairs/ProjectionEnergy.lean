import MindFormal.Run.A672Repairs.ProjectionDrift
import MindFormal.Tools.A672Repairs.CutoffMean

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair ItoFiltration
open CountableScopeRepair.CompleteProjection A641Awareness Set
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq

abbrev EnergySnapshot (D J : Type*) := (D → ℝ) × ℝ × ℝ × (D → J → ℝ)
def snapshotCutoff {D J : Type*} [Fintype D] [Fintype J] (R : ℝ) (z : EnergySnapshot D J) : ℝ :=
  radialGenerator R (energy z.1) z.2.1 z.2.2.1 (frobenius z.2.2.2) (radialCross z.1 z.2.2.2)
theorem snapshotCutoff_measurable {D J : Type*} [Fintype D] [Fintype J] (R : ℝ) :
    Measurable (snapshotCutoff (D:=D) (J:=J) R) := by
  unfold snapshotCutoff radialGenerator radialWeight energy frobenius radialCross
  fun_prop

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype D] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (a : A) (Q : D → Fin (N a) → ℝ) (i : Fin (N a))

def nativeSnapshot (t : ℝ≥0) (ω : Ω) : EnergySnapshot D J :=
  (nativeU E a Q i t ω,nativeLoss E a Q i t ω,nativeForce E a Q i t ω,nativeSigma E a Q i t ω)

/-- The stationary augmented law, its displayed three moments, and native
time measurability. There is no state moment, cutoff identity, expectation
limit, martingale mean, UI, or constant-noise field. -/
structure ProjectedStationaryHold (H : ℝ≥0) where
  positive : 0 < H
  timeMeasurable : Measurable (fun z : ℝ≥0 × Ω ↦ nativeSnapshot E a Q i z.1 z.2)
  stationary : ∀ t ≤ H,IdentDistrib (nativeSnapshot E a Q i t) (nativeSnapshot E a Q i 0) μ μ
  predictable : ∀ k j,Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ nativeSigma E a Q i z.1 z.2 k j)
  lossMoment : Integrable (nativeLoss E a Q i 0) μ
  forceMoment : Integrable (nativeForce E a Q i 0) μ
  qvMoment : Integrable (fun ω ↦ frobenius (nativeSigma E a Q i 0 ω)) μ

variable {H : ℝ≥0} (h : ProjectedStationaryHold E a Q i H)
include h

theorem projected_qv_joint : Integrable (fun z : ℝ≥0 × Ω ↦ frobenius (nativeSigma E a Q i z.1 z.2))
    ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
  have hm : Measurable (fun z : EnergySnapshot D J ↦ frobenius z.2.2.2) := by
    unfold frobenius; fun_prop
  exact stationary_joint_integrable H _ (hm.comp h.timeMeasurable).aestronglyMeasurable h.qvMoment
    (fun t ht ↦ (h.stationary t ht.2).comp hm)

def projectedL2Rows (k : D) : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (loading E a (relationWeights Q i k)) := by
  have hlp (j : J) : MemLp (fun z : ℝ≥0 × Ω ↦ nativeSigma E a Q i z.1 z.2 k j) 2
      (predMeasure ℱ μ H) := by
    have hs : Integrable (fun z : ℝ≥0 × Ω ↦ (nativeSigma E a Q i z.1 z.2 k j)^2)
        ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
      apply (projected_qv_joint E a Q i h).mono'
        (((h.predictable k j).mono ℱ.predictable_le_prod le_rfl).pow_const 2).aestronglyMeasurable
      exact .of_forall fun z ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
    exact (memLp_two_iff_integrable_sq (h.predictable k j).stronglyMeasurable.aestronglyMeasurable).mpr
      (hs.trim ℱ.predictable_le_prod ((h.predictable k j).pow_const 2).stronglyMeasurable)
  let row := rowOfMemLp H (fun j z ↦ nativeSigma E a Q i z.1 z.2 k j) hlp (hasSum_fintype _).summable
  refine ⟨row,?_⟩
  exact ae_time_of_pred (ae_all_iff.mpr fun j ↦ rowOfMemLp_ae H _ hlp (hasSum_fintype _).summable j)

theorem projected_cutoff_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (fun ω ↦ snapshotCutoff R (nativeSnapshot E a Q i 0 ω)) μ := by
  have hdom := ((h.lossMoment.abs.const_mul 2).add (h.forceMoment.abs.const_mul 2)).add
    (h.qvMoment.const_mul 3)
  apply hdom.mono'
    ((snapshotCutoff_measurable R).comp (h.timeMeasurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  exact .of_forall fun ω ↦ by
    simpa only [snapshotCutoff,nativeSnapshot,energy,frobenius,radialCross,Real.norm_eq_abs,Function.comp_def,id_eq,Pi.add_apply] using
      radialGenerator_bound hR
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (radialCross_le (nativeU E a Q i 0 ω) (nativeSigma E a Q i 0 ω))

theorem projected_cutoff_zero
    (lower : ∀ j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ j,(E.normal.range a).upper (.inl (i,j))=none)
    {R : ℝ} (hR : 0 < R) :
    (∫ ω,snapshotCutoff R (nativeSnapshot E a Q i 0 ω) ∂μ)=0 := by
  let rows := projectedL2Rows E a Q i h
  let X := projectedState E a Q i H
  let hp := projectedState_predictable E a Q i H
  let hC := fun k t ω ↦ radial_gradient_bound hR (X t ω) k
  have hx (t : ℝ≥0) (ht : t ≤ H) : X t = nativeU E a Q i t := by
    funext ω k
    simp only [X,projectedState,min_eq_left ht,relationWeights_apply,nativeU]
  have hn : ∀ᵐ ω ∂μ,∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),∀ k j,
      (rows k).row j (t,ω)=nativeSigma E a Q i t ω k j := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (rows k).native] with ω hn
    exact ae_all_iff.mpr hn
  have path := radial_ito_path hB H (fun k ↦ (rows k).row) X (X 0)
    (projectedFV E a Q i H rows) (nativeD E a Q i) (nativeSigma E a Q i)
    (nativeLoss E a Q i) (nativeForce E a Q i)
    (projected_decomposition E a Q i H rows)
    (((projectedState_adapted E a Q i H 0).mono (ℱ.le 0)).measurable)
    (projectedFV_measurable E a Q i H rows)
    (fun k ↦ (projectedFV_continuous E a Q i H rows k).mono fun _ hh ↦ hh.continuousOn)
    (projectedFV_variation E a Q i H rows) hp (.of_forall (projectedState_continuous E a Q i H))
    (nativeD_integrable E a Q i H) (projectedFV_AC E a Q i H rows lower upper) hn
    (fun t ht ω ↦ by
      rw [hx t ht.2]
      exact native_dot E a Q i t ω) hR
  have law (t : ℝ≥0) (ht : t ∈ Ioc 0 H) := (h.stationary t ht.2).comp (snapshotCutoff_measurable R)
  have hj := stationary_joint_integrable H (fun t ω ↦ snapshotCutoff R (nativeSnapshot E a Q i t ω))
    ((snapshotCutoff_measurable R).comp h.timeMeasurable).aestronglyMeasurable
    (projected_cutoff_integrable E a Q i h hR) law
  have hend : IdentDistrib (X H) (X 0) μ μ := by
    rw [hx H le_rfl,hx 0 bot_le]
    simpa only [nativeSnapshot,Function.comp_def] using
      (h.stationary H le_rfl).comp measurable_fst
  apply bounded_cutoff_mean H h.positive X _
    (finiteStochasticTerm hB H (radial_smooth R) hp hC (fun k ↦ (rows k).row)) hR
    (fun t ↦ ((projectedState_adapted E a Q i H t).mono (ℱ.le t)).measurable) hend hj law
    (finiteStochasticTerm_integrable hB H (radial_smooth R) hp hC _)
    (finiteStochasticTerm_integral_zero hB H (radial_smooth R) hp hC _)
  filter_upwards [path] with ω hpath
  convert hpath using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only [Function.comp_def]
  rw [hx t ht.2]
  rfl

theorem projected_energy_balance
    (lower : ∀ j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ j,(E.normal.range a).upper (.inl (i,j))=none) :
    2*(∫ ω,nativeLoss E a Q i 0 ω ∂μ)=2*(∫ ω,nativeForce E a Q i 0 ω ∂μ)+
      (∫ ω,frobenius (nativeSigma E a Q i 0 ω) ∂μ) := by
  apply radial_stationary_limit (fun ω ↦ energy (nativeU E a Q i 0 ω))
    (nativeLoss E a Q i 0) (nativeForce E a Q i 0)
    (fun ω ↦ frobenius (nativeSigma E a Q i 0 ω))
    (fun ω ↦ radialCross (nativeU E a Q i 0 ω) (nativeSigma E a Q i 0 ω))
    h.lossMoment h.forceMoment h.qvMoment
  · intro R _
    exact ((snapshotCutoff_measurable R).comp
      (h.timeMeasurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact .of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact .of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact .of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact .of_forall fun _ ↦ radialCross_le _ _
  · exact fun R hR ↦ projected_cutoff_zero E a Q i h lower upper hR

end
end MindFormal.A672Repairs
