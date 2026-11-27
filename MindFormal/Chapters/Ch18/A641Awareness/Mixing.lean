import MindFormal.Chapters.Ch18.A641Awareness.NativeReports
import MindFormal.Tools.A641Awareness.ReportRisk
import MindFormal.Tools.A641Awareness.UniformDiskRisk

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Set
open scoped NNReal RealInnerProductSpace

variable {Ξ A J : Type*} [MeasurableSpace Ξ] [Fintype A]
  (ν : Measure Ξ) [IsProbabilityMeasure ν]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Plane × Ξ))}
  {B : J → ℝ≥0 → Plane × Ξ → ℝ}
  {hB : BrownianFiltration (UniformDisk.measure.prod ν) ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- Equations (2.8)--(2.9) on the complete native report/decoder certificate.
The disk law and its repeated-channel floor are derived from Lebesgue
measure. The entire homogeneous record (including preparations, times,
copies and private randomization) must factor through its one exact
projection and independent auxiliary draw, as the declared task requires.
The native mixed decoder is scored on the full actual record; its
communication/execution cost and all failure outputs are included. -/
@[clause "19.30" 9 10]
theorem result_19_30_9_10_L645 {Mark : Type*}
    (entry : Plane × Ξ → ℝ≥0) (exit : Plane × Ξ → WithTop ℝ≥0)
    (marks : Plane × Ξ → Mark) (entryBefore deadlineClosed : Bool)
    (reportRead outputRead : OfferRecord A N n V Λ Mark → Plane)
    (p q : Plane) (hp : ‖p‖=1) (hq : ‖q‖=1) (hsep : |⟪p,q⟫| < 1)
    (S : Set (Plane × Ξ)) (εrep εdec πrun K : ℝ) (hS : MeasurableSet S)
    (hprob : 1-πrun ≤ (UniformDisk.measure.prod ν).real S)
    (hZ : ∀ z ∈ S,‖z.1‖ ≤ 2)
    (hrep : ∀ z ∈ S,‖reportRead
      (E.observed.offerRecord entry exit marks entryBefore deadlineClosed z)-twoReports p q z.1‖ ≤ εrep)
    (hdec : ∀ z ∈ S,‖outputRead
      (E.observed.offerRecord entry exit marks entryBefore deadlineClosed z)-
      diskProjection ((reportsEquiv p q hp hq hsep).symm
        (reportRead (E.observed.offerRecord entry exit marks entryBefore deadlineClosed z)))‖ ≤ εdec)
    (houtput : ∀ z,‖outputRead
      (E.observed.offerRecord entry exit marks entryBefore deadlineClosed z)‖ ≤ 2)
    (hm : Measurable (fun z ↦ outputRead
      (E.observed.offerRecord entry exit marks entryBefore deadlineClosed z)))
    (cost : Plane × Ξ → ℝ) (hc : Integrable cost (UniformDisk.measure.prod ν))
    (hcost0 : ∀ᵐ z ∂UniformDisk.measure.prod ν,0 ≤ cost z)
    (hcost : (∫ z,cost z ∂UniformDisk.measure.prod ν) ≤ K) :
    let out := fun z ↦ outputRead
      (E.observed.offerRecord entry exit marks entryBefore deadlineClosed z)
    let bill := (εrep/Real.sqrt (1-|⟪p,q⟫|)+εdec)^2+16*πrun+K
    (∫ z,‖out z-z.1‖^2+cost z ∂UniformDisk.measure.prod ν) ≤ bill ∧
    0 ≤ (∫ z,‖out z-z.1‖^2+cost z ∂UniformDisk.measure.prod ν) ∧
    ∀ (r : Plane), (r=p ∨ r=q) → ∀ (homogeneous : ℝ → Ξ → Plane),
      Measurable (fun z : Plane × Ξ ↦ homogeneous ⟪r,z.1⟫ z.2) →
      1 ≤ (∫⁻ z : Plane × Ξ,ENNReal.ofReal (‖homogeneous ⟪r,z.1⟫ z.2-z.1‖^2)
        ∂UniformDisk.measure.prod ν) ∧
      (bill < 1 → ENNReal.ofReal
        (∫ z,‖out z-z.1‖^2+cost z ∂UniformDisk.measure.prod ν) <
          (∫⁻ z : Plane × Ξ,ENNReal.ofReal (‖homogeneous ⟪r,z.1⟫ z.2-z.1‖^2)
            ∂UniformDisk.measure.prod ν)) := by
  dsimp only
  let out := fun z ↦ outputRead
    (E.observed.offerRecord entry exit marks entryBefore deadlineClosed z)
  have hz : ∀ᵐ z : Plane × Ξ ∂UniformDisk.measure.prod ν,‖z.1‖ ≤ 2 :=
    (Measure.quasiMeasurePreserving_fst (μ:=UniformDisk.measure) (ν:=ν)).ae UniformDisk.mem_ae
  have hi : Integrable (fun z ↦ ‖out z-z.1‖^2) (UniformDisk.measure.prod ν) := by
    apply Integrable.of_bound ((hm.sub measurable_fst).norm.pow_const 2).aestronglyMeasurable 16
    filter_upwards [hz] with z hzz
    have hh := (norm_sub_le (out z) z.1).trans (add_le_add (houtput z) hzz)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change ‖out z-z.1‖^2 ≤ 16
    nlinarith only [hh,norm_nonneg (out z-z.1)]
  have hb := bounded_event_risk S hS (fun z ↦ ‖out z-z.1‖^2) hi hprob
    (fun z hzs ↦ pow_le_pow_left₀ (norm_nonneg _)
      (decoded_report_error p q z.1 _ _ hp hq hsep
        (hZ z hzs) (hrep z hzs) (hdec z hzs)) 2)
    (by
      filter_upwards [hz] with z hzz
      have hh := (norm_sub_le (out z) z.1).trans (add_le_add (houtput z) hzz)
      nlinarith only [hh,norm_nonneg (out z-z.1)])
  have hbound : (∫ z,‖out z-z.1‖^2+cost z ∂UniformDisk.measure.prod ν) ≤
      (εrep/Real.sqrt (1-|⟪p,q⟫|)+εdec)^2+16*πrun+K := by
    rw [integral_add hi hc]
    linarith only [hb,hcost]
  refine ⟨hbound,integral_nonneg_of_ae ?_,?_⟩
  · filter_upwards [hcost0] with z hz0
    exact add_nonneg (sq_nonneg _) hz0
  intro r hr homogeneous hh
  have hrunit : ‖r‖=1 := hr.elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
  have hf := UniformDisk.homogeneous_floor_extended ν r hrunit homogeneous hh
  refine ⟨hf,fun hlt ↦ ?_⟩
  apply lt_of_lt_of_le _ hf
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (lt_of_le_of_lt hbound hlt)

end
end MindFormal.A641Awareness
