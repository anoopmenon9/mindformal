import MindFormal.Tools.A699Shared.QuorumIntegralLimit
import MindFormal.Tools.A699Shared.TimeCertificates
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem prefixTarget_integrable (H : ℝ≥0) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (t : ℝ≥0) :
    IntervalIntegrable T volume 0 (min t H : ℝ≥0) := by
  apply hT.mono_set
  rw [uIcc_of_le (min t H).coe_nonneg, uIcc_of_le H.coe_nonneg]
  exact Icc_subset_Icc le_rfl (show ((min t H : ℝ≥0) : ℝ) ≤ H from min_le_right _ _)

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

/-- The exact simultaneous comparison probability as a function of time
on a finite certified range, extended constantly beyond that range.
SF9 supplies its Gaussian integral evaluation for positive horizons. -/
def sourceQuorumCDF (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  sourceQuorumProbability hB (min t.toNNReal H) ν T
    (fun i ↦ prefixTarget_integrable H (T i) (hT i) t.toNNReal) start χ b m

def quorumLowerCertificate (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) (m : ℕ) (ε : ℝ) (t : ℝ) : ℝ :=
  max 0 (sourceQuorumCDF hB H ν T hT start χ b m t - ε)

def quorumUpperCertificate (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ b : I → ℝ) (m : ℕ) (ε : ℝ) (t : ℝ) : ℝ :=
  min 1 (sourceQuorumCDF hB H ν T hT start χ b m t + ε)

end
end MindFormal.A699Shared
