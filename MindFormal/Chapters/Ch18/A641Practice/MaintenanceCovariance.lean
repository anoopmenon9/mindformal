import MindFormal.Example.A641Practice.MaintenanceCovariance
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open MeasureTheory

/-- Two actual admitted native preparations, each with positive original
noise in every nontrace coordinate, give a uniform entering occupation
whose sender differences have zero mean and whose full maintenance forcing
has strictly positive mean. The covariance is evaluated on complete
histories; no invariant occupation or averaged native evolution is assumed. -/
@[clause "24.17" 32]
theorem result_24_17_32_L646 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Maintenance.Coord) (hB : CompletedEquationGround B)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᵐ z∂B.μ,
      let G := fun positive ↦ (Maintenance.experiment B hB ε hε false positive).supportHistory z
      ((actualPresence (G true) 1 0-actualPresence (G true) 2 0)+
        (actualPresence (G false) 1 0-actualPresence (G false) 2 0))/2=0 ∧
      0 < (contrastForcing (G true) 0 1 2 0+contrastForcing (G false) 0 1 2 0)/2 := by
  filter_upwards [physicalBrownian_good_ae (Maintenance.experiment B hB ε hε false true).own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae (Maintenance.experiment B hB ε hε false false).own.data.toPhysicalNoiseData]
    with z ht hf
  exact Maintenance.native_zero_mean_nonzero_forcing B hB hε z ht hf

end
end MindFormal.A641Practice
