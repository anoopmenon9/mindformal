import MindFormal.Run.A666Repairs.Centered
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection A617Market
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- P: AS4.8's centered full-writer covariance identity.
H: A complete native experiment in its physical range,
equal endpoint laws, the stated integrable native
terms, positive mean gain, and the actual original
row innovation's zero integral at horizon H.
C: The full II bracket's mean is minus its covariance
with the moving gain divided by that gain's mean.
Both writers and their joint products are retained;
the physical range leaves relations signed and
unbounded. The hold concerns this horizon's increment. -/
@[clause "23.8" 13]
theorem result_23_8_13_L667
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (i j : Fin (N a)) (hphysical : A641Practice.PhysicalRange E)
    (h : StationaryCoordinate E (fun _ ↦ H) a (.inl (i,j)))
    (hgain : 0 < occupation (μ:=μ) (fun _ ↦ H) (A641Practice.completeGain E a))
    (hz : (∫ ω, coordinateInnovation E a (.inl (i,j)) H ω ∂μ)=0) :
    occupation (μ:=μ) (fun _ ↦ H) (A641Practice.completeBracket E a i j)=
      -A641Practice.occupationCovariance (μ:=μ) (fun _ ↦ H)
        (A641Practice.completeGain E a) (A641Practice.completeBracket E a i j)/
          occupation (μ:=μ) (fun _ ↦ H) (A641Practice.completeGain E a) :=
  horizon_covariance E H a i j hphysical h hgain hz

end
end MindFormal.A666Repairs
