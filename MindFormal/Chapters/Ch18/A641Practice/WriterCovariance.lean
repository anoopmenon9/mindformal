import MindFormal.Run.A641Practice.WriterCovariance
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection A617Market
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- AS4.8 retains the actual joint gain/full-writer product, its
elapsed-time covariance and the actual original innovation expectation.
Its centered specialization derives centering from a true martingale of
that literal innovation, not merely a stopped local one. -/
@[clause "23.8" 13]
theorem result_23_8_13_L646
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (a : A) (i j : Fin (N a)) (hphysical : PhysicalRange E)
    (h : StationaryCoordinate E (fun _ ↦ H) a (.inl (i,j)))
    (hgain : 0 < occupation (μ:=μ) (fun _ ↦ H) (completeGain E a)) :
    occupation (μ:=μ) (fun _ ↦ H) (completeBracket E a i j)=
      -(occupationCovariance (μ:=μ) (fun _ ↦ H) (completeGain E a) (completeBracket E a i j)+
        innovationRate E (fun _ ↦ H) a (.inl (i,j)))/
        occupation (μ:=μ) (fun _ ↦ H) (completeGain E a) ∧
    (Martingale (coordinateInnovation E a (.inl (i,j))) ℱ μ →
      occupation (μ:=μ) (fun _ ↦ H) (completeBracket E a i j)=
        -occupationCovariance (μ:=μ) (fun _ ↦ H) (completeGain E a) (completeBracket E a i j)/
          occupation (μ:=μ) (fun _ ↦ H) (completeGain E a)) := by
  exact ⟨relation_covariance E (fun _ ↦ H) a i j hphysical h hgain,
    fun hM ↦ relation_covariance_centered E H a i j hphysical h hgain hM⟩

end
end MindFormal.A641Practice
