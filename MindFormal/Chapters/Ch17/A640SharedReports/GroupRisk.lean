import MindTag
import MindFormal.Tools.A640SharedReports.GroupChannel
import MindFormal.Tools.A640SharedReports.Crowding
import MindFormal.Tools.A640SharedReports.RiskTransfer

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- KM1.10. P: both expressly independent calibrated count channels and
the actual forecast on their complete product record. H: channel flip
rates, including the perfect case. Steps: none. C: the actual four-state
conditional squared loss is exactly the missing-information polynomial
plus its actual nonnegative representation/execution discrepancy. Taking
the posterior forecast attains the information bound. Native acquired
reports are not assigned this comparison channel. -/
@[clause "19.28" 30]
theorem result_19_28_29_30_L642 {ρA ρB:ℝ}
    (hA:ρA∈Icc (0:ℝ) 1) (hB:ρB∈Icc (0:ℝ) 1)
    (k l:ℕ) (z0 a b c:ℝ) (f:Fin (k+1)→Fin (l+1)→ℝ) :
    let w:=fun i:Fin (k+1) ↦ countMass ρA k i
    let z:=fun j:Fin (l+1) ↦ countMass ρB l j
    let u:=fun i:Fin (k+1) ↦ countPosterior ρA k i
    let v:=fun j:Fin (l+1) ↦ countPosterior ρB l j
    finiteRisk w z u v z0 a b c f=
      missingRisk a b c (binomialVariance ρA k) (binomialVariance ρB l)+
        finiteExecution w z u v z0 a b c f ∧
    0 ≤ finiteExecution w z u v z0 a b c f ∧
    finiteRisk w z u v z0 a b c (fun i j ↦ posteriorTask z0 a b c (u i) (v j))=
      missingRisk a b c (binomialVariance ρA k) (binomialVariance ρB l) := by
  dsimp only
  refine ⟨group_channel_projection hA hB k l z0 a b c f,
    execution_nonnegative (I:=Fin (k+1)) (J:=Fin (l+1)) _ _ _ _
      (fun i ↦ (count_mass_probability hA k).1 i.val)
      (fun j ↦ (count_mass_probability hB l).1 j.val) z0 a b c f,?_⟩
  rw [group_channel_projection hA hB]
  simp [finiteExecution]

/-- KM1.10. P: both expressly independent calibrated count channels and
the actual forecast on their complete product record. H: channel flip
rates, including the perfect case. Steps: none. C: the actual four-state
conditional squared loss is exactly the missing-information polynomial
plus its actual nonnegative representation/execution discrepancy. Taking
the posterior forecast attains the information bound. Native acquired
reports are not assigned this comparison channel. -/
@[clause "19.28" 29]
theorem result_19_28_29_30_L642_clause_29 {ρA ρB:ℝ}
    (hA:ρA∈Icc (0:ℝ) 1) (hB:ρB∈Icc (0:ℝ) 1)
    (k l:ℕ) (z0 a b c:ℝ) (f:Fin (k+1)→Fin (l+1)→ℝ) :
    let w:=fun i:Fin (k+1) ↦ countMass ρA k i
    let z:=fun j:Fin (l+1) ↦ countMass ρB l j
    let u:=fun i:Fin (k+1) ↦ countPosterior ρA k i
    let v:=fun j:Fin (l+1) ↦ countPosterior ρB l j
    finiteRisk w z u v z0 a b c f=
      missingRisk a b c (binomialVariance ρA k) (binomialVariance ρB l)+
        finiteExecution w z u v z0 a b c f ∧
    0 ≤ finiteExecution w z u v z0 a b c f ∧
    finiteRisk w z u v z0 a b c (fun i j ↦ posteriorTask z0 a b c (u i) (v j))=
      missingRisk a b c (binomialVariance ρA k) (binomialVariance ρB l) := by
  dsimp only
  refine ⟨group_channel_projection hA hB k l z0 a b c f,
    execution_nonnegative (I:=Fin (k+1)) (J:=Fin (l+1)) _ _ _ _
      (fun i ↦ (count_mass_probability hA k).1 i.val)
      (fun j ↦ (count_mass_probability hB l).1 j.val) z0 a b c f,?_⟩
  rw [group_channel_projection hA hB]
  simp [finiteExecution]

/-- KM1.12. P/H: zero start, held complete target, one fixed useful
support and a positive added irrelevant load per retained display. Steps:
none. C: the exact simultaneous-support count condition and the printed
thin equality / strict success / failure cases. This fixed numerator
comparison applies only while these complete support holds are true. -/
@[clause "19.28" 36]
theorem result_19_28_36_L642 {J P ell theta N:ℝ}
    (hell:0<ell) (htheta:0<theta) (hpool:0<P+(N-2)*ell) :
    (theta ≤ J/(P+(N-2)*ell) ↔ N ≤ 2+(J/theta-P)/ell) ∧
    ((1:ℝ)/(3+(6-2)*(1/2))=1/5 ∧
      (∀ N:ℕ,2 ≤ N → N ≤ 5 → (1:ℝ)/5<1/(3+((N:ℝ)-2)*(1/2))) ∧
      (∀ N:ℕ,7 ≤ N → 1/(3+((N:ℝ)-2)*(1/2))<(1:ℝ)/5)) :=
  ⟨crowding_iff hell htheta hpool,crowding_numbers⟩

/-- MT1.19. P: actual complete native target and read, coupled to the
declared comparison on the complement of every new return/read failure.
H: measurable [0,1] target/reads, their full finite failure bills and a
uniform read error on that joint event. Steps: none. C: each added event
is charged, without independence; protected binary reads use e=0. -/
@[clause "19.28" 60]
theorem result_19_28_60_L642 {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (Y f g:Ω→ℝ)
    (hY:Measurable Y) (hf:Measurable f) (hg:Measurable g)
    (bY:∀ ω,Y ω∈Icc (0:ℝ) 1) (bf:∀ ω,f ω∈Icc (0:ℝ) 1)
    (bg:∀ ω,g ω∈Icc (0:ℝ) 1)
    (bad:I→Set Ω) (hb:∀ i,MeasurableSet (bad i)) (ε:I→ℝ)
    (bill:∀ i,μ.real (bad i)≤ε i) {e:ℝ} (he:0 ≤ e)
    (coupling:∀ ω,(∀ i,ω∉bad i) → |f ω-g ω|≤e) :
    |(∫ ω,(Y ω-f ω)^2 ∂μ)-(∫ ω,(Y ω-g ω)^2 ∂μ)|≤2*e+∑ i,ε i :=
  risk_transfer μ Y f g hY hf hg bY bf bg bad hb ε bill he coupling

end
end MindFormal.A640SharedReports
