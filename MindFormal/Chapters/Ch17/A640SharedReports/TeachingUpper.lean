import MindTag
import MindFormal.Run.A640SharedReports.TeachingUpper

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators
variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB} {a:A} {H:ℝ≥0}

/-- P: the actual acquired II row of the ordinary native experiment.
H: an integrable upper envelope of the complete writer, primitive box
closure and strict upper endpoint margin through the read. Steps: none.
C: this acquisition route fails its required-link test on the derived
joint original-noise event, with the full certificate failure bill. This
is an upper exclusion, distinct from a failed lower-dose certificate. -/
@[clause "19.28" 65]
theorem result_19_28_65_L642 (C:OrdinaryCertificateData (E:=E) a H)
    (i j:Fin (N a)) (req:ℝ) (upper:Ω→ℝ→ℝ)
    (hu:∀ ω∈C.stream,IntervalIntegrable (upper ω) volume 0 H)
    (forcing:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s:HorizonTime (H:ℝ),writer E a ω s.val.toNNReal (.inl (i,j)) ≤ upper ω s)
    (margin:∀ ω∈C.stream,mindRelation (E.observed.path a 0 ω) i j+
      (∫ s in (0:ℝ)..(H:ℝ),upper ω s)+C.allowance (.inl (i,j))<req) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,mindRelation (E.observed.path a H ω) i j<req :=
  native_teaching_upper C i j req upper hu forcing margin

end
end MindFormal.A640SharedReports
