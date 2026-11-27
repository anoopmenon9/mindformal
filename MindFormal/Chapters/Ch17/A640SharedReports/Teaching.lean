import MindTag
import MindFormal.Run.A640SharedReports.Teaching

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


/-- KM1.15. P: the complete native continuation and its literal full II
row, all gain, correlated products and actual histories retained. H: the
printed integrable on-teaching forcing/damping and complete off-interval
loss bounds, primitive full-state closure and original innovation caps.
Steps: none. C: the acquired row lower bound and its finite logarithmic
dose implication on one derived native event through the eventual read.
The source's other query, retention and rival margins remain separate tests. -/
@[clause "19.28" 46]
theorem result_teaching_L642 (C:OrdinaryCertificateData (E:=E) a H)
    (i j:Fin (N a)) (winf req:ℝ) (mu off:Ω→ℝ→ℝ)
    (hm:∀ ω∈C.stream,IntervalIntegrable (mu ω) volume 0 H)
    (ho:∀ ω∈C.stream,IntervalIntegrable (off ω) volume 0 H)
    (hm0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ mu ω s)
    (ho0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ off ω s)
    (forcing:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s:HorizonTime (H:ℝ),mu ω s*winf-off ω s ≤
        writer E a ω s.val.toNNReal (.inl (i,j))+
          mu ω s*mindRelation (E.observed.path a s.val.toNNReal ω) i j) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,
        let Erow:=2*C.allowance (.inl (i,j))+∫ s in (0:ℝ)..(H:ℝ),off ω s
        let dose:=∫ s in (0:ℝ)..(H:ℝ),mu ω s
        let w0:=mindRelation (E.observed.path a 0 ω) i j
        rowLower winf w0 Erow dose ≤ mindRelation (E.observed.path a H ω) i j ∧
        (w0<req+Erow → req+Erow<winf → doseThreshold winf w0 req Erow ≤ dose →
          req ≤ mindRelation (E.observed.path a H ω) i j) := native_teaching C i j winf req mu off hm ho hm0 ho0 forcing

/-- KM1.15. P: the complete native continuation and its literal full II
row, all gain, correlated products and actual histories retained. H: the
printed integrable on-teaching forcing/damping and complete off-interval
loss bounds, primitive full-state closure and original innovation caps.
Steps: none. C: the acquired row lower bound and its finite logarithmic
dose implication on one derived native event through the eventual read.
The source's other query, retention and rival margins remain separate tests. -/
@[clause "19.28" 45]
theorem result_teaching_L642_clause_45 (C:OrdinaryCertificateData (E:=E) a H)
    (i j:Fin (N a)) (winf req:ℝ) (mu off:Ω→ℝ→ℝ)
    (hm:∀ ω∈C.stream,IntervalIntegrable (mu ω) volume 0 H)
    (ho:∀ ω∈C.stream,IntervalIntegrable (off ω) volume 0 H)
    (hm0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ mu ω s)
    (ho0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ off ω s)
    (forcing:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s:HorizonTime (H:ℝ),mu ω s*winf-off ω s ≤
        writer E a ω s.val.toNNReal (.inl (i,j))+
          mu ω s*mindRelation (E.observed.path a s.val.toNNReal ω) i j) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,
        let Erow:=2*C.allowance (.inl (i,j))+∫ s in (0:ℝ)..(H:ℝ),off ω s
        let dose:=∫ s in (0:ℝ)..(H:ℝ),mu ω s
        let w0:=mindRelation (E.observed.path a 0 ω) i j
        rowLower winf w0 Erow dose ≤ mindRelation (E.observed.path a H ω) i j ∧
        (w0<req+Erow → req+Erow<winf → doseThreshold winf w0 req Erow ≤ dose →
          req ≤ mindRelation (E.observed.path a H ω) i j) := native_teaching C i j winf req mu off hm ho hm0 ho0 forcing

/-- The entering row lies below req+E. Losing the positive forcing gap
then prevents EVERY finite nonnegative dose from meeting this lower
certificate; this conclusion is not a theorem of universal learning failure. -/
@[clause "19.28" 64]
theorem result_19_28_64_L642 {winf w0 req E dose:ℝ} (h0:w0<req+E)
    (hgap:winf ≤ req+E) (hd:0 ≤ dose) : rowLower winf w0 E dose<req :=
  nonpositive_gap h0 hgap hd

end
end MindFormal.A640SharedReports
