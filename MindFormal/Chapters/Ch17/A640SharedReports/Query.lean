import MindTag
import MindFormal.Run.A640SharedReports.Query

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

/-- KM1.16. P: the actual full-II-row teaching forcing and finite dose,
all retained query inputs, all true/false/old-feature/rival envelopes,
and their strict native margins. H: the complete ordinary certificate,
positive required link and the printed positive dose gap through the read.
Steps: none. C: acquisition is derived from the full moving writer;
on one native event every protected query bit is decoded, with the entire
original-coordinate and state-box bill. No acquired bank is a premise. -/
@[clause "19.28" 47]
theorem result_19_28_47_L642 (C:OrdinaryCertificateData (E:=E) a H)
    (i j:Fin (N a)) (winf req:ℝ) (mu off:Ω→ℝ→ℝ)
    (hm:∀ ω∈C.stream,IntervalIntegrable (mu ω) volume 0 H)
    (ho:∀ ω∈C.stream,IntervalIntegrable (off ω) volume 0 H)
    (hm0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ mu ω s)
    (ho0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ off ω s)
    (forcing:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s:HorizonTime (H:ℝ),mu ω s*winf-off ω s ≤
        writer E a ω s.val.toNNReal (.inl (i,j))+
          mu ω s*mindRelation (E.observed.path a s.val.toNNReal ω) i j)
    (begin:HorizonTime (H:ℝ)) (bit:Ω→Fin (N a)→Bool)
    (bar startLo startHi:Fin (N a)→ℝ) (lower upper:Ω→Fin (N a)→ℝ)
    (_req_positive:0 < req)
    (gaps:∀ ω∈C.stream,∀ t:HorizonTime (H:ℝ),begin ≤ t →
      mindRelation (E.observed.path a 0 ω) i j <
        req+(2*C.allowance (.inl (i,j))+∫ s in (0:ℝ)..(t:ℝ),off ω s) ∧
      req+(2*C.allowance (.inl (i,j))+∫ s in (0:ℝ)..(t:ℝ),off ω s)<winf)
    (dose:∀ ω∈C.stream,∀ t:HorizonTime (H:ℝ),begin ≤ t →
      doseThreshold winf (mindRelation (E.observed.path a 0 ω) i j) req
        (2*C.allowance (.inl (i,j))+∫ s in (0:ℝ)..(t:ℝ),off ω s) ≤
          ∫ s in (0:ℝ)..(t:ℝ),mu ω s)
    (enter:∀ ω∈C.stream,∀ k,startLo k ≤
      mindActivity (E.observed.path a begin.val.toNNReal ω) k ∧
      mindActivity (E.observed.path a begin.val.toNNReal ω) k ≤ startHi k)
    (nonneg:∀ ω∈C.stream,∀ k,0 ≤ lower ω k ∧ 0 ≤ upper ω k)
    (query_bounds:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      (∀ t:HorizonTime (H:ℝ),begin ≤ t → req ≤
        mindRelation (E.observed.path a t.val.toNNReal ω) i j) →
      ∀ t:HorizonTime (H:ℝ),begin ≤ t → ∀ k,
        lower ω k ≤ target E.observed a t.val.toNNReal ω k ∧
          target E.observed a t.val.toNNReal ω k ≤ upper ω k)
    (true_margin:∀ ω∈C.stream,∀ k,bit ω k=true → bar k<
      expConv (E.observed.member a).activity.ν (startLo k) (fun _ ↦ lower ω k)
        ((H:ℝ)-begin)-4*C.allowance (.inr (.inl k)))
    (false_margin:∀ ω∈C.stream,∀ k,bit ω k=false →
      expConv (E.observed.member a).activity.ν (startHi k) (fun _ ↦ upper ω k)
        ((H:ℝ)-begin)+4*C.allowance (.inr (.inl k))<bar k) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,
        (∀ t:HorizonTime (H:ℝ),begin ≤ t → req ≤
          mindRelation (E.observed.path a t.val.toNNReal ω) i j) ∧
        (∀ k,bar k ≤ mindActivity (E.observed.path a H ω) k ↔ bit ω k=true) := by
  exact native_acquired_query C i j winf req mu off hm ho hm0 ho0 forcing begin bit
    bar startLo startHi lower upper _req_positive gaps dose enter nonneg query_bounds
    true_margin false_margin

/-- KM1.16's complete ReLU share test. P: the lower acquired row/cue
contribution and all other raw input, with an upper bound on the complete
rival/floor pool. H: a protected share theta in (0,1) and a positive pool.
Steps: none. C: the displayed required-link margin gives a strict answer
share; the native query theorem above additionally certifies false codes,
old features and every rival, on its same full event. -/
@[clause "19.28" 47]
theorem result_relu_19_28_47_L642 {req cue other Hcomp theta useful rest:ℝ}
    (ht0:0<theta) (ht1:theta<1) (hc:0<Hcomp)
    (hr:rest ≤ Hcomp) (hrest:0<rest) (huse:req*cue+other ≤ useful)
    (hmargin:theta*Hcomp/(1-theta)<req*cue+other) :
    theta < max useful 0/(max useful 0+rest) :=
  query_share ht0 ht1 hc hr hrest huse hmargin

end
end MindFormal.A640SharedReports
