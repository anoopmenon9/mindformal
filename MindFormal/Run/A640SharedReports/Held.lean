import MindFormal.Run.A640SharedReports.Enclosure
import MindFormal.Tools.A640SharedReports.Floors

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

theorem native_held_enclosure (C:OrdinaryCertificateData (E:=E) a H)
    (lo hi startLo startHi:Fin (N a)→ℝ)
    (hlo:∀ i,0 ≤ lo i) (hstart0:∀ i,0 ≤ startLo i)
    (hstart:∀ ω∈C.stream,∀ i,startLo i ≤ mindActivity (E.observed.path a 0 ω) i ∧
      mindActivity (E.observed.path a 0 ω) i ≤ startHi i)
    (hbound:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ t:HorizonTime (H:ℝ),∀ i,lo i ≤ support E.observed a t.val.toNNReal ω i ∧
        support E.observed a t.val.toNNReal ω i ≤ hi i) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,∀ i,
        max (expConv (E.observed.member a).activity.ν (startLo i)
          (fun _ ↦ targetLo (E.observed.member a).activity.σ
            (E.observed.member a).activity.g lo hi i) H-
          4*C.allowance (.inr (.inl i))) 0 ≤ mindActivity (E.observed.path a H ω) i ∧
        mindActivity (E.observed.path a H ω) i ≤
          expConv (E.observed.member a).activity.ν (startHi i)
            (fun _ ↦ targetHi (E.observed.member a).activity.σ
              (E.observed.member a).activity.g lo hi i) H+
            4*C.allowance (.inr (.inl i)) := by
  obtain ⟨good,hm,hs,hp,hg⟩:=native_rectangle_enclosure C (fun _ ↦ lo) (fun _ ↦ hi)
    startLo startHi (fun _ ↦ hlo) hstart0 hstart hbound
    (fun _ ↦ intervalIntegrable_const) (fun _ ↦ intervalIntegrable_const)
  refine ⟨good,hm,hs,hp,fun ω hω i ↦ ?_⟩
  simpa only [Real.toNNReal_coe] using (hg ω hω).2 ⟨H,H.coe_nonneg,le_rfl⟩ i

/-- Primitive held complete-support bounds and entering states, without
an assumed successful enclosure or activity/mark outcome. -/
structure HeldRectangle (C:OrdinaryCertificateData (E:=E) a H) where
  lo:Fin (N a)→ℝ
  hi:Fin (N a)→ℝ
  startLo:Fin (N a)→ℝ
  startHi:Fin (N a)→ℝ
  lo_nonnegative:∀ i,0 ≤ lo i
  ordered:∀ i,lo i ≤ hi i
  start_nonnegative:∀ i,0 ≤ startLo i
  start:∀ ω∈C.stream,∀ i,startLo i ≤ mindActivity (E.observed.path a 0 ω) i ∧
    mindActivity (E.observed.path a 0 ω) i ≤ startHi i
  support:∀ ω∈C.stream,
    (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
    ∀ t:HorizonTime (H:ℝ),∀ i,lo i ≤ support E.observed a t.val.toNNReal ω i ∧
      support E.observed a t.val.toNNReal ω i ≤ hi i

theorem HeldRectangle.event (C:OrdinaryCertificateData (E:=E) a H) (R:HeldRectangle C) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,∀ i,
        max (expConv (E.observed.member a).activity.ν (R.startLo i)
          (fun _ ↦ targetLo (E.observed.member a).activity.σ
            (E.observed.member a).activity.g R.lo R.hi i) H-
          4*C.allowance (.inr (.inl i))) 0 ≤ mindActivity (E.observed.path a H ω) i ∧
        mindActivity (E.observed.path a H ω) i ≤
          expConv (E.observed.member a).activity.ν (R.startHi i)
            (fun _ ↦ targetHi (E.observed.member a).activity.σ
              (E.observed.member a).activity.g R.lo R.hi i) H+
            4*C.allowance (.inr (.inl i)) :=
  native_held_enclosure C R.lo R.hi R.startLo R.startHi R.lo_nonnegative
    R.start_nonnegative R.start R.support

end
end MindFormal.A640SharedReports
