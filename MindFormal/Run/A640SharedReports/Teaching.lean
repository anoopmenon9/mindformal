import MindFormal.Run.A640SharedReports.TeachingBounds
import MindFormal.Run.CalibrationTransfer.Ordinary
import MindFormal.Tools.A640SharedReports.TeachingArithmetic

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


/-- Full moving II row teaching and retention event. mu is the complete
nonnegative damping on teaching intervals and zero elsewhere. The forcing
test is against the complete literal writer (both terms, all row links,
traces, binding, gain and live values). The original W innovation is bounded
on the entire interval through the read, including off-interval retention. -/
theorem native_teaching (C:OrdinaryCertificateData (E:=E) a H)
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
          req ≤ mindRelation (E.observed.path a H ω) i j) := by
  obtain ⟨good,hgm,hgs,hgp,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hgm,hgs,hgp,fun ω hω ↦ ?_⟩
  let G:=Classical.choice (hg ω hω).1
  have hb:∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω):=
    fun t ht ↦ ((hg ω hω).2.2 t ht).1
  have hd:=G.dynamics (.inl (i,j))
  rw [C.ordinary_lower,C.ordinary_upper] at hd
  simp only [mindFloor] at hd
  have hh:=teaching_lower H.coe_nonneg (nativeCoordinate E a H ω (.inl (i,j)))
    (G.noise (.inl (i,j))) (fun s ↦ writer E a ω s.toNNReal (.inl (i,j)))
    (mu ω) (off ω) hd (hm ω (hgs hω)) (ho ω (hgs hω))
    (hm0 ω (hgs hω)) (ho0 ω (hgs hω)) (forcing ω (hgs hω) hb)
    (by
      intro s
      rw [G.noise_zero,sub_zero,G.noise_actual]
      exact (((hg ω hω).2.2 s.val.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr s.property.2)).2 _).le)
  simp only [nativeCoordinate,ContinuousMap.coe_mk,Real.toNNReal_zero,Real.toNNReal_coe] at hh
  refine ⟨hh,fun h0 hgap hdose ↦ ?_⟩
  exact (dose_threshold h0 hgap hdose).trans hh

end
end MindFormal.A640SharedReports
