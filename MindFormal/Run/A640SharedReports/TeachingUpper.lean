import MindFormal.Run.A640SharedReports.Teaching
import MindFormal.Tools.A640SharedReports.Prefix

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

/-- A verified upper bound on the complete literal row, including both II
terms and live gain, excludes the proposed acquired link. Artificial box
bounds are used only to close the original-noise probability event. -/
theorem native_teaching_upper (C:OrdinaryCertificateData (E:=E) a H)
    (i j:Fin (N a)) (req:ℝ) (upper:Ω→ℝ→ℝ)
    (hu:∀ ω∈C.stream,IntervalIntegrable (upper ω) volume 0 H)
    (forcing:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s:HorizonTime (H:ℝ),writer E a ω s.val.toNNReal (.inl (i,j)) ≤ upper ω s)
    (margin:∀ ω∈C.stream,mindRelation (E.observed.path a 0 ω) i j+
      (∫ s in (0:ℝ)..(H:ℝ),upper ω s)+C.allowance (.inl (i,j))<req) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,mindRelation (E.observed.path a H ω) i j<req := by
  obtain ⟨good,hgm,hgs,hgp,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hgm,hgs,hgp,fun ω hω ↦ ?_⟩
  let G:=Classical.choice (hg ω hω).1
  have hb:∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω):=
    fun t ht ↦ ((hg ω hω).2.2 t ht).1
  have hd:=G.dynamics (.inl (i,j))
  rw [C.ordinary_lower,C.ordinary_upper] at hd
  simp only [mindFloor] at hd
  have hi:=intervalIntegral.integral_mono_on H.coe_nonneg hd.integrable
    (hu ω (hgs hω)) (fun s hs ↦ forcing ω (hgs hω) hb ⟨s,hs⟩)
  have he:=hd.equation ⟨H,H.coe_nonneg,le_rfl⟩
  rw [hd.lower_absent rfl,hd.upper_absent rfl,G.noise_zero,sub_zero] at he
  simp only [ContinuousMap.zero_apply,sub_self,add_zero,nativeCoordinate,
    ContinuousMap.coe_mk,Real.toNNReal_zero,Real.toNNReal_coe] at he
  have hn:|G.noise (.inl (i,j)) ⟨H,H.coe_nonneg,le_rfl⟩| ≤ C.allowance (.inl (i,j)):=by
    simpa only [OrdinaryCertificateData.toCertificate,G.noise_actual,Real.toNNReal_coe] using
      (((hg ω hω).2.2 H le_rfl).2 (.inl (i,j))).le
  have hn':=le_trans (le_abs_self _) hn
  change E.observed.path a H ω (.inl (i,j))<req
  have hmargin:=margin ω (hgs hω)
  change E.observed.path a 0 ω (.inl (i,j))+(∫ s in (0:ℝ)..(H:ℝ),upper ω s)+C.allowance (.inl (i,j))<req at hmargin
  linarith

end
end MindFormal.A640SharedReports
