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

omit [Finite J] in
/-- Deterministic full-II comparison on the geometry of the original run;
this lets teaching, query and rival tests use exactly the same native event. -/
theorem geometry_teaching_path (C:OrdinaryCertificateData (E:=E) a H) (i j:Fin (N a)) {ω:Ω}
    (G:NativeGeometry E a H ω) (hω:ω∈C.stream)
    (hb:∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω))
    (noise:∀ t:HorizonTime (H:ℝ),|G.noise (.inl (i,j)) t| ≤ C.allowance (.inl (i,j)))
    (winf:ℝ) (mu off:Ω→ℝ→ℝ)
    (hm:∀ ω∈C.stream,IntervalIntegrable (mu ω) volume 0 H)
    (ho:∀ ω∈C.stream,IntervalIntegrable (off ω) volume 0 H)
    (hm0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ mu ω s)
    (ho0:∀ ω∈C.stream,∀ s∈Icc (0:ℝ) H,0 ≤ off ω s)
    (forcing:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s:HorizonTime (H:ℝ),mu ω s*winf-off ω s ≤
        writer E a ω s.val.toNNReal (.inl (i,j))+
          mu ω s*mindRelation (E.observed.path a s.val.toNNReal ω) i j) :
    ∀ t:HorizonTime (H:ℝ),
      rowLower winf (mindRelation (E.observed.path a 0 ω) i j)
        (2*C.allowance (.inl (i,j))+∫ s in (0:ℝ)..(t:ℝ),off ω s)
        (∫ s in (0:ℝ)..(t:ℝ),mu ω s) ≤
        mindRelation (E.observed.path a t.val.toNNReal ω) i j := by
  intro t
  have hd:=G.dynamics (.inl (i,j))
  rw [C.ordinary_lower,C.ordinary_upper] at hd
  simp only [mindFloor] at hd
  have hsub: uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) H:=by
    rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hp:=free_prefix t.property.1 t.property.2 hd
  have hh:=teaching_lower t.property.1 _ _
    (fun s ↦ writer E a ω s.toNNReal (.inl (i,j))) (mu ω) (off ω) hp
    ((hm ω hω).mono_set hsub) ((ho ω hω).mono_set hsub)
    (fun s hs ↦ hm0 ω hω s ⟨hs.1,hs.2.trans t.property.2⟩)
    (fun s hs ↦ ho0 ω hω s ⟨hs.1,hs.2.trans t.property.2⟩)
    (fun s ↦ forcing ω hω hb (prefixTime t.property.2 s))
    (by
      intro s
      change |G.noise (.inl (i,j)) (prefixTime t.property.2 s)-
        G.noise (.inl (i,j)) (prefixTime t.property.2 ⟨0,le_rfl,t.property.1⟩)| ≤
        C.allowance (.inl (i,j))
      have hz:prefixTime t.property.2 ⟨0,le_rfl,t.property.1⟩=
          ⟨0,le_rfl,H.coe_nonneg⟩:=by rfl
      rw [hz,G.noise_zero,sub_zero]
      exact noise (prefixTime t.property.2 s))
  simpa only [rowLower,prefixMap,prefixTime,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,nativeCoordinate,Real.toNNReal_zero,mindRelation] using hh


/-- The full II lower comparison at EVERY prefix, on the SAME ordinary
native event. Off-interval loss and original noise remain charged through
each proposed query time; no newly acquired row is assumed. -/
theorem native_teaching_path (C:OrdinaryCertificateData (E:=E) a H)
    (i j:Fin (N a)) (winf:ℝ) (mu off:Ω→ℝ→ℝ)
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
        (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
        ∀ t:HorizonTime (H:ℝ),
          rowLower winf (mindRelation (E.observed.path a 0 ω) i j)
            (2*C.allowance (.inl (i,j))+∫ s in (0:ℝ)..(t:ℝ),off ω s)
            (∫ s in (0:ℝ)..(t:ℝ),mu ω s) ≤
            mindRelation (E.observed.path a t.val.toNNReal ω) i j := by
  obtain ⟨good,hgm,hgs,hgp,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hgm,hgs,hgp,fun ω hω ↦ ?_⟩
  let G:=Classical.choice (hg ω hω).1
  have hb:∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω):=
    fun t ht ↦ ((hg ω hω).2.2 t ht).1
  refine ⟨hb,fun t ↦ ?_⟩
  have hd:=G.dynamics (.inl (i,j))
  rw [C.ordinary_lower,C.ordinary_upper] at hd
  simp only [mindFloor] at hd
  have hsub: uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) H:=by
    rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  have hp:=free_prefix t.property.1 t.property.2 hd
  have hh:=teaching_lower t.property.1 _ _
    (fun s ↦ writer E a ω s.toNNReal (.inl (i,j))) (mu ω) (off ω) hp
    ((hm ω (hgs hω)).mono_set hsub) ((ho ω (hgs hω)).mono_set hsub)
    (fun s hs ↦ hm0 ω (hgs hω) s ⟨hs.1,hs.2.trans t.property.2⟩)
    (fun s hs ↦ ho0 ω (hgs hω) s ⟨hs.1,hs.2.trans t.property.2⟩)
    (fun s ↦ forcing ω (hgs hω) hb (prefixTime t.property.2 s))
    (by
      intro s
      change |G.noise (.inl (i,j)) (prefixTime t.property.2 s)-
        G.noise (.inl (i,j)) (prefixTime t.property.2 ⟨0,le_rfl,t.property.1⟩)| ≤
        C.allowance (.inl (i,j))
      have hz:prefixTime t.property.2 ⟨0,le_rfl,t.property.1⟩=
          ⟨0,le_rfl,H.coe_nonneg⟩:=by rfl
      rw [hz,G.noise_zero,sub_zero,G.noise_actual]
      exact (((hg ω hω).2.2 s.val.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr (s.property.2.trans t.property.2))).2 _).le)
  simpa only [rowLower,prefixMap,prefixTime,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,nativeCoordinate,Real.toNNReal_zero,mindRelation] using hh

end
end MindFormal.A640SharedReports
