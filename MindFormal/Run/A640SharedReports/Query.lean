import MindFormal.Run.A640SharedReports.TeachingPath
import MindFormal.Run.A640SharedReports.Windows
import MindFormal.Tools.A640SharedReports.Recruitment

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

/-- Dose-derived acquisition followed by complete true, false, rival and
old-feature query tests on the SAME event. Every port has its declared
protected bit and bar; the full target bounds include all other supports.
The callback's row premise is proved below, never a supplied learned bank. -/
theorem native_acquired_query (C:OrdinaryCertificateData (E:=E) a H)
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
  obtain ⟨good,hmG,hsG,hpG,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hmG,hsG,hpG,fun ω hω ↦ ?_⟩
  let G:=Classical.choice (hg ω hω).1
  have hb:∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω):=
    fun t ht ↦ ((hg ω hω).2.2 t ht).1
  have noise (c:CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (t:HorizonTime (H:ℝ)):
      |G.noise c t| ≤ C.allowance c:=by
    rw [G.noise_actual]
    exact (((hg ω hω).2.2 t.val.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr t.property.2)).2 c).le
  have row:=geometry_teaching_path C i j G (hsG hω) hb (noise (.inl (i,j)))
    winf mu off hm ho hm0 ho0 forcing
  have acquired:∀ t:HorizonTime (H:ℝ),begin ≤ t → req ≤
      mindRelation (E.observed.path a t.val.toNNReal ω) i j:=by
    intro t ht
    exact (dose_threshold (gaps ω (hsG hω) t ht).1 (gaps ω (hsG hω) t ht).2
      (dose ω (hsG hω) t ht)).trans (row t)
  refine ⟨acquired,fun k ↦ ?_⟩
  have hh:=scalar_window_enclosure H.coe_nonneg (E.observed.member a).activity.ν_pos
    (nativeCoordinate E a H ω (.inr (.inl k))) (G.noise (.inr (.inl k)))
    (fun s ↦ writer E a ω s.toNNReal (.inr (.inl k)))
    (fun s ↦ target E.observed a s.toNNReal ω k)
    (geometry_activity G k (C.activity_lower k) (C.activity_upper k)) (activity_writer k)
    (C.allowance_pos _).le (nonneg ω (hsG hω) k).1 (nonneg ω (hsG hω) k).2
    begin ⟨H,H.coe_nonneg,le_rfl⟩ begin.property.2
    (fun t ht ↦ query_bounds ω (hsG hω) hb acquired t ht.1 k)
    (fun t _ ↦ by rw [G.noise_zero,sub_zero];exact noise (.inr (.inl k)) t)
  simp only [nativeCoordinate,ContinuousMap.coe_mk,Real.toNNReal_coe] at hh
  have hmonoLo:=expConv_start_mono (E.observed.member a).activity.ν_pos
    (target:=lower ω k) (duration:=(H:ℝ)-begin) (enter ω (hsG hω) k).1
  have hmonoHi:=expConv_start_mono (E.observed.member a).activity.ν_pos
    (target:=upper ω k) (duration:=(H:ℝ)-begin) (enter ω (hsG hω) k).2
  simp only [mindActivity] at hmonoLo hmonoHi ⊢
  cases he:bit ω k
  · have hmarg:=false_margin ω (hsG hω) k he
    simp only [Bool.false_eq_true,iff_false]
    linarith only [hh.2,hmonoHi,hmarg]
  · have hmarg:=true_margin ω (hsG hω) k he
    simp only [iff_true]
    linarith only [hh.1,hmonoLo,hmarg]

end
end MindFormal.A640SharedReports
