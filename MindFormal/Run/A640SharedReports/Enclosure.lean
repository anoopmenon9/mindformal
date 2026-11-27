import MindFormal.Run.CalibrationTransfer.Ordinary
import MindFormal.Tools.A640SharedReports.Rectangles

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
theorem geometry_activity {ω:Ω} (G:NativeGeometry E a H ω) (i:Fin (N a))
    (hlo:(E.normal.range a).lower (.inr (.inl i))=some 0)
    (hup:(E.normal.range a).upper (.inr (.inl i))=none) :
    ScalarDynamics H.coe_nonneg (nativeCoordinate E a H ω (.inr (.inl i)))
      (G.noise (.inr (.inl i))) (fun s ↦ writer E a ω s.toNNReal (.inr (.inl i))) := by
  have hD:=G.dynamics (.inr (.inl i))
  rw [hlo,hup] at hD
  exact normal_scalar H.coe_nonneg _ _ _ hD

omit [Finite J] in
theorem activity_writer {ω:Ω} (i:Fin (N a)) (t:HorizonTime (H:ℝ)) :
    writer E a ω t.val.toNNReal (.inr (.inl i))=
      (E.observed.member a).activity.ν*(GivenCompleteHistory.target E.observed a
        t.val.toNNReal ω i-nativeCoordinate E a H ω (.inr (.inl i)) t) := by
  simp only [writer,assembledDrift,
    Sum.elim_inr,Sum.elim_inl,EquationInstance.drift,GivenCompleteHistory.target,
    GivenCompleteHistory.support,nativeCoordinate,ContinuousMap.coe_mk,mindActivity]

/-- Native monotone support corridor for every time and every activity.
The input bounds are on the complete transformed supports at every physical
state in the primitive stopping box. The box is discharged by no-exit; its
faces are not physical caps or regulators. All original rows share one bill. -/
theorem native_rectangle_enclosure (C:OrdinaryCertificateData (E:=E) a H)
    (lo hi:ℝ→Fin (N a)→ℝ) (startLo startHi:Fin (N a)→ℝ)
    (hlo:∀ s i,0 ≤ lo s i) (hstart0:∀ i,0 ≤ startLo i)
    (hstart:∀ ω∈C.stream,∀ i,startLo i ≤ mindActivity (E.observed.path a 0 ω) i ∧
      mindActivity (E.observed.path a 0 ω) i ≤ startHi i)
    (hbound:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ t:HorizonTime (H:ℝ),∀ i,lo t i ≤ support E.observed a t.val.toNNReal ω i ∧
        support E.observed a t.val.toNNReal ω i ≤ hi t i)
    (hLi:∀ i,IntervalIntegrable (fun s ↦ targetLo (E.observed.member a).activity.σ
      (E.observed.member a).activity.g (lo s) (hi s) i) volume 0 H)
    (hUi:∀ i,IntervalIntegrable (fun s ↦ targetHi (E.observed.member a).activity.σ
      (E.observed.member a).activity.g (lo s) (hi s) i) volume 0 H) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,(∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
      ∀ t:HorizonTime (H:ℝ),∀ i,
        max (expConv (E.observed.member a).activity.ν (startLo i)
          (fun s ↦ targetLo (E.observed.member a).activity.σ
            (E.observed.member a).activity.g (lo s) (hi s) i) t-
          4*C.allowance (.inr (.inl i))) 0 ≤
          mindActivity (E.observed.path a t.val.toNNReal ω) i ∧
        mindActivity (E.observed.path a t.val.toNNReal ω) i ≤
          expConv (E.observed.member a).activity.ν (startHi i)
            (fun s ↦ targetHi (E.observed.member a).activity.σ
              (E.observed.member a).activity.g (lo s) (hi s) i) t+
            4*C.allowance (.inr (.inl i)) := by
  obtain ⟨good,hm,hs,hp,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  have hb:∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω):=
    fun t ht ↦ ((hg ω hω).2.2 t ht).1
  refine ⟨hb,fun t i ↦ ?_⟩
  let G:=Classical.choice (hg ω hω).1
  let x:=nativeCoordinate E a H ω (.inr (.inl i))
  let w:=G.noise (.inr (.inl i))
  let T:=fun s:ℝ ↦ target E.observed a s.toNNReal ω i
  let TL:=fun s ↦ targetLo (E.observed.member a).activity.σ
    (E.observed.member a).activity.g (lo s) (hi s) i
  let TU:=fun s ↦ targetHi (E.observed.member a).activity.σ
    (E.observed.member a).activity.g (lo s) (hi s) i
  have hs0:0 ≤ startHi i:=(hstart0 i).trans ((hstart ω (hs hω) i).1.trans
    (hstart ω (hs hω) i).2)
  obtain ⟨xl,hxl,hDl⟩:=A641Awareness.reference_dynamics H.coe_nonneg
    (E.observed.member a).activity.ν_pos (hstart0 i) TL (hLi i)
    (fun s _ ↦ le_max_right _ _)
  obtain ⟨xu,hxu,hDu⟩:=A641Awareness.reference_dynamics H.coe_nonneg
    (E.observed.member a).activity.ν_pos hs0 TU (hUi i)
    (fun s _ ↦ le_max_right _ _)
  have hD:=geometry_activity G i (C.activity_lower i) (C.activity_upper i)
  have hn:∀ s:HorizonTime (H:ℝ),s ≤ t →
      |w s-w ⟨0,le_rfl,H.coe_nonneg⟩| ≤ C.allowance (.inr (.inl i)) := by
    intro s _
    dsimp only [w]
    rw [G.noise_zero,sub_zero,G.noise_actual]
    exact (((hg ω hω).2.2 s.val.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr s.property.2)).2 _).le
  have hh:=A641Awareness.ordered_scalar_enclosure H.coe_nonneg
    (E.observed.member a).activity.ν_pos.le x xl xu w
    (fun s ↦ writer E a ω s.toNNReal (.inr (.inl i)))
    (fun s ↦ (E.observed.member a).activity.ν*(TL s-expConv
      (E.observed.member a).activity.ν (startLo i) TL s))
    (fun s ↦ (E.observed.member a).activity.ν*(TU s-expConv
      (E.observed.member a).activity.ν (startHi i) TU s)) T TL TU hD hDl hDu
    (fun s ↦ activity_writer i s)
    (fun s ↦ by rw [hxl]) (fun s ↦ by rw [hxu])
    (by simpa only [hxl,hxu,expConv_zero,x,nativeCoordinate,ContinuousMap.coe_mk,
      Real.toNNReal_zero,mindActivity] using hstart ω (hs hω) i)
    (C.allowance_pos _).le t
    (fun s _ ↦ target_rectangle _ _ _ (E.observed.member a).activity.σ_pos
      (hlo s) (hbound ω (hs hω) hb s) i) hn
  change max (expConv _ _ _ t-4*C.allowance _) 0 ≤ x t ∧ x t ≤ expConv _ _ _ t+4*C.allowance _
  rw [hxl,hxu] at hh
  constructor
  · apply max_le
    · linarith [(C.allowance_pos (.inr (.inl i))).le]
    · exact (G.physical t.val.toNNReal).1 i
  · linarith [(C.allowance_pos (.inr (.inl i))).le]

end
end MindFormal.A640SharedReports
