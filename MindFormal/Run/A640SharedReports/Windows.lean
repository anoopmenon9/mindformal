import MindFormal.Run.A640SharedReports.Enclosure
import MindFormal.Tools.A640SharedReports.ActivityWindow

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

/-- A single derived event supports every complete interval test on the
same original run. The complete target is moving; only comparison bounds
are constant. No reset of traces, clocks, values or primitive noise occurs. -/
theorem native_windows (C:OrdinaryCertificateData (E:=E) a H) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,(∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) ∧
      ∀ i (c t:HorizonTime (H:ℝ)),c ≤ t → ∀ lo hi:ℝ,0 ≤ lo → 0 ≤ hi →
        (∀ s:HorizonTime (H:ℝ),s∈Icc c t →
          lo ≤ target E.observed a s.val.toNNReal ω i ∧
          target E.observed a s.val.toNNReal ω i ≤ hi) →
        expConv (E.observed.member a).activity.ν
          (mindActivity (E.observed.path a c.val.toNNReal ω) i)
          (fun _ ↦ lo) ((t:ℝ)-c)-4*C.allowance (.inr (.inl i)) ≤
          mindActivity (E.observed.path a t.val.toNNReal ω) i ∧
        mindActivity (E.observed.path a t.val.toNNReal ω) i ≤
          expConv (E.observed.member a).activity.ν
            (mindActivity (E.observed.path a c.val.toNNReal ω) i)
            (fun _ ↦ hi) ((t:ℝ)-c)+4*C.allowance (.inr (.inl i)) := by
  obtain ⟨good,hm,hs,hp,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ⟨fun t ht ↦ ((hg ω hω).2.2 t ht).1,?_⟩⟩
  let G:=Classical.choice (hg ω hω).1
  intro i c t hct lo hi hlo hhi hbounds
  have hn:∀ s:HorizonTime (H:ℝ),s ≤ t →
      |G.noise (.inr (.inl i)) s-G.noise (.inr (.inl i)) ⟨0,le_rfl,H.coe_nonneg⟩| ≤
      C.allowance (.inr (.inl i)):=by
    intro s _
    rw [G.noise_zero,sub_zero,G.noise_actual]
    exact (((hg ω hω).2.2 s.val.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr s.property.2)).2 _).le
  exact scalar_window_enclosure H.coe_nonneg (E.observed.member a).activity.ν_pos
    (nativeCoordinate E a H ω (.inr (.inl i))) (G.noise (.inr (.inl i)))
    (fun s ↦ writer E a ω s.toNNReal (.inr (.inl i)))
    (fun s ↦ target E.observed a s.toNNReal ω i)
    (geometry_activity G i (C.activity_lower i) (C.activity_upper i))
    (activity_writer i) (C.allowance_pos _).le hlo hhi c t hct hbounds hn

end
end MindFormal.A640SharedReports
