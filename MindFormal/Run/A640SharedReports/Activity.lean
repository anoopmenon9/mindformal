import MindFormal.Run.A640SharedReports.Enclosure
import MindFormal.Tools.A640SharedReports.ActivityBound

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators
variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB} {a:A} {H:ℝ≥0}

theorem geometry_activity_convolution {ω:Ω} (G:NativeGeometry E a H ω)
    (i:Fin (N a)) (hlo:(E.normal.range a).lower (.inr (.inl i))=some 0)
    (hup:(E.normal.range a).upper (.inr (.inl i))=none)
    {b:ℝ} (hb:0 ≤ b) (noise:∀ t,|G.noise (.inr (.inl i)) t| ≤ b) :
    IntervalIntegrable (fun s ↦ target E.observed a s.toNNReal ω i) volume 0 H ∧
    ∀ t:HorizonTime (H:ℝ),
      |mindActivity (E.observed.path a t.val.toNNReal ω) i-
        expConv (E.observed.member a).activity.ν (mindActivity (E.observed.path a 0 ω) i)
          (fun s ↦ target E.observed a s.toNNReal ω i) t| ≤ 2*b := by
  let T:=fun s:ℝ ↦ target E.observed a s.toNNReal ω i
  have hd:=G.dynamics (.inr (.inl i))
  have hT:=hd.target_integrable (E.observed.member a).activity.ν_pos.ne' T (activity_writer i)
  have hl:=hd.linearize T (activity_writer i)
  rw [hlo,hup] at hl
  have hx:=normal_scalar H.coe_nonneg _ _ _ hl
  refine ⟨hT,fun t ↦ ?_⟩
  have hh:=scalar_convolution_bound H.coe_nonneg (E.observed.member a).activity.ν_pos
    _ _ T hT (fun _ _ ↦ le_max_right _ _) hx hb (by
      intro s
      rw [G.noise_zero,sub_zero]
      exact noise s) t
  simpa only [nativeCoordinate,ContinuousMap.coe_mk,mindActivity,Real.toNNReal_zero,T] using hh

end
end MindFormal.A640SharedReports
