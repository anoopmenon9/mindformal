import MindFormal.Run.A640SharedReports.Enclosure
import MindFormal.Tools.A640SharedReports.SupportFunctional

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


/-- Exact full target / original-noise activity functional on the native
history. The lift is defined by ordinary integration by parts, so this
requires no differentiability of the original innovation. The running
positive-part supremum is the proved minimal physical floor correction. -/
theorem native_activity_functional
    (hlo:∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (hup:∀ i,(E.normal.range a).upper (.inr (.inl i))=none) :
    ∀ᵐ ω ∂μ,∀ i,∃ ξ:C(HorizonTime (H:ℝ),ℝ),
      (∀ t,ξ t=CountableScopeRepair.CompleteProjection.coordinateInnovation E a
        (.inr (.inl i)) t.val.toNNReal ω) ∧
      ∃ hT:IntervalIntegrable (fun s ↦ target E.observed a s.toNNReal ω i) volume 0 H,
        nativeCoordinate E a H ω (.inr (.inl i))=
          ReflectedOU.decay (E.observed.member a).activity.ν
            (floorReflection (ReflectedOU.lift H.coe_nonneg (E.observed.member a).activity.ν
              (supportDriver H.coe_nonneg (E.observed.member a).activity.ν
                (mindActivity (E.observed.path a 0 ω) i)
                (fun s ↦ target E.observed a s.toNNReal ω i) hT ξ))) := by
  filter_upwards [native_geometry E a H] with ω hG i
  let G:=Classical.choice hG
  let x:=nativeCoordinate E a H ω (.inr (.inl i))
  let T:=fun s:ℝ ↦ target E.observed a s.toNNReal ω i
  have hd:=G.dynamics (.inr (.inl i))
  have hT:=hd.target_integrable (E.observed.member a).activity.ν_pos.ne' T (activity_writer i)
  have hl:=hd.linearize T (activity_writer i)
  rw [hlo,hup] at hl
  have hx:=normal_scalar H.coe_nonneg _ _ _ hl
  let ν:ℝ≥0:=⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩
  refine ⟨G.noise (.inr (.inl i)),G.noise_actual _,hT,?_⟩
  have he:=scalar_support_functional H.coe_nonneg ν x (G.noise (.inr (.inl i)))
    T hT hx (G.noise_zero _)
  have hν:(ν:ℝ)=(E.observed.member a).activity.ν:=rfl
  rw [hν] at he
  simpa only [x,T,nativeCoordinate,ContinuousMap.coe_mk,Real.toNNReal_zero,
    mindActivity] using he

end
end MindFormal.A640SharedReports
