import MindFormal.Run.A641Awareness.ConstantInnovation
import MindFormal.Run.CountableContinuationRepair.Rows

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  (E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- Every signed row as well as every activity row is identified with the
original finite Brownian family. Coverage removes all auxiliary stops. -/
theorem coordinate_constant_innovation (a:A) (H:ℝ≥0)
    (c:CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (row:J→ℝ)
    (hloading:∀ t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) c j=row j):
    ∀ᵐ ω ∂μ,∀ t≤H,CompleteProjection.coordinateInnovation E a c t ω=
      ∑ j,row j*(B j t ω-B j 0 ω):=by
  have hh:=A641Awareness.windows_constant
    (CompleteProjection.window E a (coordinateWeight c) H)
    (CompleteProjection.window_covers E a (coordinateWeight c) H) row
    (by intro z j;rw [coordinate_loading];exact hloading z.1 z.2 j)
  simpa only [coordinate_innovation] using hh

end
end MindFormal.A640SharedReports
