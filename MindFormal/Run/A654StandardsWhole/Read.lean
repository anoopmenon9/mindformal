import MindFormal.Run.CalibrationTransfer.Ordinary

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- Reuse one constructed native event for every compatible consumer. -/
theorem profile_on_geometry (C : OrdinaryCertificateData (E := E) a H)
    (P : OrdinaryProfileData C) {ω : Ω} (G : NativeGeometry E a H ω)
    (hω : ω ∈ C.stream)
    (hb : ∀ t ≤ H, InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω))
    (hw : ∀ t ≤ H, ∀ c,
      |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| < C.allowance c)
    (i : Fin (N a)) (t : HorizonTime (H : ℝ)) :
    |activity E.observed a t.val.toNNReal ω i-P.comparison i t| ≤ P.error i t := by
  have hh := (P.toProfile.path_error hω G hb hw i t).2
  rw [P.error_eq] at hh
  exact hh

end
end MindFormal.A654StandardsWhole
