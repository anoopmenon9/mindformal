import MindTag
import MindFormal.Run.A641Awareness.ProjectedIntegral
import MindFormal.Run.A641Awareness.CompleteIntegral

set_option linter.style.header false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory
open scoped NNReal

/-- PV20.1.2: for the actual original-noise experiment and every fixed
transverse coordinate, the row equals the retained initial row, complete
forcing integral and adapted forward Itô integral. Localization constructs
that integral and proves its adaptedness; no anticipating kernel is called
an Itô integrand. All native writers and modes continue. -/
@[clause "23.10" 39]
theorem result_23_10_39_L645 {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (i : Fin N) (b : Fin N → ℝ) :
    StronglyAdapted E.ground.filtration (projectedIntegral E i b) ∧
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      let G := E.supportHistory ω
      ProjectedHistory.row G i b t =
        Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), ProjectedHistory.loss G i s) *
          (ProjectedHistory.row G i b 0 +
            (∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (∫ u in (0 : ℝ)..s, ProjectedHistory.loss G i u) *
                ProjectedHistory.forcing G i b s) + projectedIntegral E i b t ω) :=
  ⟨projectedIntegral_adapted E i b, projected_integrating_factor E i b⟩

end
end MindFormal.A641Awareness

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

/-- The same formula on an arbitrary heterogeneous complete continuation,
with its original state-dependent correlated innovations. -/
@[clause "23.10" 39]
theorem result_23_10_39_complete_L645
    {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (lower : ∀ a i j, (E.normal.range a).lower (.inl (i, j)) = none)
    (upper : ∀ a i j, (E.normal.range a).upper (.inl (i, j)) = none)
    (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ) (H : ℝ≥0) :
    StronglyAdapted ℱ (CompleteIntegral.integral E a i b H) ∧
    ∀ᵐ ω ∂μ,∀ t ≤ H,
      row E a ω i b t=Real.exp (-∫ s in (0:ℝ)..(t:ℝ),loss E a ω i s)*
        (row E a ω i b 0+
          (∫ s in (0:ℝ)..(t:ℝ),Real.exp (∫ u in (0:ℝ)..s,loss E a ω i u)*forcing E a ω i b s)+
          CompleteIntegral.integral E a i b H t ω) :=
  ⟨CompleteIntegral.adapted E a i b H,CompleteIntegral.representation E lower upper a i b H⟩

end
end MindFormal.A641Awareness
