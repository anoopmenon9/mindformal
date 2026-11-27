import MindFormal.Run.A617Choice.RelationIntegral
import MindFormal.Tools.A617Choice.Omission
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 16.25.4: the exact omission/binding condition at a zero directed
link is derived from complete II, including its positive binding term.
Every other incoming relation remains in S. The finite integrating-factor
identity then retains initial W, the full forcing, the endogenous changing
gain in both forcing and loss, and the actual original-row innovation.
Its forward stochastic integral is constructed from bounded predictable
factors and original L2 rows, with exhausting factor/variation stops.
It is not an anticipating kernel or a mean identity. An unfavorable word
alone supplies neither this inequality nor a negative link; no arbitrary
semantic circuit is asserted to have been acquired. -/
@[clause "16.25" 4]
theorem result_16_25_4_L621
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (boundary : A648CenteredOccupation.NativeBoundaries E) :
    (∀ a (u q : Fin (N a) → ℝ)
      (s : MindState (Fin (N a)) (n a) (V a) (Λ a)) (i j : Fin (N a)),
      PhysicalMindState s → mindRelation s i j = 0 →
      (assembledDrift (E.observed.member a).drift u q s (.inl (i, j)) < 0 ↔
        0 < (E.observed.member a).presence (mindTrace s j) ∧
          (E.observed.member a).β * mindActivity s i / (1 - (E.observed.member a).β) <
            (∑ l ∈ Finset.univ.erase j, mindRelation s i l * mindActivity s l) -
              (E.observed.member a).drive (u i) (q i) (mindValue s i))) ∧
    (∀ a i j, ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0,
      t ≤ (E.equations.window k).time ω →
        relationCurve E a i j ω t =
          Real.exp (-∫ s in (0 : ℝ)..(t : ℝ), relationLoss E a i j ω s) *
            (relationCurve E a i j ω 0 +
              (∫ s in (0 : ℝ)..(t : ℝ),
                Real.exp (∫ u in (0 : ℝ)..s, relationLoss E a i j ω u) *
                  relationForce E a i j ω s) + relationForwardIntegral E a i j k t ω)) := by
  constructor
  · intro a u q s i j hs hw
    rw [assembled_writer_forcing_loss, hw, mul_zero, sub_zero]
    exact omission_binding (E.admitted a).binding_lt_one
      ((E.admitted a).gain_positive _ (fun _ _ ↦ abs_nonneg _))
      ((E.admitted a).presence_nonnegative _ (hs.2 j))
  · exact native_relation_integrating_factor E boundary

end
end MindFormal.A617Choice
