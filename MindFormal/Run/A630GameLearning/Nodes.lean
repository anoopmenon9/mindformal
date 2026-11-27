import MindFormal.Run.A630GameLearning.Sequential
import MindFormal.Tools.A640Standards.KernelError

set_option linter.style.header false
set_option linter.style.longLine false
set_option maxSynthPendingDepth 512
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J Pending History : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace Pending] [MeasurableSpace History] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (D : Interface Ω Pending History)

local notation "Z" => State (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (Pending := Pending) (History := History)

/-- `visited` is the declared node's event in the actual full encounter.
For free-node sampling replace it by visited ∩ free, in BOTH places. -/
def nodeLaw (k : ℕ) (visited : Set Ω) : Measure Z :=
  (cond μ visited).map (cumulative E D k)

theorem node_actual (k : ℕ) {visited : Set Ω} (hv : MeasurableSet visited)
    (pos : 0 < μ.real visited) {S : Set Z} (hS : MeasurableSet S) :
    IsProbabilityMeasure (nodeLaw E D k visited) ∧
      (nodeLaw E D k visited).real S =
        μ.real (visited ∩ cumulative E D k ⁻¹' S) / μ.real visited := by
  have hn : μ visited ≠ 0 := by
    intro hz
    simp only [measureReal_def, hz, ENNReal.toReal_zero] at pos
    exact lt_irrefl _ pos
  have : IsProbabilityMeasure (cond μ visited) := cond_isProbabilityMeasure hn
  refine ⟨by unfold nodeLaw; infer_instance, ?_⟩
  rw [nodeLaw, measureReal_def, Measure.map_apply (cumulative_measurable E D k) hS]
  exact A640Standards.KernelError.conditional_real μ visited
    (cumulative E D k ⁻¹' S) hv

/-- The continuation kernel is obtained from the same actual E after
conditioning on the complete cumulative history at this edge. -/
theorem continuation (k : ℕ) (f : Chunk (A := A) (N := N) (n := n) (V := V) (Λ := Λ) → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ r, ‖f r‖ ≤ C) :
    μ[fun ω ↦ f (decode E D k (code E D k ω)) |
      MeasurableSpace.comap (cumulative E D k) inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂recordKernel μ (cumulative E D k) (code E D k) (decode E D k)
        (cumulative E D k ω) :=
  recordKernel_conditional_bounded μ _ _ (cumulative_measurable E D k)
    (code_measurable E D k) (decode_measurable E D k) f hf hb

/-- Explicit null-history conventions are supplied separately. They do
not claim to be identified by on-path observations, and do not change any
actual finite encounter law. A different preparation uses its own native
experiment, rather than treating this convention as an on-path inference. -/
theorem null_conventions (nulls : ℕ → Set Z) (hn : ∀ k, MeasurableSet (nulls k))
    (hz : ∀ k, law E D k (nulls k) = 0) (off : ℕ → Kernel Z Z) (m : ℕ) :
    iteratedHistoryLaw (μ.map (cumulative E D 0))
      (fun k ↦ Kernel.piecewise (hn k) (off k) (edge E D k)) m =
        μ.map (cumulative E D m) := by
  rw [← law_actual E D m]
  symm
  apply iteratedHistoryLaw_version
  intro k
  have ha : ∀ᵐ z ∂law E D k, z ∉ nulls k := by
    rw [ae_iff]
    simpa using hz k
  filter_upwards [ha] with z h
  simp only [Kernel.piecewise_apply, ite_eq_right (fun hh ↦ (h hh).elim)]

end
end MindFormal.A630GameLearning.Sequential
