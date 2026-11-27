import MindFormal.Example.A617Settling.CodeModes
import MindFormal.Example.A617Settling.Drift
import MindFormal.Run.A617Settling.PhysicalConvergence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Continuity of the existing full physical response in a convergent
preparation and finite record code. No native event is prescribed here. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem code_response_converge (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : ℕ → A595Continuing.GroupState A) (s₀ : A595Continuing.GroupState A)
    (hs : Tendsto s atTop (𝓝 s₀)) (w : A595Continuing.GroupSource A) {L : ℕ}
    (e : ℕ → (A × Bool) → Fin L → ℝ) (z : (A × Bool) → Fin L → ℝ)
    (he : ∀ n c, ValidTimes H (clockPause c.2) (e n c))
    (hz : ∀ c, ValidTimes H (clockPause c.2) (z c))
    (hl : Tendsto e atTop (𝓝 z)) (a : A) :
    Tendsto (fun n ↦ (residualSegment ε hε G complete H (s n) w).memberResponse
      (codeHistories H (e n) (he n)) a) atTop
      (𝓝 ((residualSegment ε hε G complete H s₀ w).memberResponse (codeHistories H z hz) a)) := by
  let D := residualSegment ε hε G complete H s₀ w
  let E := fun n ↦ residualSegment ε hε G complete H (s n) w
  let hn := fun n ↦ codeHistories H (e n) (he n)
  let h₀ := codeHistories H z hz
  have hi := code_modes_integral ε hε G complete H s s₀ hs w e z he hz hl a
  have hstart : Tendsto (fun n ↦ ((s n).1 a).1.val) atTop (𝓝 (s₀.1 a).1.val) :=
    (show Continuous (fun z : A595Continuing.GroupState A ↦ (z.1 a).1.val) by
      fun_prop).tendsto s₀ |>.comp hs
  exact physical_fixed_converge (coefficients ε) (D.equations.member a).regular
    H.coe_nonneg (by norm_num : (0 : ℝ) ≤ 5/2)
    (fun n ↦ (E n).input (hn n) a) (fun n ↦ (E n).pulse (hn n) a)
    (D.input h₀ a) (D.pulse h₀ a)
    (fun n ↦ ((s n).1 a).1.val) (s₀.1 a).1.val (D.equations.member a).driver
    (fun n ↦ (E n).memberResponse (hn n) a) (D.memberResponse h₀ a)
    (fun n ↦ residual_group_response_spec (E n) (hn n) a)
    (residual_group_response_spec D h₀ a)
    (fun n t ↦ segment_input_norm ε hε G complete H (s n) w (hn n) a t)
    (fun t ↦ segment_input_norm ε hε G complete H s₀ w h₀ a t)
    (fun n t ↦ segment_input_nonneg ε hε G complete H (s n) w (hn n) a t)
    (fun t ↦ segment_input_nonneg ε hε G complete H s₀ w h₀ a t)
    (fun _ t i ↦ residualPulse_binary _ _ _ t i)
    (fun t i ↦ residualPulse_binary _ _ _ t i) hstart hi.1 hi.2

end
end MindFormal.A617Settling
