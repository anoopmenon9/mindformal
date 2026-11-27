import MindFormal.Example.A617Settling.NativeCodes
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Every convergent subsequence of the original records satisfies the
weak native inequalities with the original limiting physical response. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_codes_weak_limit (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℕ) (s : ℕ → A595Continuing.GroupState A) (s₀ : A595Continuing.GroupState A)
    (hs : Tendsto s atTop (𝓝 s₀)) (w : A595Continuing.GroupSource A)
    (z : (A × Bool) → Fin (H + 1) → ℝ)
    (hz : ∀ c, ValidTimes H (clockPause c.2) (z c))
    (hl : Tendsto (fun n ↦ segmentCodes ε hε G complete H (s n) w (H + 1)) atTop (𝓝 z)) :
    let D := residualSegment ε hε G complete H s₀ w
    ∀ c, WeakNativeTimes H ((s₀.1 c.1).2.2 c.2) (clockPause c.2) (z c)
      (fun t ↦ scoreReading c.2
        ((D.memberResponse (codeHistories H z hz) c.1).IccExtend (Nat.cast_nonneg H) t)) := by
  intro D c
  let E := fun n ↦ residualSegment ε hε G complete H (s n) w
  let e := fun n ↦ segmentCodes ε hε G complete H (s n) w (H+1)
  let x := fun n ↦ (E n).memberResponse (E n).history c.1
  let y := D.memberResponse (codeHistories H z hz) c.1
  have hp : Tendsto x atTop (𝓝 y) := by
    have ht := code_response_converge ε hε G complete H s s₀ hs w e z
      (fun n ↦ segment_codes_valid ε hε G complete H (s n) w (H+1)) hz hl c.1
    dsimp only [e] at ht
    simp_rw [segment_codes_history ε hε G complete H _ w (H+1) (integer_codes_long H)] at ht
    exact ht
  have hsp := scoreReading_converge c.2 x y hp
  have henter : Tendsto (fun n ↦ (((s n).1 c.1).2.2 c.2 : ℝ)) atTop
      (𝓝 ((s₀.1 c.1).2.2 c.2 : ℝ)) :=
    (show Continuous (fun z : A595Continuing.GroupState A ↦ ((z.1 c.1).2.2 c.2 : ℝ)) by
      fun_prop).tendsto s₀ |>.comp hs
  apply strict_times_weak_limit (fun n ↦ e n c) (z c)
    ((continuous_apply c).tendsto z |>.comp hl)
    (fun n ↦ (((s n).1 c.1).2.2 c.2 : ℝ)) ((s₀.1 c.1).2.2 c.2) henter
    ((s₀.1 c.1).2.2 c.2).coe_nonneg
    (fun n t ↦ scoreReading c.2 ((x n).IccExtend (Nat.cast_nonneg H) t))
    (fun t ↦ scoreReading c.2 (y.IccExtend (Nat.cast_nonneg H) t))
    (fun n ↦ segment_codes_strict ε hε G complete H (s n) w (H+1) c)
  · intro t _
    exact extended_read_converge (Nat.cast_nonneg H) _ _ hsp (fun _ ↦ t) t tendsto_const_nhds
  · intro k _
    exact extended_read_converge (Nat.cast_nonneg H) _ _ hsp (fun n ↦ e n c k) (z c k)
      ((continuous_apply k).tendsto (z c) |>.comp ((continuous_apply c).tendsto z |>.comp hl))

end
end MindFormal.A617Settling
