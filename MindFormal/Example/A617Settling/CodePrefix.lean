import MindFormal.Example.A617Settling.CodeCurrent
import MindFormal.Example.A617Settling.NativeCodeIdentification
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Strict-prefix identification recovers the complete sufficient state.
Subsequence extraction supplies continuity away from true native event times. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- Causal physical uniqueness is combined with all retained finite record decoders.
theorem codeCurrent_eq_of_prefix_agree (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℕ) (T : ℝ≥0) (hT : T < (H : ℝ≥0)) (s : A595Continuing.GroupState A) (ω : Ω)
    (z : (A × Bool) → Fin (H + 1) → ℝ)
    (hz : ∀ c : A × Bool, ValidTimes H (clockPause c.2) (z c))
    (heq : ∀ c k, min (z c k)
      (segmentCodes ε hε G complete H s (residualSources G ω) (H+1) c k) < H →
        z c k = segmentCodes ε hε G complete H s (residualSources G ω) (H+1) c k) :
    codeCurrent ε hε G complete H T hT.le s (residualSources G ω) z hz =
      Residual.fullState ε hε G complete s T ω := by
  let w := residualSources G ω
  let D := residualSegment ε hε G complete H s w
  let e := segmentCodes ε hε G complete H s w (H+1)
  have hTr : (T : ℝ) ≤ ((H : ℝ≥0) : ℝ) := hT.le
  have hh : codeHistories (H : ℝ) e
      (segment_codes_valid ε hε G complete H s w (H+1)) = D.history := by
    exact segment_codes_history ε hε G complete H s w (H+1) (integer_codes_long H)
  have hm (c : A × Bool) : timedHistory T (z c) = timedHistory T (e c) :=
    timedHistory_eq_of_prefix_agree hT (z c) (e c) (heq c)
  have hp : ∀ c, actionPast (T : ℝ) (codeHistories H z hz c).val =
      actionPast (T : ℝ) (D.history c).val := by
    intro c
    rw [← segment_codes_history ε hε G complete H s w (H+1) (integer_codes_long H)]
    exact timedHistory_past_eq_of_early_agree (z c) (e c)
      (fun k hk ↦ heq c k (hk.trans hT))
  rw [← codeCurrent_actual ε hε G complete H T hT.le s ω]
  apply Prod.ext
  · funext a
    apply Prod.ext
    · change D.response (codeHistories H z hz) ⟨T, T.coe_nonneg, hTr⟩ a =
        D.response (codeHistories H e (segment_codes_valid ε hε G complete H s w (H+1)))
          ⟨T, T.coe_nonneg, hTr⟩ a
      rw [hh]
      exact congrFun (residual_group_causal D (codeHistories H z hz) D.history
        ⟨T, T.coe_nonneg, hTr⟩ hp ⟨T, T.coe_nonneg, hTr⟩ le_rfl) a
    · apply Prod.ext
      · change RetainedClock.remainingPulse T 1 _ _ = _
        rw [hm]
        rfl
      · funext c
        change RetainedClock.remainingRelease T (clockPause c) _ _ = _
        rw [hm]
        rfl
  · change A595Continuing.advanceBits s.2 (fun a ↦ timedHistory T (z (a, false))) = _
    simp_rw [hm]
    rfl

set_option maxHeartbeats 800000 in
-- Every extracted compact code limit is identified with the actual native prefix.
theorem native_state_converge_on_prefix (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s₀ : A595Continuing.GroupState A) :
    ∀ᵐ ω ∂G.μ, ∀ (H : ℕ) (T : ℝ≥0), T < (H : ℝ≥0) →
      (∀ c k, segmentCodes ε hε G complete H s₀ (residualSources G ω) (H+1) c k ≠
        (T : ℝ)) → ∀ s : ℕ → A595Continuing.GroupState A, Tendsto s atTop (𝓝 s₀) →
      Tendsto (fun n ↦ Residual.fullState ε hε G complete (s n) T ω) atTop
        (𝓝 (Residual.fullState ε hε G complete s₀ T ω)) := by
  filter_upwards [native_codes_identify ε hε G complete s₀] with ω hi H T hT hne s hs
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  let r := s ∘ ns
  let e := fun n ↦ segmentCodes ε hε G complete H (r n) (residualSources G ω) (H+1)
  obtain ⟨z, hz, φ, hφ, hl⟩ := validTimes_subseq (Nat.cast_nonneg H)
    (fun c : A × Bool ↦ clockPause c.2) (H+1) e
    (fun n ↦ segment_codes_valid ε hε G complete H (r n) (residualSources G ω) (H+1))
  have hr : Tendsto (r ∘ φ) atTop (𝓝 s₀) := (hs.comp hns).comp hφ.tendsto_atTop
  have hid := hi H (r ∘ φ) hr z hz hl
  have hzT : ∀ c k, z c k ≠ (T : ℝ) := fun c ↦
    codes_avoid_of_prefix_agree hT _ _ (hid c) (hne c)
  have hc := codeCurrent_converge ε hε G complete H T hT.le (r ∘ φ) s₀ hr
    (residualSources G ω) (e ∘ φ) z
    (fun n ↦ segment_codes_valid ε hε G complete H (r (φ n)) (residualSources G ω) (H+1))
    hz hl hzT
  rw [codeCurrent_eq_of_prefix_agree ε hε G complete H T hT s₀ ω z hz hid] at hc
  refine ⟨φ, ?_⟩
  convert hc using 1
  funext n
  exact (codeCurrent_actual ε hε G complete H T hT.le (r (φ n)) ω).symm

end
end MindFormal.A617Settling
