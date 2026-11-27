import MindFormal.Example.A617Settling.CodeResponse
import MindFormal.Example.A617Settling.ResidualInformation
import MindFormal.Example.A617Settling.FullState
import MindFormal.Example.A617Settling.NativeCodes
import MindFormal.Run.A617Settling.TimedRecordLimits
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Decode the sufficient state from finite codes on a longer horizon.
The endpoint memory uses closed records; the driving input remains strict past. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def codeCurrent (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H T : ℝ≥0) (hT : T ≤ H) (s : A595Continuing.GroupState A)
    (w : A595Continuing.GroupSource A) {L : ℕ} (e : (A × Bool) → Fin L → ℝ)
    (he : ∀ c, ValidTimes H (clockPause c.2) (e c)) : A595Continuing.GroupState A :=
  (fun a ↦
    (((residualSegment ε hε G complete H s w).response (codeHistories H e he))
        ⟨T, T.coe_nonneg, hT⟩ a,
      RetainedClock.remainingPulse T 1 (s.1 a).2.1 (timedHistory T (e (a, true))),
      fun c ↦ RetainedClock.remainingRelease T (clockPause c) ((s.1 a).2.2 c)
        (timedHistory T (e (a, c)))),
    A595Continuing.advanceBits s.2 (fun a ↦ timedHistory T (e (a, false))))

theorem codeCurrent_actual (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℕ) (T : ℝ≥0) (hT : T ≤ (H : ℝ≥0)) (s : A595Continuing.GroupState A) (ω : Ω) :
    codeCurrent ε hε G complete H T hT s (residualSources G ω)
      (segmentCodes ε hε G complete H s (residualSources G ω) (H+1))
      (segment_codes_valid ε hε G complete H s (residualSources G ω) (H+1)) =
      Residual.fullState ε hε G complete s T ω := by
  let w := residualSources G ω
  let D := residualSegment ε hε G complete H s w
  have hh (c : A × Bool) :
      timedHistory (T : ℝ) (segmentCodes ε hε G complete H s w (H+1) c) =
        ((residualSegment ε hε G complete T s w).history c).val := by
    rw [residual_history_closed_censor ε hε G complete T H hT s w c]
    rw [← segment_codes_history ε hε G complete H s w (H+1) (integer_codes_long H)]
    exact (timedHistory_censor hT _).symm
  apply Prod.ext
  · funext a
    apply Prod.ext
    · change (D.response _ ⟨T, T.coe_nonneg, hT⟩ a) = _
      rw [segment_codes_history ε hε G complete H s w (H+1) (integer_codes_long H)]
      change (D.path a ⟨T, T.coe_nonneg, hT⟩) = _
      rw [Residual.fullState_physical]
      exact (residual_path_eq ε hε G complete s w a H T hT).symm
    · apply Prod.ext
      · change RetainedClock.remainingPulse T 1 _ _ = _
        rw [hh]
        rfl
      · funext c
        change RetainedClock.remainingRelease T (clockPause c) _ _ = _
        rw [hh]
        rfl
  · change A595Continuing.advanceBits s.2 (fun a ↦ timedHistory T
      (segmentCodes ε hε G complete H s w (H+1) (a, false))) = _
    simp_rw [hh]
    rfl

omit [Nonempty A] in
theorem codeCurrent_converge (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H T : ℝ≥0) (hT : T ≤ H) (s : ℕ → A595Continuing.GroupState A)
    (s₀ : A595Continuing.GroupState A) (hs : Tendsto s atTop (𝓝 s₀))
    (w : A595Continuing.GroupSource A) {L : ℕ}
    (e : ℕ → (A × Bool) → Fin L → ℝ) (z : (A × Bool) → Fin L → ℝ)
    (he : ∀ n c, ValidTimes H (clockPause c.2) (e n c))
    (hz : ∀ c, ValidTimes H (clockPause c.2) (z c)) (hl : Tendsto e atTop (𝓝 z))
    (hne : ∀ c k, z c k ≠ (T : ℝ)) :
    Tendsto (fun n ↦ codeCurrent ε hε G complete H T hT (s n) w (e n) (he n)) atTop
      (𝓝 (codeCurrent ε hε G complete H T hT s₀ w z hz)) := by
  have hc c := (continuous_apply c).tendsto z |>.comp hl
  have hm c := timedHistory_labels_eventually (fun n ↦ e n c) (z c) (hc c) T (hne c)
  have ht c := timedHistory_times_tendsto (fun n ↦ e n c) (z c) (hc c) T (hne c)
  apply Filter.Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro a
    apply Filter.Tendsto.prodMk_nhds
    · apply tendsto_subtype_rng.mpr
      have hp := code_response_converge ε hε G complete H s s₀ hs w e z he hz hl a
      exact (show Continuous (fun f : C(HorizonTime (H : ℝ),
        MindState (Fin 1) 2 Unit Unit) ↦ f ⟨T, T.coe_nonneg, hT⟩) by
          fun_prop).tendsto _ |>.comp hp
    · apply Filter.Tendsto.prodMk_nhds
      · exact retained_pulse_converge _ _ (hm (a, true)) (ht (a, true)) _ _
          ((show Continuous (fun z : A595Continuing.GroupState A ↦ (z.1 a).2.1) by
            fun_prop).tendsto s₀ |>.comp hs) T 1
      · apply tendsto_pi_nhds.mpr
        intro c
        exact retained_remainder_converge _ _ (hm (a, c)) (ht (a, c)) _ _
          ((show Continuous (fun z : A595Continuing.GroupState A ↦ (z.1 a).2.2 c) by
            fun_prop).tendsto s₀ |>.comp hs) T (clockPause c)
  · have hb : ∀ᶠ n in atTop, (s n).2 = s₀.2 :=
      (continuous_snd.tendsto s₀ |>.comp hs).eventually (isOpen_discrete {s₀.2} |>.mem_nhds
        (mem_singleton s₀.2))
    apply tendsto_const_nhds.congr'
    filter_upwards [hb, Filter.eventually_all.mpr (fun a ↦ hm (a, false))] with n hn hc
    change A595Continuing.advanceBits s₀.2 _ = A595Continuing.advanceBits (s n).2 _
    rw [hn]
    funext a
    simp only [A595Continuing.advanceBits,
      nextIndex_eq_of_labels _ _ (hc a)]

end
end MindFormal.A617Settling
