import MindFormal.Run.PhysicalGlobalNative

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- A global event qualifies on the actual native physical path. -/
theorem native_event_guard {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) (c : Bool) (j : ℕ)
    {t : ℝ} {i : Fin N} (he : R.event c j = some (t,i)) :
    0 ≤ R.reads.guards c (R.realPath t) i := by
  have ht0 := physicalGlobal_event_nonneg R c j (t,i) he
  let H : ℝ≥0 := ⟨t,ht0⟩
  have hf : R.finiteEvent H c j = some (t,i) := by
    rw [physicalGlobal_event_eq,he]
    simp only [censorNativeEvent]
    split_ifs with hle
    · rfl
    · exact absurd (le_refl t) hle
  rw [← physicalGlobal_native_event] at hf
  exact (((R.native H c).search j).attained t i hf).2.2

/-- Actual native record domains and derived clocks. The full physical
state, continuous IV/V guards, positive pauses and strict-past world belong
to the constructed run; no selected history is a field of this assertion. -/
def NativeRecordRules {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) : Prop :=
  (∀ j t i, R.event true j = some (t,i) →
    R.reads.awarenessBar ≤ mindActivity (R.state t) i ∧
      R.reads.attentionBar ≤ R.reads.attention (physicalReadState i (R.realPath t))) ∧
  (∀ j t i, R.event false j = some (t,i) →
    R.reads.outputs i = true ∧
      R.reads.actionBar ≤ R.reads.output (physicalReadState i (R.realPath t))) ∧
  (∀ (H : ℝ≥0) t, t ∈ Icc (0:ℝ) (H:ℝ) → ∀ i,
    (R.pulse t i = 0 ∨ R.pulse t i = 1) ∧
    (R.pulse t i = 1 ↔ ∃ k s, ((R.native H true).search k).event = some (s,i) ∧
      s ≤ t ∧ t < s+R.pause true) ∧
    R.pulse t i = historyPulse (R.pause true) ((R.toFinite H).coupledHistory true).val t i) ∧
  (∀ H c, (R.native H c).release 0 = 0) ∧
  (∀ H c k t i, ((R.native H c).search k).event = some (t,i) →
    (R.native H c).release (k+1) = t+R.pause c)

/-- The domains, half-open binary pulses, initial releases and subsequent
own-event releases hold for every constructed native physical run. -/
theorem native_record_rules {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) : NativeRecordRules R := by
  refine ⟨?_,?_,?_,fun H c ↦ (R.native H c).initial_release,
    fun H c k t i he ↦ (R.native H c).next_release k t i he⟩
  · intro j t i he
    have hg := native_event_guard R true j he
    simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,ite_true,le_min_iff,
      sub_nonneg] at hg
    exact hg
  · intro j t i he
    have hg := native_event_guard R false j he
    simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,Bool.false_eq_true,
      ite_false] at hg
    by_cases ho : R.reads.outputs i = true
    · simp only [ho,ite_true,sub_nonneg] at hg
      exact ⟨ho,hg⟩
    · simp only [ho] at hg
      norm_num at hg
  · intro H t ht i
    have hp := physicalGlobal_pulse_eq R H t ht i
    refine ⟨hp ▸ historyPulse_binary _ _ t i,?_,hp⟩
    rw [physicalGlobal_native_focus_field R H t ht i]
    simp [nativeFocusPulse]

end
end MindFormal.A876HistoryRepair
