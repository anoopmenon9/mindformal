import MindFormal.Run.GroupsWorld.InheritedModes
import MindFormal.Run.A695LogicPaper.ClockNative

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set MeasureTheory

variable {C : Type*}

/-- Physical time changes every timed slot, retaining every label and
the canonical empty marker. -/
def history (γ : ℝ) (h : FiniteActionHistory C) : FiniteActionHistory C :=
  ⟨fun k ↦ ((h.val k).1/γ,(h.val k).2),by
    obtain ⟨n,hn⟩ := h.property
    refine ⟨n,fun k hk ↦ ?_⟩
    simp only [hn k hk,emptyActionSlot,zero_div]⟩

theorem history_measurable [MeasurableSpace C] (γ : ℝ) :
    Measurable (history (C := C) γ) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro k
  have hk : Measurable (fun h : FiniteActionHistory C ↦ h.val k) :=
    (measurable_pi_apply k).comp measurable_subtype_coe
  exact ((measurable_fst.comp hk).div_const γ).prodMk (measurable_snd.comp hk)

/-- The history transport is invertible; no pending record is erased. -/
theorem history_inverse (γ : ℝ) (hγ : γ ≠ 0) (h : FiniteActionHistory C) :
    history γ⁻¹ (history γ h)=h := by
  apply Subtype.ext
  funext k
  simp [history,hγ]

/-- The world's strict-past convention commutes with physical time,
including actions exactly at the query time. -/
theorem history_past (γ : ℝ) (hγ : 0 < γ) (h : FiniteActionHistory C) (t : ℝ) :
    actionPast t (history γ h)=history γ (actionPast (γ*t) h) := by
  classical
  apply Subtype.ext
  funext k
  have he : (h.val k).1/γ < t ↔ (h.val k).1 < γ*t := by
    rw [div_lt_iff₀ hγ,mul_comm t γ]
  change (if (h.val k).1/γ < t then ((h.val k).1/γ,(h.val k).2) else _)=_
  simp only [he,actionPast,history]
  split_ifs <;> simp [emptyActionSlot]

/-- Half-open focus windows scale with their own actual timed marks. -/
theorem history_pulse (γ : ℝ) (hγ : 0 < γ) (ρ : ℝ) (h : FiniteActionHistory C)
    (t : ℝ) (i : C) :
    historyPulse (ρ/γ) (history γ h) t i=historyPulse ρ h (γ*t) i := by
  classical
  simp only [historyPulse,history]
  congr 1
  apply propext
  constructor
  · rintro ⟨k,hk,hs,ht⟩
    refine ⟨k,hk,?_,?_⟩
    · simpa only [mul_comm] using (div_le_iff₀ hγ).mp hs
    · rw [← add_div] at ht
      simpa only [mul_comm] using (lt_div_iff₀ hγ).mp ht
  · rintro ⟨k,hk,hs,ht⟩
    refine ⟨k,hk,?_,?_⟩
    · exact (div_le_iff₀ hγ).mpr (by simpa only [mul_comm] using hs)
    · rw [← add_div]
      exact (lt_div_iff₀ hγ).mpr (by simpa only [mul_comm] using ht)

end
end MindFormal.A695LogicPaper.ClockTransport
