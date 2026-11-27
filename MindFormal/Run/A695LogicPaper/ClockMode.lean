import MindFormal.Run.A695LogicPaper.ClockRecords

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Actual focus includes inherited half-open pulses and every later
native attention mark. All of them use the same physical clock. -/
theorem mode (r : ObservedContinuation μ ℱ A N n V Λ J)
    (γ : ℝ≥0) (hγ : 0 < γ) (t : ℝ≥0) (ω : Ω) :
    (observed r γ hγ).rawMode t ω=r.rawMode (γ*t) ω := by
  rw [(observed r γ hγ).rawMode_horizon (Nat.le_ceil t) ω,
    r.rawMode_horizon (mul_le_mul_of_nonneg_left (Nat.le_ceil t) γ.2) ω]
  funext a i
  change max (if (t:ℝ) < ((r.pulseRemaining a ω i/γ:ℝ≥0):ℝ) then 1 else 0)
      (historyPulse (((r.member a).pause true:ℝ)/(γ:ℝ))
        ((observed r γ hγ).records ⌈t⌉₊ ω a true).val t i)=_
  rw [records,history_pulse (γ:ℝ) hγ]
  simp only [residualPulse,NNReal.coe_mul,NNReal.coe_div]
  simp only [lt_div_iff₀ (show 0 < (γ:ℝ) from hγ),mul_comm (t:ℝ) (γ:ℝ)]

/-- A world query can equivalently unscale its strict past before or
after censoring. No act at the query time is made available early. -/
theorem history_past_inverse {C : Type*} (γ : ℝ) (hγ : 0 < γ)
    (h : FiniteActionHistory C) (t : ℝ) :
    history γ⁻¹ (actionPast t h)=actionPast (γ*t) (history γ⁻¹ h) := by
  rw [history_past γ⁻¹ (inv_pos.mpr hγ)]
  congr 2
  field_simp

private def chronological {C : Type*} (γ : ℝ) (hγ : 0 < γ)
    (h : {h : FiniteActionHistory C // ChronologicalHistory h}) :
    {h : FiniteActionHistory C // ChronologicalHistory h} :=
  ⟨history γ h.val,by
    obtain ⟨hn,ho,hp,he⟩ := h.property
    refine ⟨fun n c hc ↦ div_nonneg (hn n c hc) hγ.le,
      fun n m c d hnm hc hd ↦ (div_lt_div_iff_of_pos_right hγ).mpr (ho n m c d hnm hc hd),
      hp,?_⟩
    intro n hc
    change ((h.val.val n).1/γ,(h.val.val n).2)=_
    rw [he n hc]
    simp [emptyActionSlot]⟩

private theorem chronological_measurable {C : Type*} [MeasurableSpace C]
    (γ : ℝ) (hγ : 0 < γ) : Measurable (chronological (C := C) γ hγ) :=
  ((history_measurable γ).comp measurable_subtype_coe).subtype_mk

/-- The causal world retains its complete original state and random
ground. Only its physical calendar and the units of timed action marks
are changed. Its actual strict-past receipt identity is proved. -/
def receipts (r : ObservedContinuation μ ℱ A N n V Λ J)
    (γ : ℝ≥0) (hγ : 0 < γ) (C : r.CausalReceipts) :
    (observed r γ hγ).CausalReceipts where
  emit t h ω := C.emit (γ*t) (fun a ↦ history (γ:ℝ)⁻¹ (h a)) ω
  progressive H := by
    have hp := C.progressive (γ*H)
    let emit := C.emit
    let : MeasurableSpace Ω := ℱ (γ*H)
    let F : Iic H × (ActionHistories A N × Ω) →
        Iic (γ*H) × (ActionHistories A N × Ω) := fun p ↦
      (⟨γ*p.1,mul_le_mul_of_nonneg_left p.1.property γ.2⟩,
        (fun a ↦ chronological (γ:ℝ)⁻¹ (inv_pos.mpr hγ) (p.2.1 a)),p.2.2)
    have hF : Measurable F := by
      apply Measurable.prodMk
      · exact (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).subtype_mk
      · apply Measurable.prodMk
        · exact Measurable.of_eval fun a ↦ (chronological_measurable _ _).comp
            ((measurable_pi_apply a).comp (measurable_fst.comp measurable_snd))
        · exact measurable_snd.comp measurable_snd
    have he : (fun p : Iic H × (ActionHistories A N × Ω) ↦
        emit (γ*p.1) (fun a ↦ history (γ:ℝ)⁻¹
          (actionPast p.1 (p.2.1 a).val)) p.2.2)=
        (fun p ↦ emit p.1 (fun a ↦ actionPast p.1 (p.2.1 a).val) p.2.2) ∘ F := by
      funext p
      congr 1
      funext a
      exact history_past_inverse (γ:ℝ) hγ _ _
    change Measurable _
    rw [he]
    exact hp.comp hF
  actual t ω := by
    change r.input (γ*t) ω=_
    rw [C.actual]
    congr 1
    funext a
    change actionPast (γ*t) (r.records ⌈γ*t⌉₊ ω a false).val=
      history (γ:ℝ)⁻¹ (actionPast t ((observed r γ hγ).records ⌈t⌉₊ ω a false).val)
    rw [records,history_past (γ:ℝ) hγ,history_inverse _ (NNReal.coe_ne_zero.mpr hγ.ne')]
    exact r.actionPast_horizon (Nat.le_ceil (γ*t))
      (mul_le_mul_of_nonneg_left (Nat.le_ceil t) γ.2) ω a

end
end MindFormal.A695LogicPaper.ClockTransport
