import MindFormal.Run.A699Shared.CutObserved
set_option linter.style.header false
set_option maxSynthPendingDepth 8

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- The entire stopped raw received stream is jointly measurable for
the actual cut information, including isolated time values. -/
theorem stopped_input_joint {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    @Measurable (ℝ≥0 × Ω) (GroupInput A N)
      (MeasurableSpace.prod inferInstance hτ.measurableSpace) inferInstance
      (fun z ↦ r.input (min z.1 (τ z.2)) z.2) := by
  have ht : Measurable[hτ.measurableSpace] τ := hτ.measurable.untopD 0
  exact progressive_before_cut r.input_progressive hτ
    (measurable_fst.min (ht.comp measurable_snd)) (fun z ↦ min_le_right z.1 (τ z.2))

/-- A countable auxiliary code of the actual raw past. Its bits are
proved measurable at the cut, and its decoder recovers every past input
pointwise. This code is a component of full retained information, not a
claim that every world's predictive history is standard Borel or that
this component alone is sufficient. -/
structure InputPastCoding {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) where
  bits : Ω → (ℕ → Bool)
  decode : ℝ≥0 × (ℕ → Bool) → GroupInput A N
  known : Measurable[hτ.measurableSpace] bits
  measurable_decode : Measurable decode
  identifies : ∀ t ω, r.input (min t (τ ω)) ω = decode (t, bits ω)

theorem exists_inputPastCoding {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Nonempty (InputPastCoding r hτ) := by
  have hm := stopped_input_joint r hτ
  obtain ⟨bits, decode, hb, hd, he⟩ :=
    @rawInput_nat_code ℝ≥0 Ω (GroupInput A N) inferInstance hτ.measurableSpace
      inferInstance inferInstance inferInstance _ hm
  exact ⟨⟨bits, decode, hb, hd, he⟩⟩

def appendInput {E : Type*} (c : ℝ≥0) (past future : ℝ≥0 → E) (t : ℝ≥0) : E :=
  if t < c then past t else future (t - c)

/-- The strict past and elapsed future recover the literal original
received stream; the future owns the onset value. A pending return is
therefore retained with its original value and time, without resetting
or independently sampling the world's future. -/
theorem append_input_cut {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (ω : Ω) :
    appendInput (τ ω) (fun t ↦ r.input (min t (τ ω)) ω)
      (fun t ↦ (cutObserved r hτ).input t ω) = fun t ↦ r.input t ω := by
  funext t
  unfold appendInput
  split_ifs with ht
  · change r.input (min t (τ ω)) ω = r.input t ω
    rw [min_eq_left ht.le]
  · change r.input (τ ω + (t - τ ω)) ω = r.input t ω
    rw [add_tsub_cancel_of_le (le_of_not_gt ht)]

end
end MindFormal.A699Shared
