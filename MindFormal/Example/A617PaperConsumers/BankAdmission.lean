import MindFormal.Example.A617PaperConsumers.BankBase

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable


theorem regular {s : ℝ} (hs : 0 < s) :
    PresenceIndependentRegularity (mind s).drift := by
  let A := (base).admission (base_admissible) hs
  refine {A.regular with
    drive := fun q _ ↦ drive_branch_regular ε q
    gain := lipschitzOnBalls_of_locallyLipschitz (gain_regular m ε) _
    drive_growth := ?_
    gain_bound := ?_}
  · refine ⟨1 + 2 * ε, by norm_num [ε], fun u hu q hq v ↦ ?_⟩
    have h := drive_bounds ε_pos.le hu hq v
    change |drive ε u q v| ≤ _
    rw [abs_of_nonneg (hu.trans h.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨m * 2, by have := m_pos; positivity, fun z _ ↦ ?_⟩
    have h := gain_bounds m_pos ε_pos.le z
    change |gain m ε z| ≤ _
    rw [abs_of_pos ((m_pos).trans_le h.1)]
    exact h.2.trans (by norm_num [m, ε])

/-- Admission of the exact CO1.17 family. No state enclosure, teaching success,
event, interpreter, correctness conclusion or favorable path is a field.
The base supplies both horizons, unequal element rates, two primary ports,
zero residue, linear presence and all positive independent nontrace rows. -/
theorem admitted {s : ℝ} (hs : 0 < s) :
    InstanceAdmission (mind s) := by
  let A := (base).admission (base_admissible) hs
  refine {A with
    regular := regular hs
    drive_bounded_lipschitz := drive_regular ε
    attention_bounded_lipschitz := score_bounded_regular ε
    output_bounded_lipschitz := score_bounded_regular ε
    attention_lipschitz := (score_regular ε).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    output_lipschitz := (score_regular ε).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    attention_growth := score_growth ε_pos
    output_growth := score_growth ε_pos
    drive_nonnegative := fun u hu q hq v ↦ hu.trans
      (drive_bounds ε_pos.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono ε_pos.le q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w h ↦
      drive_magnitude_mono ε_pos.le hu q h
    drive_magnitude_bounded := ?_
    drive_zero := fun _ ↦ by norm_num [mind, drive, Saturation.ratio]
    gain_positive := fun z _ ↦ (m_pos).trans_le
      (gain_bounds m_pos ε_pos.le z).1
    gain_monotone := gain_mono m_pos.le ε_pos.le
    attention_activity_monotone := fun _ _ _ h ↦ add_le_add h le_rfl
    output_activity_monotone := fun _ _ _ h ↦ add_le_add h le_rfl
    attention_value_monotone := score_value_monotone ε_pos
    output_value_monotone := score_value_monotone ε_pos}
  · intro u _ v
    change drive ε u 0 v < drive ε u 1 v
    dsimp [drive]; have := ε_pos; linarith
  · intro u hu q hq v b t
    refine ⟨u + 2 * ε, fun r ↦ ?_⟩
    have hall (w : Values) : |drive ε u q w| ≤ u + 2 * ε := by
      have h := drive_bounds ε_pos.le hu hq w
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    exact hall _

theorem noise_positive {s : ℝ} (hs : 0 < s)
    (z : InstanceArguments 32 2 (Fin 2) Unit) :
    (∀ i, 0 < (mind s).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind s).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
    (∀ i b t, 0 < (mind s).amplitude z (.inr (.inr (.inl (i, b, t))))
      (.inr (.inr (.inl (i, b, t))))) := by
  simpa [mind, RationalMind.toInstance, base, loading] using
    (show (∀ _ : Fin 32, 0 < s) ∧ (∀ _ _ : Fin 32, 0 < s) ∧
      (∀ (_ : Fin 32) (_ _ : Fin 2), 0 < s) from
      ⟨fun _ ↦ hs, fun _ _ ↦ hs, fun _ _ _ ↦ hs⟩)

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
