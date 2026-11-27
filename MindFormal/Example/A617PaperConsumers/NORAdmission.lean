import MindFormal.Example.A617PaperConsumers.NORBase

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
attribute [local instance] Classical.decEq Classical.propDecidable

theorem base_gain_pos {N : ℕ} (hN : 5 ≤ N) : 0 < (1 / 100 : ℝ) / (2 * N ^ 2) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  positivity

theorem regular {N : ℕ} (hN : 5 ≤ N) {s : ℝ} (hs : 0 < s) :
    PresenceIndependentRegularity (mind hN s).drift := by
  let A := (base hN).admission (base_admissible hN) hs
  refine {A.regular with
    drive := fun q _ ↦ drive_branch_regular (1 / 10000) q
    gain := lipschitzOnBalls_of_locallyLipschitz (gain_regular ((1 / 100 : ℝ) / (2 * N ^ 2)) 1) _
    drive_growth := ?_
    gain_bound := ?_}
  · refine ⟨1 + 2 * (1 / 10000 : ℝ), by norm_num, fun u hu q hq v ↦ ?_⟩
    have h := drive_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10000) hu hq v
    change |drive (1 / 10000) u q v| ≤ _
    rw [abs_of_nonneg (hu.trans h.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨((1 / 100 : ℝ) / (2 * N ^ 2)) * 2, by have := base_gain_pos hN; positivity, fun z _ ↦
      ?_⟩
    have h := gain_bounds (base_gain_pos hN) (by norm_num : (0 : ℝ) ≤ 1) z
    change |gain ((1 / 100 : ℝ) / (2 * N ^ 2)) 1 z| ≤ _
    rw [abs_of_pos ((base_gain_pos hN).trans_le h.1)]
    convert h.2 using 1
    ring

/-- Admission of the exact CO1.20 family. No state enclosure, program,
event, interpreter, correctness conclusion or favorable path is a field.
The base supplies both horizons, unequal element rates, two primary ports,
zero residue, linear presence and all positive independent nontrace rows. -/
theorem admitted {N : ℕ} (hN : 5 ≤ N) {s : ℝ} (hs : 0 < s) :
    InstanceAdmission (mind hN s) := by
  let A := (base hN).admission (base_admissible hN) hs
  refine {A with
    regular := regular hN hs
    drive_bounded_lipschitz := drive_regular (1 / 10000)
    attention_bounded_lipschitz := score_bounded_regular (1 / 10000)
    output_bounded_lipschitz := score_bounded_regular (1 / 10000)
    attention_lipschitz := (score_regular (1 / 10000)).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    output_lipschitz := (score_regular (1 / 10000)).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    attention_growth := score_growth (by norm_num : (0 : ℝ) < 1 / 10000)
    output_growth := score_growth (by norm_num : (0 : ℝ) < 1 / 10000)
    drive_nonnegative := fun u hu q hq v ↦ hu.trans
      (drive_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10000) hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono (by norm_num) q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w h ↦
      drive_magnitude_mono (by norm_num) hu q h
    drive_magnitude_bounded := ?_
    drive_zero := fun _ ↦ by norm_num [mind, drive, Saturation.ratio]
    gain_positive := fun z _ ↦ (base_gain_pos hN).trans_le
      (gain_bounds (base_gain_pos hN) (by norm_num : (0 : ℝ) ≤ 1) z).1
    gain_monotone := gain_mono (base_gain_pos hN).le (by norm_num)
    attention_activity_monotone := fun _ _ _ h ↦ add_le_add h le_rfl
    output_activity_monotone := fun _ _ _ h ↦ add_le_add h le_rfl
    attention_value_monotone := score_value_monotone (by norm_num : (0 : ℝ) < 1 / 10000)
    output_value_monotone := score_value_monotone (by norm_num : (0 : ℝ) < 1 / 10000)}
  · intro u _ v
    change drive (1 / 10000) u 0 v < drive (1 / 10000) u 1 v
    dsimp [drive]; linarith
  · intro u hu q hq v b t
    refine ⟨u + 2 * (1 / 10000 : ℝ), fun r ↦ ?_⟩
    have hall (w : Values) : |drive (1 / 10000) u q w| ≤ u + 2 * (1 / 10000 : ℝ) := by
      have h := drive_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10000) hu hq w
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    exact hall _

theorem noise_positive {N : ℕ} (hN : 5 ≤ N) {s : ℝ} (hs : 0 < s)
    (z : InstanceArguments N 2 (Fin 2) Unit) :
    (∀ i, 0 < (mind hN s).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind hN s).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
    (∀ i b t, 0 < (mind hN s).amplitude z (.inr (.inr (.inl (i, b, t))))
      (.inr (.inr (.inl (i, b, t))))) := by
  simpa [mind, RationalMind.toInstance, base, loading] using
    (show (∀ _ : Fin N, 0 < s) ∧ (∀ _ _ : Fin N, 0 < s) ∧
      (∀ (_ : Fin N) (_ _ : Fin 2), 0 < s) from
      ⟨fun _ ↦ hs, fun _ _ ↦ hs, fun _ _ _ ↦ hs⟩)

end
end MindFormal.A617PaperConsumers.Moving.NOR
