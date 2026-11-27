import MindFormal.Example.A617PaperConsumers.BankFocus
import MindFormal.Example.A617PaperConsumers.BankGain

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)
local notation "W" => world noise B reverse q f hf
local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

/-- Both commanded copying and all five refusals are read on the original
native record. Reversal changes the sensed demonstrations and consequently
the selected address. Returned occupants can be any allowed new literals. -/
def QueryCorrect : Prop :=
  (∀ c : Fin 6, q.val = c.val →
    ∃ (k : ℕ) (τ : ℝ) (d : Fin 6), address d = command reverse c ∧
      τ ∈ Ioc (ready : ℝ) ((ready : ℝ) + 1 / 5) ∧
      (((G).native 25 false).search k).event = some (τ, address d) ∧
      (∀ m s i, (((G).native 25 false).search m).event = some (s, i) →
        (ready : ℝ) ≤ s → τ ≤ s) ∧
      ∀ i : Fin 32, 15 ≤ i.val ∧ i.val ≤ 18 →
        ((1 / 10 ^ 23 : ℝ) ≤ mindActivity ((G).state (τ + 1 / 20)) i ↔ i ∈ f d)) ∧
  (6 ≤ q.val →
    (∀ k t i, (((G).native 25 false).search k).event = some (t, i) →
      t ∉ Icc (ready : ℝ) 25) ∧
    ∀ i : Fin 32, 15 ≤ i.val ∧ i.val ≤ 18 →
      mindActivity ((G).state 25) i < (1 / 10 ^ 23 : ℝ))

theorem query_correct
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
      |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) :
    QueryCorrect noise hs B hB H reverse q f hf ω := by
  constructor
  · intro c hqc
    obtain ⟨k, τ, hτ, he, hfirst⟩ :=
      first_correct_command noise hs B hB H reverse q f hf ω hω hx hw c hqc
    have hcmd : (command reverse c).val < 6 := command_range reverse c
    let d : Fin 6 := ⟨(command reverse c).val, hcmd⟩
    have hd : address d = command reverse c := Fin.ext rfl
    rw [ ← hd] at he
    refine ⟨k, τ, d, hd, hτ, he, hfirst, ?_⟩
    intro i hi
    constructor
    · intro hread
      by_contra hn
      have hh := forbidden_activity noise hs B hB H reverse q f hf ω
        hω hx hw k d he hτ hfirst i hi hn
      have hn' : quietX < (1 / 10 ^ 23 : ℝ) := by norm_num [quietX]
      exact (not_lt_of_ge hread) (hh.trans_lt hn')
    · intro hin
      have hh := copied_activity noise hs B hB H reverse q f hf ω
        hω hx hw k d he hτ hfirst i hin
      exact (show (1 / 10 ^ 23 : ℝ) < 1 / 50 by norm_num).le.trans hh.le
  · intro hq
    have hn := refused_commands noise hs B hB H reverse q f hf ω hω hx hw hq
    refine ⟨hn, ?_⟩
    intro i hi
    have hfirst : ∀ k s j, (((G).native 25 false).search k).event = some (s, j) →
        (ready : ℝ) ≤ s → (25 : ℝ) ≤ s := by
      intro k s j he hcut
      exact (lt_of_not_ge (fun hs25 ↦ hn k s j he ⟨hcut, hs25⟩)).le
    have hc := actual_caps noise hs B hB H reverse q f hf ω hω hx hw
    have hh := quiet_row noise hs B hB H W ω (T := 25) le_rfl i
      (fun r hr ↦ by
        rw [new_input_before noise hs B hB H reverse q f hf ω hω hr hr.2 hfirst i hi]
        exact ε_pos.le)
      (fun r hr ↦ (hc r hr).1) (fun r hr ↦ (hc r hr).2.1) hx
      (fun r hr j ↦ hw r hr i j) 25 (by norm_num)
    exact hh.2.trans_lt (by norm_num [quietX])

/-- A complete path certificate with active IV/V at every demonstration,
actual moving surprise, and both native query outcomes. The only conditions
are original solver goodness and the explicitly billed original drivers. -/
theorem complete_path
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
      |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget) :
    QueryCorrect noise hs B hB H reverse q f hf ω ∧
    (actualGain G 0 = m ∧ ∃ t ∈ Ioc (0 : ℝ) 25, m < actualGain G t) ∧
    ∀ k : Fin 12, ∀ c : Bool,
      ∃ j t i, t ∈ Icc (teachingStart k + 1 / 100) (teachingStart k + 11 / 100) ∧
        (((G).native 25 c).search j).event = some (t, i) := by
  exact ⟨query_correct noise hs B hB H reverse q f hf ω hω hx hw,
    actual_gain_moves noise hs B hB H reverse q f hf ω hω,
    teaching_native_events noise hs B hB H reverse q f hf ω hω hx hw⟩

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
