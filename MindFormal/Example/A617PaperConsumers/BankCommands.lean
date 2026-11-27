import MindFormal.Example.A617PaperConsumers.BankScores
import MindFormal.Run.A617PaperConsumers.FirstQueryEvent

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)
local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

/-- The acquired matrix selects the actual first eligible query command.
All input, matrix, target, score and retained-release bounds are derived;
the only path conditions are original solver goodness and driver budgets. -/
theorem first_correct_command
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
      |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget)
    (c : Fin 6) (hqc : q.val = c.val) :
    ∃ k t, t ∈ Ioc (ready : ℝ) ((ready : ℝ) + 1 / 5) ∧
      (((G).native 25 false).search k).event = some (t, command reverse c) ∧
      ∀ m s i, (((G).native 25 false).search m).event = some (s, i) →
        (ready : ℝ) ≤ s → t ≤ s := by
  have hrelease : (ready : ℝ) + (G).pause false ≤ (ready : ℝ) + 1 / 5 := by
    have hp : (G).pause false = (1 / 10 : ℝ) := by
      change (mind noise).pause false = _
      norm_num [mind, base, RationalMind.toInstance]
    rw [hp]; linarith
  apply first_action_after_cut ((G).native 25 false) ready.coe_nonneg hrelease
    (by norm_num [ready])
    (cut_quiet noise hs B hB H reverse q f hf ω hω hx hw) (command reverse c)
  intro t ht hno
  have ht25 : t ≤ 25 := by norm_num [ready] at ht ⊢; linarith [ht.2]
  constructor
  · intro i hi
    rw [action_guard noise hs B hB H reverse q f hf ω]
    by_cases hout : i.val < 6
    · rw [ite_eq_left hout]
      obtain ⟨d, hd⟩ := command_of_output reverse i hout
      have hne : q.val ≠ d.val := by
        intro he
        have hc : c = d := Fin.ext (hqc.symm.trans he)
        exact hi (hd.symm.trans (congrArg (command reverse) hc.symm))
      have hh := wrong_command_score noise hs B hB H reverse q f hf ω hω hx hw
        ⟨ht.1, ht25⟩ hno d hne
      rw [hd] at hh
      exact sub_neg.mpr hh
    · rw [ite_eq_right hout]; norm_num
  · intro he
    subst t
    rw [action_guard noise hs B hB H reverse q f hf ω]
    have hc : (command reverse c).val < 6 := command_range reverse c
    rw [ite_eq_left hc]
    exact sub_nonneg.mpr (correct_command_score noise hs B hB H reverse q f hf ω
      hω hx hw c hqc hno).le
/-- Each insufficient or unshown cue has no query command. The conclusion
concerns every actual native slot, so a late rival is not hidden by timeout. -/
theorem refused_commands
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hx : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc (0 : ℝ) 25, ∀ i j,
      |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget)
    (hq : 6 ≤ q.val) :
    ∀ k t i, (((G).native 25 false).search k).event = some (t, i) →
      t ∉ Icc (ready : ℝ) 25 := by
  intro k t i he ht
  let S := (G).native 25 false
  have hquiet := cut_quiet noise hs B hB H reverse q f hf ω hω hx hw
  have ht' : (ready : ℝ) < t := lt_of_le_of_ne ht.1 (by
    intro heq
    have hg := ((S.search k).attained _ _ he).2.2
    rw [ ← heq] at hg
    exact (not_lt_of_ge hg) (hquiet i))
  obtain ⟨j, u, b, hu, hj, hfirst⟩ := first_query_event S (by norm_num [ready]) hquiet he ht'
  have hg := ((S.search j).attained _ _ hj).2.2
  rw [action_guard noise hs B hB H reverse q f hf ω] at hg
  by_cases hb : b.val < 6
  · rw [ite_eq_left hb] at hg
    obtain ⟨c, hc⟩ := command_of_output reverse b hb
    have hh := wrong_command_score noise hs B hB H reverse q f hf ω hω hx hw
      ⟨hu.1.le, hu.2.trans ht.2⟩ hfirst c (by omega)
    rw [hc] at hh
    exact (not_lt_of_ge (sub_nonneg.mp hg)) hh
  · rw [ite_eq_right hb] at hg
    norm_num at hg

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
