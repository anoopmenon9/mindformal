import MindFormal.Chapters.Ch02.MatchedSaving.ReferenceFamily
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The complete M1--M5 reference conclusion. Every item is a conclusion:
no first-event law or population comparison is a field of the input family.
The separate M8--M10 live transfer is not asserted by this calculation. -/
structure ReferenceConclusion (F : ReferenceFamily Ω N) (μ : Measure Ω) : Prop where
  complete_pool : ∀ ω,
    F.sigma ω + ∑ i, F.zL ω i = (F.parameters ω).PL ∧
    F.sigma ω + ∑ i, F.zH ω i = (F.parameters ω).PH
  price_account : ∀ ω, (F.parameters ω).PH - (F.parameters ω).PL =
    F.calcH ω - F.calcL ω - (F.jacketH ω - F.jacketL ω)
  transformed_targets : ∀ ω,
    normalizedTarget (F.sigma ω) (F.parameters ω).g (F.zL ω) F.go = (F.parameters ω).aGL ∧
    normalizedTarget (F.sigma ω) (F.parameters ω).g (F.zH ω) F.go = (F.parameters ω).aGH ∧
    normalizedTarget (F.sigma ω) (F.parameters ω).g (F.zL ω) F.stay = (F.parameters ω).aNL ∧
    normalizedTarget (F.sigma ω) (F.parameters ω).g (F.zH ω) F.stay = (F.parameters ω).aNH
  positive_targets : ∀ ω, 0 < (F.parameters ω).aGL ∧ 0 < (F.parameters ω).aGH ∧
    0 < (F.parameters ω).aNL ∧ 0 < (F.parameters ω).aNH
  ratios : ∀ ω,
    (F.parameters ω).aGL / (F.parameters ω).aNL = (F.parameters ω).RL ∧
    (F.parameters ω).aGH / (F.parameters ω).aNH = (F.parameters ω).RH
  cutoff_difference : ∀ ω, (F.parameters ω).RL - (F.parameters ω).RH =
    (F.parameters ω).g * ((F.parameters ω).Q - (F.parameters ω).S) *
      ((F.parameters ω).PH - (F.parameters ω).PL) /
      (((F.parameters ω).Q - (F.parameters ω).g * (F.parameters ω).PL) *
        ((F.parameters ω).Q - (F.parameters ω).g * (F.parameters ω).PH))
  cutoff_order : ∀ ω, 0 < (F.parameters ω).RH ∧
    (F.parameters ω).RH < (F.parameters ω).RL ∧ (F.parameters ω).RL < 1
  share_changes : ∀ ω,
    (F.parameters ω).aGL - (F.parameters ω).aGH = (F.parameters ω).S *
      ((F.parameters ω).PH - (F.parameters ω).PL) / ((F.parameters ω).PL * (F.parameters ω).PH) ∧
    (F.parameters ω).aNL - (F.parameters ω).aNH = (F.parameters ω).Q *
      ((F.parameters ω).PH - (F.parameters ω).PL) / ((F.parameters ω).PL * (F.parameters ω).PH)
  reference_equation : ∀ ω, ∀ a ∈
      ({(F.parameters ω).aGL, (F.parameters ω).aGH,
        (F.parameters ω).aNL, (F.parameters ω).aNH} : Set ℝ),
    ReferenceEquation (F.nu ω) a (referenceActivity (F.nu ω) a 0) ∧
      referenceActivity (F.nu ω) a 0 0 = 0
  logarithmic_time : ∀ ω, ∀ h ∈ ({F.hG ω, F.hN ω} : Set ℝ), ∀ a ∈
      ({(F.parameters ω).aGL, (F.parameters ω).aGH,
        (F.parameters ω).aNL, (F.parameters ω).aNH} : Set ℝ),
    extendedPassageTime (F.nu ω) a 0 h =
      if h < a then ↑(Real.log (a / (a - h)) / F.nu ω) else ⊤
  finite_N : ∀ ω,
    (F.hN ω < (F.parameters ω).aNL ∧
      0 < passageTime (F.nu ω) (F.parameters ω).aNL 0 (F.hN ω) ∧
      passageTime (F.nu ω) (F.parameters ω).aNL 0 (F.hN ω) ≤ F.horizon ω) ∧
    (F.hN ω < (F.parameters ω).aNH ∧
      0 < passageTime (F.nu ω) (F.parameters ω).aNH 0 (F.hN ω) ∧
      passageTime (F.nu ω) (F.parameters ω).aNH 0 (F.hN ω) ≤ F.horizon ω)
  low_native : ∀ ω, F.ratio ω ≠ (F.parameters ω).RL →
    (ω ∈ F.lowYes ↔ F.ratio ω < (F.parameters ω).RL)
  high_native : ∀ ω, F.ratio ω ≠ (F.parameters ω).RH →
    (ω ∈ F.highYes ↔ F.ratio ω < (F.parameters ω).RH)
  low_tie : ∀ ω, F.ratio ω = (F.parameters ω).RL →
    (F.searchL ω).event = some
      (passageTime (F.nu ω) (F.parameters ω).aNL 0 (F.hN ω), min F.go F.stay)
  high_tie : ∀ ω, F.ratio ω = (F.parameters ω).RH →
    (F.searchH ω).event = some
      (passageTime (F.nu ω) (F.parameters ω).aNH 0 (F.hN ω), min F.go F.stay)
  probability_law : μ.real F.lowYes = μ.real {ω | F.ratio ω < (F.parameters ω).RL} ∧
    μ.real F.highYes = μ.real {ω | F.ratio ω < (F.parameters ω).RH}
  population_gap : μ.real F.lowYes - μ.real F.highYes =
    μ.real {ω | (F.parameters ω).RH < F.ratio ω ∧ F.ratio ω < (F.parameters ω).RL}
  positive_mass_iff : μ.real F.highYes < μ.real F.lowYes ↔
    0 < μ.real {ω | (F.parameters ω).RH < F.ratio ω ∧ F.ratio ω < (F.parameters ω).RL}

namespace ReferenceFamily
variable (F : ReferenceFamily Ω N) (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Full reference calculation, including the original first-event rule,
its equality case and a common preparation distribution. -/
theorem conclusion
    (highMeas : MeasurableSet {ω | F.ratio ω < (F.parameters ω).RH})
    (noLowAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RL} = 0)
    (noHighAtom : μ.real {ω | F.ratio ω = (F.parameters ω).RH} = 0) :
    ReferenceConclusion F μ := by
  have hp := F.probability_gap μ highMeas noLowAtom noHighAtom
  refine {
    complete_pool := fun ω ↦ ⟨F.poolL ω, F.poolH ω⟩
    price_account := fun ω ↦ ?_
    transformed_targets := fun ω ↦ ?_
    positive_targets := fun ω ↦ (F.parameters ω).targets_pos
    ratios := fun ω ↦ ⟨(F.parameters ω).ratio_low, (F.parameters ω).ratio_high⟩
    cutoff_difference := fun ω ↦ (F.parameters ω).cutoff_difference
    cutoff_order := fun ω ↦ (F.parameters ω).cutoff_bounds
    share_changes := fun ω ↦ (F.parameters ω).both_share_changes
    reference_equation := fun ω a _ ↦ ⟨referenceActivity_solves _ _ _, referenceActivity_zero _ _ _⟩
    logarithmic_time := fun ω h hh a _ ↦ ?_
    finite_N := fun ω ↦ ?_
    low_native := F.low_off_tie
    high_native := F.high_off_tie
    low_tie := fun ω h ↦ ?_
    high_tie := fun ω h ↦ ?_
    probability_law := ⟨hp.1, hp.2.1⟩
    population_gap := hp.2.2
    positive_mass_iff := ?_ }
  · rw [F.accountH, F.accountL]
    ring
  · have hL : MindFormal.pool (F.sigma ω) (F.zL ω) = (F.parameters ω).PL := F.poolL ω
    have hH : MindFormal.pool (F.sigma ω) (F.zH ω) = (F.parameters ω).PH := F.poolH ω
    simp only [normalizedTarget, hL, hH, F.savingL, F.savingH, F.stayingL, F.stayingH]
    exact ⟨max_eq_left (F.parameters ω).targets_pos.1.le,
      max_eq_left (F.parameters ω).targets_pos.2.1.le,
      max_eq_left (F.parameters ω).targets_pos.2.2.1.le,
      max_eq_left (F.parameters ω).targets_pos.2.2.2.le⟩
  · have hhpos : 0 < h := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rcases hh with rfl | rfl
      · exact F.hG_pos ω
      · exact F.hN_pos ω
    simp only [extendedPassageTime, not_le_of_gt hhpos, ite_false, passageTime, sub_zero]
  · have hL := reachable_of_deadline (F.parameters ω).targets_pos.2.2.1 (F.deadlineL ω)
    have hH := reachable_of_deadline (F.parameters ω).targets_pos.2.2.2 (F.deadlineH ω)
    exact ⟨⟨hL, passageTime_pos (F.nu_pos ω) (F.hN_pos ω) hL,
      (qualification_iff (F.nu_pos ω) (F.hN_pos ω) hL).mp (F.deadlineL ω).le⟩,
      ⟨hH, passageTime_pos (F.nu_pos ω) (F.hN_pos ω) hH,
      (qualification_iff (F.nu_pos ω) (F.hN_pos ω) hH).mp (F.deadlineH ω).le⟩⟩
  · apply native_tie F.go F.stay (F.nu_pos ω) (F.parameters ω).targets_pos.1
      (F.parameters ω).targets_pos.2.2.1 (F.hN_pos ω) (F.deadlineL ω)
      (F.readGL ω) (F.readNL ω) (F.rivalsL ω) (F.searchL ω)
    simpa only [ratio, (F.parameters ω).ratio_low] using h
  · apply native_tie F.go F.stay (F.nu_pos ω) (F.parameters ω).targets_pos.2.1
      (F.parameters ω).targets_pos.2.2.2 (F.hN_pos ω) (F.deadlineH ω)
      (F.readGH ω) (F.readNH ω) (F.rivalsH ω) (F.searchH ω)
    simpa only [ratio, (F.parameters ω).ratio_high] using h
  · rw [← hp.2.2]
    exact sub_pos.symm

end ReferenceFamily
end
end MindFormal.MatchedSaving
