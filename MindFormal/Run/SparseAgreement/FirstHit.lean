import MindFormal.Run.SparseAgreement.WholeRun
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! First native transfer includes every settled prefix inside a block.
An arrival followed by a same-block reversal is still a first hit. -/

namespace MindFormal.SparseAgreement
noncomputable section
open GroupsWorld MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N n : Bool → ℕ}
  {V Λ : Bool → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {r : ObservedContinuation μ ℱ Bool N n V Λ J}

def nativeFirstSurvivors (P : NativeTradeProtocol r) (m : ℕ) : Set Ω :=
  {ω | (P.initial ω).owner ≠ true ∧ ∀ k < m,
    ∀ before after : List (TradeTicket N), P.book k ω = before ++ after →
      (TradeTicket.run r (P.cut (k + 1) ω) ω before (P.state k ω)).owner ≠ true}

omit [IsProbabilityMeasure μ] in
theorem nativeFirstSurvivors_antitone (P : NativeTradeProtocol r) :
    Antitone (nativeFirstSurvivors P) := by
  intro m n hmn ω hω
  exact ⟨hω.1, fun k hk ↦ hω.2 k (hk.trans_le hmn)⟩

omit [IsProbabilityMeasure μ] in
theorem nativeFirstSurvivors_subset (P : NativeTradeProtocol r) (m : ℕ) :
    nativeFirstSurvivors P m ⊆ firstSurvivors P.owner true m := by
  intro ω hω k hk
  cases k with
  | zero => exact hω.1
  | succ k =>
    exact hω.2 k (by omega) (P.book k ω) [] (by simp)

omit [IsProbabilityMeasure μ] in
theorem nativeFirstSurvivors_zero (P : NativeTradeProtocol r)
    (hi : ∀ ω, (P.initial ω).owner = false) : nativeFirstSurvivors P 0 = univ := by
  ext ω
  simp [nativeFirstSurvivors, hi]

variable {X Mark : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
  [StandardBorelSpace Mark] [Nonempty Mark]

theorem native_first_survival_bound {P : NativeTradeProtocol r} {p : ℕ → ℝ}
    (C : WholeOpportunities (X := X) (Mark := Mark) P p)
    (hwhole : μ (⋃ m, C.failed m) = 0) (m : ℕ) :
    μ.real (nativeFirstSurvivors P m) ≤ survivalProduct p m :=
  (measureReal_mono (nativeFirstSurvivors_subset P m)).trans (C.first_survival_bound hwhole m)

end
end MindFormal.SparseAgreement
