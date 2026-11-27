import MindFormal.Example.GroupsTrade.Certificates
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! Repeated affordable labels with an actual native rival at the specified
assent position. The same full noisy minds continue at every finite horizon. -/

namespace MindFormal.RefusalRoutes.Counterfamily
noncomputable section
open GroupsWorld GroupsTrade MeasureTheory ProbabilityTheory Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

def offered (initial : Bool) (k : ℕ) : TradeTicket (fun _ : Bool ↦ 12) :=
  ⟨initial, 1/4, k + 1, true, fun _ ↦ 0, fun _ ↦ 1⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

def protocol (r : GroupsTrade.Continuation (hB := hB) (initialTarget := true))
    (L : r.Regulator) (initial : Bool) : NativeTradeProtocol L.observed where
  cut k _ := k
  cut_measurable _ := measurable_const
  cut_stopping _ := isStoppingTime_const _ _
  cut_monotone _ := by
    intro i j hij
    change (i : ℝ≥0) ≤ j
    exact_mod_cast hij
  book k _ := [offered initial k]
  chronological _ _ := by simp
  ticket_window k ω o ho := by
    have ho' : o = offered initial k := List.mem_singleton.mp ho
    subst o
    exact ⟨by simp [offered], by simp [offered]⟩
  initial _ := ⟨initial, fun _ ↦ 1⟩
  funded _ _ := zero_le_one

theorem rejected (r : GroupsTrade.Continuation (hB := hB) (initialTarget := true))
    (L : r.Regulator) (initial : Bool) (k : ℕ) (ω : Ω)
    (hi : ∀ a, r.path a 0 ω = (prepared a).val) :
    ¬ (offered initial k).Assents L.observed (k + 1) ω := by
  apply TradeTicket.ReverseBarrier.not_assents L.observed (k + 1) ω
  exact ⟨false, Or.inr ⟨0, 0, 0, by norm_num [offered],
    GroupsTrade.opening_margin r L (k + 1) ω false (hi false)⟩⟩

theorem state_unchanged (r : GroupsTrade.Continuation (hB := hB) (initialTarget := true))
    (L : r.Regulator) (initial : Bool) (ω : Ω)
    (hi : ∀ a, r.path a 0 ω = (prepared a).val) (m : ℕ) :
    (protocol r L initial).state m ω = ⟨initial, fun _ ↦ 1⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (offered initial m).settle L.observed ((m + 1 : ℕ) : ℝ≥0) ω
      ((protocol r L initial).state m ω) = _
    have hn : ¬ (offered initial m).Legal L.observed ((m + 1 : ℕ) : ℝ≥0) ω
        ((protocol r L initial).state m ω) :=
      fun h ↦ rejected r L initial m ω hi (by simpa only [Nat.cast_add, Nat.cast_one]
        using h.2.2.2.2)
    rw [TradeTicket.settle, ite_eq_right hn, ih]

theorem all_horizons (r : GroupsTrade.Continuation (hB := hB) (initialTarget := true))
    (L : r.Regulator) :
    ∀ᵐ ω ∂μ, ∀ initial m,
      (protocol r L initial).owner m ω = initial ∧
      (protocol r L initial).book m ω = [offered initial m] ∧
      (offered initial m).price ≤ ((protocol r L initial).state m ω).cash (!initial) ∧
      ¬ (offered initial m).Assents L.observed (m + 1) ω := by
  filter_upwards [r.initial] with ω hi initial m
  have hs := state_unchanged r L initial ω hi m
  refine ⟨congrArg GoodHolding.owner hs, rfl, ?_, rejected r L initial m ω hi⟩
  rw [hs]
  norm_num [offered]

/-- Ordinary exposure and act costs continue; failed trades emit no
ownership/payment delivery. This holds at every positive physical time. -/
theorem ongoing_returns
    (r : GroupsTrade.Continuation (hB := hB) (initialTarget := true)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, 0 < t → ∀ a,
      r.rawInput t ω a 2 = 1/4 ∧ r.rawInput t ω a 10 = 0 ∧
        r.rawInput t ω a 11 = 1/1000 := by
  filter_upwards [r.initial] with ω hi t ht a
  rw [r.rawInput_horizon (Nat.le_ceil t) ω]
  have ha : GroupsTrade.assent
      (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) a := by
    have he := GroupsTrade.opening_record r ⌈t⌉₊ ω a false (hi a)
    change ((actionPast t (r.records ⌈t⌉₊ ω a false).val).val 0).2 = Sum.inl 0
    simp only [actionPast, he, show (0 : ℝ) < t from ht, ite_true]
  change GroupsTrade.packet true
      (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) a 2 = _ ∧
    GroupsTrade.packet true
      (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) a 10 = _ ∧
    GroupsTrade.packet true
      (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) a 11 = _
  simp [GroupsTrade.packet, ha]

theorem exists_native [ℱ.IsRightContinuous]
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : GroupsTrade.Continuation (hB := hB) (initialTarget := true)) (L : r.Regulator),
      Nonempty (∀ a, HSInstanceAdmission ((GroupsTrade.nativeExperiment r L).observed.member a)) ∧
      (∀ᵐ ω ∂μ, ∀ initial m, (protocol r L initial).owner m ω = initial ∧
        (protocol r L initial).book m ω = [offered initial m] ∧
        (offered initial m).price ≤ ((protocol r L initial).state m ω).cash (!initial) ∧
        ¬ (offered initial m).Assents L.observed (m + 1) ω) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, 0 < t → ∀ a,
        r.rawInput t ω a 2 = 1/4 ∧ r.rawInput t ω a 10 = 0 ∧
          r.rawInput t ω a 11 = 1/1000) := by
  obtain ⟨r⟩ := PrimitiveGroup.exists_native_continuation
    (GroupsTrade.group (μ := μ) (ℱ := ℱ) true) hB hnull
  obtain ⟨L⟩ := r.exists_regulator hnull
  exact ⟨r, L, ⟨(GroupsTrade.nativeExperiment r L).admitted⟩, all_horizons r L,
    ongoing_returns r⟩

end
end MindFormal.RefusalRoutes.Counterfamily
