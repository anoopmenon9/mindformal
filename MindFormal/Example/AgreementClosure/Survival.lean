import MindFormal.Example.AgreementClosure.Native
import MindFormal.Tools.SparseAgreement.Population
set_option linter.style.header false
set_option maxSynthPendingDepth 8

/-! The encounter law is the actual native FIRST-transfer law, including
every intermediate ledger prefix, on one compatible complete continuation. -/

namespace MindFormal.AgreementClosure.RareNative
noncomputable section
open GroupsWorld GroupsTrade SparseAgreement Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {j : ContractPresentation.Coord}

theorem native_survivors_iff (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (ω : Ω) (hi : ∀ a, r.path a 0 ω = (prepared a).val) (m : ℕ) :
    ω ∈ nativeFirstSurvivors (protocol r L) m ↔ ω ∈ noMeeting B j m := by
  constructor
  · intro hs
    have hn := nativeFirstSurvivors_subset (protocol r L) m hs m le_rfl
    by_contra hm
    change ((protocol r L).state m ω).owner ≠ true at hn
    rw [state_formula r L ω hi m, ite_eq_right hm] at hn
    exact hn rfl
  · intro hm
    refine ⟨by change false ≠ true; decide, ?_⟩
    intro k hk before after hb
    have hcoin := hm k hk
    have hempty : (protocol r L).book k ω = [] := by simp [protocol, hcoin]
    have he : before = [] := by
      have hl := congrArg List.length (hb.symm.trans hempty)
      have hz : before.length = 0 := by simp only [List.length_append, List.length_nil] at hl; omega
      exact List.length_eq_zero_iff.mp hz
    subst before
    change ((protocol r L).state k ω).owner ≠ true
    rw [state_formula r L ω hi k,
      ite_eq_left (noMeeting_antitone j (Nat.le_of_lt hk) hm)]
    decide

theorem native_survivors_ae (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (m : ℕ) : nativeFirstSurvivors (protocol r L) m =ᵐ[μ] noMeeting B j m := by
  filter_upwards [r.initial] with ω hi
  exact propext (native_survivors_iff r L ω hi m)

theorem native_survivors_nullMeasurable
    (r : Continuation (hB := hB) (j := j)) (L : r.Regulator) (m : ℕ) :
    NullMeasurableSet (nativeFirstSurvivors (protocol r L) m) μ :=
  (noMeeting_measurable hB j m).nullMeasurableSet.congr (native_survivors_ae r L m).symm

theorem native_survival_mass (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (m : ℕ) :
    μ.real (nativeFirstSurvivors (protocol r L) m) = (m + 2 : ℝ) / (2 * (m + 1)) :=
  (congrArg ENNReal.toReal (measure_congr (native_survivors_ae r L m))).trans
    (noMeeting_mass hB j m)

theorem native_survivors_measurable
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (r : Continuation (hB := hB) (j := j)) (L : r.Regulator) (m : ℕ) :
    MeasurableSet (nativeFirstSurvivors (protocol r L) m) := by
  have : μ.IsComplete := ⟨fun s hs ↦ (ℱ.le 0) s (hnull s hs)⟩
  exact (native_survivors_nullMeasurable r L m).measurable_of_complete

theorem native_owner_measurable
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (r : Continuation (hB := hB) (j := j)) (L : r.Regulator) (m : ℕ) :
    Measurable ((protocol r L).owner m) := by
  have : μ.IsComplete := ⟨fun s hs ↦ (ℱ.le 0) s (hnull s hs)⟩
  have hf : Measurable (fun ω ↦ if ω ∈ noMeeting B j m then false else true) :=
    Measurable.ite (noMeeting_measurable hB j m) measurable_const measurable_const
  apply hf.congr_ae (μ := μ)
  filter_upwards [r.initial] with ω hi
  change _ = ((protocol r L).state m ω).owner
  rw [state_formula r L ω hi m]
  by_cases hm : ω ∈ noMeeting B j m <;> simp [hm, initialHolding, paidHolding]

theorem native_never_mass (r : Continuation (hB := hB) (j := j)) (L : r.Regulator) :
    μ.real (⋂ m, nativeFirstSurvivors (protocol r L) m) = 1/2 := by
  have he : (⋂ m, nativeFirstSurvivors (protocol r L) m) =ᵐ[μ] ⋂ m, noMeeting B j m := by
    filter_upwards [r.initial] with ω hi
    apply propext
    simp only [mem_iInter]
    exact forall_congr' (fun m ↦ native_survivors_iff r L ω hi m)
  exact (congrArg ENNReal.toReal (measure_congr he)).trans (neverMeeting_mass hB j)

theorem native_population_hazard (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (m : ℕ) :
    populationHazard μ (nativeFirstSurvivors (protocol r L)) m = rareHazard m := by
  have he : nativeFirstSurvivors (protocol r L) m \
        nativeFirstSurvivors (protocol r L) (m + 1) =ᵐ[μ]
      noMeeting B j m ∩ meeting B j m := by
    filter_upwards [r.initial] with ω hi
    apply propext
    simp only [Set.mem_sdiff, Set.mem_inter_iff, native_survivors_iff r L ω hi,
      noMeeting_step]
    tauto
  have hm : μ.real (nativeFirstSurvivors (protocol r L) m) = μ.real (noMeeting B j m) :=
    congrArg ENNReal.toReal (measure_congr (native_survivors_ae r L m))
  have hp : μ.real (noMeeting B j m) ≠ 0 := by rw [noMeeting_mass hB j m]; positivity
  have heReal : μ.real (nativeFirstSurvivors (protocol r L) m \
        nativeFirstSurvivors (protocol r L) (m + 1)) =
      μ.real (noMeeting B j m ∩ meeting B j m) :=
    congrArg ENNReal.toReal (measure_congr he)
  rw [populationHazard, heReal,
    meeting_on_history hB j m (noMeeting_known hB j m), hm]
  exact mul_div_cancel_left₀ _ hp

theorem retain (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (ω : Ω) {i k : ℕ} (hik : i ≤ k) (hi : (protocol r L).owner i ω = true) :
    (protocol r L).owner k ω = true := by
  induction k, hik using Nat.le_induction with
  | base => exact hi
  | succ k hik ih => exact TradeTicket.run_target L.observed _ ω _ _ (no_reverse r L k ω) ih

theorem past_assents (r : Continuation (hB := hB) (j := j)) (L : r.Regulator)
    (ω : Ω) (hi : ∀ a, r.path a 0 ω = (prepared a).val)
    (t : ℝ≥0) (ht : 0 < t) (a : Bool) :
    GroupsTrade.assent (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) a := by
  obtain ⟨s, hs, he⟩ := (opening_margin r L ⌈t⌉₊ ω a (hi a)).native_mark L.observed
  have hs0 : s = 0 := le_antisymm hs.2 hs.1
  subst s
  change (r.records ⌈t⌉₊ ω a false).val.val 0 = (0, Sum.inl 0) at he
  change ((actionPast t (r.records ⌈t⌉₊ ω a false).val).val 0).2 = Sum.inl 0
  simp only [actionPast, he, show (0 : ℝ) < t from ht, ite_true]

theorem actual_returns (r : Continuation (hB := hB) (j := j)) (L : r.Regulator) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, 0 < t → ∀ a,
      r.rawInput t ω a 2 = 1/4 ∧
      r.rawInput t ω a 10 = (if metBefore B j t ω then if a then 2/5 else 1/4 else 0) ∧
      r.rawInput t ω a 11 = 1/1000 := by
  filter_upwards [r.initial] with ω hi t ht a
  have ha := past_assents r L ω hi t ht
  rw [r.rawInput_horizon (Nat.le_ceil t) ω]
  change (if metBefore B j t ω then GroupsTrade.packet false
        (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) else GroupsTrade.packet true
        (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val)) a 2 = _ ∧
    (if metBefore B j t ω then GroupsTrade.packet false
        (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) else GroupsTrade.packet true
        (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val)) a 10 = _ ∧
    (if metBefore B j t ω then GroupsTrade.packet false
        (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val) else GroupsTrade.packet true
        (fun a ↦ actionPast t (r.records ⌈t⌉₊ ω a false).val)) a 11 = _
  by_cases hm : metBefore B j t ω <;> simp [hm, GroupsTrade.packet, ha]

end
end MindFormal.AgreementClosure.RareNative
