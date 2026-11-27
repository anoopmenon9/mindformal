import MindFormal.Example.GroupsTrade.Native
import MindFormal.Run.GroupsWorld.OfferConditional
import MindFormal.Run.GroupsWorld.TargetOwner
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! The one-good ledger uses the actual two native assent marks. There is
one directed offer, at price one quarter and with one unit of buyer funding.
An assent by a nonowner remains in the native record and cannot sell the good.
The initial target arm has no reverse offer. -/

namespace MindFormal.GroupsTrade
noncomputable section
open GroupsWorld Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

def transferred (initialTarget : Bool) (h : Histories) : Prop :=
  initialTarget = false ∧ assent h false ∧ assent h true

def ledgerOwner (initialTarget : Bool) (h : Histories) : Bool :=
  if initialTarget then true else if transferred initialTarget h then true else false

def ledgerCash (initialTarget : Bool) (h : Histories) (a : Bool) : ℝ :=
  (if a then 1 else 0) + if transferred initialTarget h then
    (if a then -(1/4) else 1/4) else 0

theorem ledger_feasible (initialTarget : Bool) (h : Histories) :
    0 ≤ ledgerCash initialTarget h false ∧
    0 ≤ ledgerCash initialTarget h true ∧
    ledgerCash initialTarget h false + ledgerCash initialTarget h true = 1 := by
  by_cases ht : transferred initialTarget h <;> norm_num [ledgerCash, ht]

theorem no_reverse_offer (h : Histories) : ledgerOwner true h = true := rfl

theorem measurable_ledgerOwner (initialTarget : Bool) : Measurable (ledgerOwner initialTarget) := by
  have hm : MeasurableSet {h : Histories | transferred initialTarget h} :=
    (MeasurableSet.const _).inter ((measurable_assent false).inter (measurable_assent true))
  cases initialTarget
  · change Measurable (fun h ↦ if transferred false h then true else false)
    exact Measurable.ite hm measurable_const measurable_const
  · exact measurable_const

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ContractPresentation.Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {initialTarget : Bool}

def actualHistories (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (H : ℝ≥0) (ω : Ω) : Histories := fun a ↦ (r.records H ω a false).val

theorem measurable_actualHistories
    (r : Continuation (hB := hB) (initialTarget := initialTarget)) (H : ℝ≥0) :
    Measurable (actualHistories r H) := by
  apply Measurable.of_eval
  intro a
  have hm : Measurable (fun h : GroupClockHistories Bool (fun _ ↦ 12) ↦
      (h a false).val) := measurable_subtype_coe.comp
        ((measurable_pi_apply false).comp (measurable_pi_apply a))
  exact hm.comp ((r.measurable_records H).mono (ℱ.le H) le_rfl)

theorem actual_assents (r : Continuation (hB := hB) (initialTarget := initialTarget)) :
    ∀ᵐ ω ∂μ, ∀ a, assent (actualHistories r endpoint ω) a := by
  filter_upwards [actual_two_clocks r] with ω hω a
  exact congrArg Prod.snd (hω a false).1

theorem native_execution (r : Continuation (hB := hB) (initialTarget := false)) :
    ∀ᵐ ω ∂μ, transferred false (actualHistories r endpoint ω) ∧
      ledgerOwner false (actualHistories r endpoint ω) = true ∧
      ledgerCash false (actualHistories r endpoint ω) false = 1/4 ∧
      ledgerCash false (actualHistories r endpoint ω) true = 3/4 := by
  filter_upwards [actual_assents r] with ω hω
  have ht : transferred false (actualHistories r endpoint ω) := ⟨rfl, hω false, hω true⟩
  exact ⟨ht, by simp [ledgerOwner, ht], by simp [ledgerCash, ht], by norm_num [ledgerCash, ht]⟩

theorem actual_owner (r : Continuation (hB := hB) (initialTarget := initialTarget)) :
    ∀ᵐ ω ∂μ, ledgerOwner initialTarget (actualHistories r endpoint ω) = true := by
  cases initialTarget
  · exact (native_execution r).mono (fun _ h ↦ h.2.1)
  · exact .of_forall fun _ ↦ rfl

theorem past_assents (r : Continuation (hB := hB) (initialTarget := initialTarget))
    (ω : Ω) (hi : ∀ a, r.path a 0 ω = (prepared a).val)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ a, assent (fun a ↦ actionPast t (actualHistories r endpoint ω a)) a := by
  intro a
  have he := opening_record r endpoint ω a false (hi a)
  dsimp only [assent, actionPast, actualHistories]
  rw [he]
  simp only [show (0 : ℝ) < t from ht, ite_true]

theorem actual_returns (r : Continuation (hB := hB) (initialTarget := initialTarget)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, 0 < t → t ≤ endpoint → ∀ a,
      r.rawInput t ω a 2 = 1/4 ∧
      r.rawInput t ω a 10 =
        (if initialTarget = false then if a then 2/5 else 1/4 else 0) ∧
      r.rawInput t ω a 11 = 1/1000 := by
  filter_upwards [r.initial] with ω hi t ht hte a
  have hs := past_assents r ω hi ht
  rw [r.rawInput_horizon hte ω]
  change packet initialTarget (fun a ↦ actionPast t (actualHistories r endpoint ω a)) a 2 = _ ∧
    packet initialTarget (fun a ↦ actionPast t (actualHistories r endpoint ω a)) a 10 = _ ∧
    packet initialTarget (fun a ↦ actionPast t (actualHistories r endpoint ω a)) a 11 = _
  simp [packet, hs]

theorem actual_owner_error_zero
    (r : Continuation (hB := hB) (initialTarget := initialTarget)) :
    μ.real {ω | ledgerOwner initialTarget (actualHistories r endpoint ω) ≠ true} = 0 := by
  rw [Measure.real, (ae_iff.mp (actual_owner r))]
  rfl

end
end MindFormal.GroupsTrade
