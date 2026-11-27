import MindFormal.Example.PageBank
import MindFormal.Example.PageBankRouting
import MindFormal.Run.SupportRecords
set_option linter.style.header false

/-! The actual own-run input is the finite routing read of its native record. -/
namespace MindFormal.PageBank
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- Before the first received act, strict-past routing presents the header,
including at that act's exact time. -/
theorem header_before {M n : ℕ} (P : Program M n)
    (h : FiniteActionHistory (Fin 3)) (t : ℝ) (ht : t ≤ (h.val 0).1) :
    menu (mode P (labels (actionPast t h))) = PageDelivery.header := by
  simp [mode, labels, actionPast, not_lt_of_ge ht, emptyActionSlot, menu]

/-- An absent first slot also presents the header at every read time. -/
theorem header_absent {M n : ℕ} (P : Program M n)
    (h : FiniteActionHistory (Fin 3)) (t : ℝ) (hh : (h.val 0).2 = Sum.inr ()) :
    menu (mode P (labels (actionPast t h))) = PageDelivery.header := by
  by_cases ht : (h.val 0).1 < t
  · simp [mode, labels, actionPast, ht, hh, menu]
  · exact header_before P h t (le_of_not_gt ht)

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (ω : Ω)

local notation "bank" => experiment P s hs G hG H
local notation "run" => StateExperiment.supportHistory (experiment P s hs G hG H) ω

/-- On the solver's own full-measure set, the input is the strict-past read
of the original native action history at any larger finite deadline. -/
theorem input_from_record
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (B : ℝ)) :
    (run).input t = menu (mode P (labels (actionPast t
      (((run).toFinite B).coupledHistory false).val))) := by
  have he : (run).input t = strictPastInput (bank).world.world t
      (((run).toFinite B).coupledHistory false).val ω :=
    PageFamily.input_from_native_history (parameters s hs) G hG H _ ω hω B t ht
  rw [he]
  change menu ((Fintype.equivFin (Mode n)).symm
    (Fintype.equivFin (Mode n) (mode P (labels
      (actionPast t (((run).toFinite B).coupledHistory false).val))))) = _
  rw [Equiv.symm_apply_apply]

/-- The first native search's reported time is still header time, by strict
past. The event equation is used only to analyze that original search. -/
theorem input_before_first
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) {τ t : ℝ} {i : Fin 3}
    (he : (((run).native B false).search 0).event = some (τ, i))
    (ht : t ∈ Icc 0 (B : ℝ)) (htτ : t ≤ τ) :
    (run).input t = PageDelivery.header := by
  rw [input_from_record P s hs G hG H ω hω B t ht]
  apply header_before
  have hh := (bank).support_record_eq B false 0 ω
  rw [he] at hh
  change (((run).toFinite B).coupledHistory false).val.val 0 = (τ, Sum.inl i) at hh
  rw [hh]
  exact htτ

/-- If the first native search defers through the deadline, the same
original action history presents the header throughout that deadline. -/
theorem input_without_first
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) (he : (((run).native B false).search 0).event = none)
    (t : ℝ) (ht : t ∈ Icc 0 (B : ℝ)) :
    (run).input t = PageDelivery.header := by
  rw [input_from_record P s hs G hG H ω hω B t ht]
  apply header_absent
  have hh := (bank).support_record_eq B false 0 ω
  rw [he] at hh
  change (((run).toFinite B).coupledHistory false).val.val 0 = emptyActionSlot (Fin 3) at hh
  rw [hh]
  rfl

/-- The routing of the actual record throughout the next block is derived
from earlier native acts and the native pause, for every world. Strict past retains the gate at
  the next act instant. -/
theorem routing_on_gate
    (W : ConstructedWorld (PageFamily.mind (parameters s hs)) G)
    (B : ℝ≥0) {τ : ℝ} (_hτ : 0 ≤ τ) (c : Fin n → Fin 3) (j : Fin n)
    (_hB : τ + (j.val + 1 : ℝ) * (1 / 5) ≤ B)
    (hheader : ((((experimentWorld P s hs G hG H W).supportHistory ω).native B false).search
      0).event = some (τ, 2))
    (hprev : ∀ k : Fin n, k.val < j.val →
      ((((experimentWorld P s hs G hG H W).supportHistory ω).native B false).search (k.val +
        1)).event =
        some (τ + (k.val + 1 : ℝ) * (1 / 5), c k)) :
    ∀ r ∈ Ioc (τ + (j.val : ℝ) * (1 / 5))
      (τ + (j.val : ℝ) * (1 / 5) + 1 / 5),
      menu (mode P (labels (actionPast r
        (((((experimentWorld P s hs G hG H W).supportHistory ω).toFinite B).coupledHistory
          false).val)))) = PageDelivery.gateInput (inputScale j)
        (copiedMarks P c j (P.gates j).1) (copiedMarks P c j (P.gates j).2.1) := by
  let S := ((experimentWorld P s hs G hG H W).supportHistory ω).native B false
  let h := ((((experimentWorld P s hs G hG H W).supportHistory ω).toFinite B).coupledHistory
    false).val
  have hslot k {t : ℝ} {i : Fin 3} (he : (S.search k).event = some (t, i)) :
      h.val k = (t, Sum.inl i) := by
    have hh := (experimentWorld P s hs G hG H W).support_record_eq B false k ω
    rw [he] at hh
    exact hh
  have hcur : ∃ i, (S.search j.val).event = some (τ + (j.val : ℝ) * (1 / 5), i) := by
    by_cases hj : j.val = 0
    · refine ⟨2, ?_⟩
      rw [hj]
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hheader
    · let k : Fin n := ⟨j.val - 1, by omega⟩
      have hk : k.val + 1 = j.val := by dsimp [k]; omega
      refine ⟨c k, ?_⟩
      have hh := hprev k (by dsimp [k]; omega)
      have hk' : (k.val : ℝ) + 1 = j.val := by exact_mod_cast hk
      rw [hk, hk'] at hh
      exact hh
  obtain ⟨i₀, hcur⟩ := hcur
  intro r hr
  change menu (mode P (labels (actionPast r h))) = _
  rw [mode_at P (labels (actionPast r h)) c j 2]
  · rfl
  · have ht : τ < r := by nlinarith [show (0 : ℝ) ≤ j.val from Nat.cast_nonneg _, hr.1]
    simp [labels, actionPast, hslot 0 hheader, ht]
  · intro k hk
    have hkt : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hk
    have ht : τ + (k.val + 1 : ℝ) * (1 / 5) < r := by linarith [hr.1]
    simp only [labels, Fin.val_succ, actionPast, hslot (k.val + 1) (hprev k hk),
      ite_eq_left ht]
  · cases he : (S.search (j.val + 1)).event with
    | none =>
      have hh := (experimentWorld P s hs G hG H W).support_record_eq B false (j.val + 1) ω
      rw [he] at hh
      change h.val (j.val + 1) = emptyActionSlot (Fin 3) at hh
      simp [labels, actionPast, hh, emptyActionSlot]
    | some p =>
      have ht := ((S.search (j.val + 1)).attained p.1 p.2 he).1
      rw [S.next_release j.val _ i₀ hcur] at ht
      change τ + (j.val : ℝ) * (1 / 5) + 1 / 5 ≤ p.1 at ht
      have hnot : ¬ p.1 < r := not_lt.mpr (hr.2.trans ht)
      simp [labels, actionPast, hslot (j.val + 1) he, hnot, emptyActionSlot]

/-- The exact input throughout the next block is derived from earlier native
acts and the native pause. Strict past retains the gate at the next act instant. -/
theorem input_on_gate
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (B : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) (c : Fin n → Fin 3) (j : Fin n)
    (hB : τ + (j.val + 1 : ℝ) * (1 / 5) ≤ B)
    (hheader : (((run).native B false).search 0).event = some (τ, 2))
    (hprev : ∀ k : Fin n, k.val < j.val →
      (((run).native B false).search (k.val + 1)).event =
        some (τ + (k.val + 1 : ℝ) * (1 / 5), c k)) :
    ∀ r ∈ Ioc (τ + (j.val : ℝ) * (1 / 5))
      (τ + (j.val : ℝ) * (1 / 5) + 1 / 5),
      (run).input r = PageDelivery.gateInput (inputScale j)
        (copiedMarks P c j (P.gates j).1) (copiedMarks P c j (P.gates j).2.1) := by
  intro r hr
  have hr0 : 0 ≤ r := by nlinarith [show (0 : ℝ) ≤ j.val from Nat.cast_nonneg _, hr.1]
  have hrB : r ≤ B := by linarith [hr.2]
  rw [input_from_record P s hs G hG H ω hω B r ⟨hr0, hrB⟩]
  exact routing_on_gate P s hs G hG H ω (bank).world B hτ c j hB hheader hprev r hr

end
end MindFormal.PageBank
