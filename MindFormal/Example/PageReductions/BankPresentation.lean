import MindFormal.Example.PageReductions.BankWorld
import MindFormal.Example.PageReductions.BankClocks
set_option linter.style.header false

/-! Presentation agreement is used only as a failure set. No measurability
or time regularity of these all-time agreement events is asserted. -/
namespace MindFormal.PageReductions.Bank.InWorld
noncomputable section
open PageBank hiding parameters experiment experimentWorld
open Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (s : ℝ) (hs : 0 < s)
  (G : EquationGround Ω (Flat.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0) (W : ConstructedWorld (Flat.mind (parameters s hs)) G)

local notation "bank" => experimentWorld P s hs G hG H W

/-- The exact routing specification, evaluated on the same run's native record.
This abbreviation adds no world, record, or instrument interface. -/
def presented (B : ℝ≥0) (ω : Ω) (t : ℝ) : Fin 3 → ℝ :=
  menu (mode P (labels (actionPast t
    ((((bank).supportHistory ω).toFinite B).coupledHistory false).val)))

/-- All-time agreement on the complete stopped header interval. -/
def headerAgreement : Set Ω := {ω | ∀ t ∈ Ioc 0 (headerClock P s hs G hG H W ω : ℝ),
  ((bank).supportHistory ω).input t =
    presented P s hs G hG H W (headerClock P s hs G hG H W ω) ω t}

/-- All-time agreement on the complete gate block, including its release. -/
def blockAgreement (j : ℕ) : Set Ω := {ω |
  ∀ t ∈ Ioc (blockClock P s hs G hG H W j ω : ℝ)
    (blockClock P s hs G hG H W (j + 1) ω : ℝ),
  ((bank).supportHistory ω).input t =
    presented P s hs G hG H W (blockClock P s hs G hG H W (j + 1) ω) ω t}

/-- Up to the capped first hit the same record always routes the header,
whether its first slot is occupied or absent. -/
theorem presented_header (ω : Ω) {t : ℝ}
    (ht : t ≤ (headerClock P s hs G hG H W ω : ℝ)) :
    presented P s hs G hG H W (headerClock P s hs G hG H W ω) ω t =
      PageDelivery.header := by
  let τ := headerClock P s hs G hG H W ω
  let S := ((bank).supportHistory ω).native τ false
  let h := ((((bank).supportHistory ω).toFinite τ).coupledHistory false).val
  change menu (mode P (labels (actionPast t h))) = _
  have hh := (bank).support_record_eq τ false 0 ω
  cases he : (S.search 0).event with
  | none =>
    apply header_absent
    rw [he] at hh
    change h.val 0 = emptyActionSlot (Fin 3) at hh
    rw [hh]
    rfl
  | some p =>
    have ha := (S.search 0).attained p.1 p.2 he
    have hp0 : 0 ≤ p.1 := by simpa only [S.initial_release] using ha.1
    have hc := headerClock_hit P s hs G hG H W τ ω he
      (ha.2.1.trans (headerClock_le P s hs G hG H W ω))
    have hc' : (τ : ℝ) = p.1 := by
      simpa only [Real.coe_toNNReal _ hp0] using
        congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hc
    apply header_before
    rw [he] at hh
    change h.val 0 = (p.1, Sum.inl p.2) at hh
    rw [hh]
    exact ht.trans hc'.le

/-- Header agreement supplies precisely the pathwise header input premise. -/
theorem header_input {ω : Ω} (hI : ω ∈ headerAgreement P s hs G hG H W) :
    ∀ t ∈ Ioc 0 (headerClock P s hs G hG H W ω : ℝ),
      ((bank).supportHistory ω).input t = PageDelivery.header := by
  intro t ht
  exact (hI t ht).trans (presented_header P s hs G hG H W ω ht.2)

end
end MindFormal.PageReductions.Bank.InWorld
