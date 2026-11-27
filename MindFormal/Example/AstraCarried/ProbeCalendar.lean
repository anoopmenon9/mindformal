import MindFormal.Example.AstraCarried.ReferenceWindow

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

/-- A physical probe after a blank preparation prefix. Its boundary
value is zero; the future input is exactly the fixed probe calendar. -/
def Calendar.delayed (D : Calendar N) (c : ℝ) : Calendar N where
  input := fun t ↦ if c < t then D.input (t-c) else 0
  measurable := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (D.measurable.comp (measurable_id.sub measurable_const)) measurable_const
  bound := D.bound
  bounded := fun t ↦ by
    split_ifs
    · exact D.bounded _
    · simp
  nonnegative := fun t i ↦ by
    split_ifs
    · exact D.nonnegative _ i
    · exact le_rfl

theorem Calendar.delayed_before (D : Calendar N) (c : ℝ) {t : ℝ} (ht : t ≤ c) :
    (D.delayed c).input t = 0 := by simp [Calendar.delayed, not_lt.mpr ht]

theorem Calendar.delayed_shift (D : Calendar N) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    ((D.delayed c).shift c).input t = D.input t := by
  simp [Calendar.delayed, Calendar.shift, ht]

/-- A finite physical pulse followed by the declared read input. The
feature map and this calendar are reused unchanged across histories. -/
def Calendar.pulseThen (U V : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i)
    (τ : ℝ) : Calendar N where
  input := fun t ↦ if 0 < t then (if t ≤ τ then U else V) else 0
  measurable := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const) measurable_const
  bound := ‖U‖₊ + ‖V‖₊
  bounded := fun t ↦ by
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg V)
    · exact le_add_of_nonneg_left (norm_nonneg U)
    · change ‖(0 : Fin N → ℝ)‖ ≤ ‖U‖ + ‖V‖
      rw [norm_zero]
      positivity
  nonnegative := fun t i ↦ by
    split_ifs
    · exact hU i
    · exact hV i
    · exact le_rfl

theorem Calendar.pulseThen_during (U V : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i)
    (hV : ∀ i, 0 ≤ V i) (τ : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 τ) :
    (Calendar.pulseThen U V hU hV τ).input t = U := by
  simp [Calendar.pulseThen, ht.1, ht.2]

theorem Calendar.pulseThen_after (U V : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i)
    (hV : ∀ i, 0 ≤ V i) {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : 0 < t) :
    ((Calendar.pulseThen U V hU hV τ).shift τ).input t = V := by
  simp [Calendar.pulseThen, Calendar.shift, show 0 < τ+t by linarith,
    not_le.mpr ht]

/-- Reference paths depend on the physical input almost everywhere on
the tested interval. The point value at a pulse boundary is immaterial. -/
theorem referencePath_input_congr (C D : Calendar N) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0)
    (hCD : EqOn C.input D.input (Ioc 0 (H : ℝ))) :
    referencePath C P z H = referencePath D P z H := by
  have hy := fixed_solution_congr_Ioc (referencePath_solution C P z H) hCD
    (fun _ _ ↦ rfl)
  have hz := referencePath_solution D P z H
  obtain ⟨w, _, hu⟩ := physicalDrift_nonexplosion
    (gainComparison (coefficients N P 1) 0)
    (gainComparison_regular _ (coefficientRegular N P) 0)
    (fun _ ↦ by change (0 : ℝ) ≤ (P.rate : ℝ); exact_mod_cast P.rate_pos.le)
    H.coe_nonneg D.bound.coe_nonneg D.input (fun _ ↦ 0) D.measurable measurable_const
    (fun s _ ↦ D.bounded s) (fun s _ j ↦ D.nonnegative s j)
    (by intro s hs j; simp) z.val z.property 0 rfl (by intro s j l; rfl)
  exact (hu _ hy).trans (hu _ hz).symm

theorem referencePath_delayed (D : Calendar N) (c : ℝ) (P : Parameters)
    (z : PhysicalState N 1 Unit Unit) (H : ℝ≥0) :
    referencePath ((D.delayed c).shift c) P z H = referencePath D P z H :=
  referencePath_input_congr _ _ P z H (fun _ ht ↦ D.delayed_shift c ht.1)

end
end MindFormal.AstraCarried
