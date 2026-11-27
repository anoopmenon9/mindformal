import MindFormal.Tools.SequentialEvents

set_option linter.style.header false

/-! Complete primitive certificates, with preparation kept in the same
probability space. An operation event includes its physical paper effect,
deadline and exit state. The estimates condition on the complete prefix;
they never replace that prefix by the returned label or assume independence.
-/
namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def completePrefix (entry : Set Ω) (operation : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => entry
  | n + 1 => completePrefix entry operation n ∩ operation n

def firstFailure (entry : Set Ω) (operation : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  completePrefix entry operation n ∩ (operation n)ᶜ

def actualError (μ : Measure Ω) (entry : Set Ω) (operation : ℕ → Set Ω) (n : ℕ) : ℝ :=
  μ.real (firstFailure entry operation n) / μ.real (completePrefix entry operation n)

theorem completePrefix_measurable {entry : Set Ω} {operation : ℕ → Set Ω}
    (he : MeasurableSet entry) (ho : ∀ n, MeasurableSet (operation n)) (n : ℕ) :
    MeasurableSet (completePrefix entry operation n) := by
  induction n with
  | zero => exact he
  | succ n ih => exact ih.inter (ho n)

theorem prefix_mass_step (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (operation : ℕ → Set Ω) (ho : ∀ n, MeasurableSet (operation n))
    (n : ℕ) :
    μ.real (completePrefix entry operation (n + 1)) =
      μ.real (completePrefix entry operation n) * (1 - actualError μ entry operation n) := by
  have split := measureReal_inter_add_sdiff (μ := μ) (ho n)
    (s := completePrefix entry operation n)
  have hd : completePrefix entry operation n \ operation n = firstFailure entry operation n :=
    rfl
  rw [hd] at split
  change μ.real (completePrefix entry operation n ∩ operation n) = _
  unfold actualError
  by_cases hz : μ.real (completePrefix entry operation n) = 0
  · have hnext : μ.real (completePrefix entry operation n ∩ operation n) = 0 :=
      measureReal_mono_null inter_subset_left hz
    simp [hz, hnext]
  · have hmul := div_mul_cancel₀ (μ.real (firstFailure entry operation n)) hz
    nlinarith

/-- TM1.1, including initialization and zero-probability prefixes.
After a null prefix the chosen ratio is zero; its later factors are immaterial. -/
theorem exact_prefix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (operation : ℕ → Set Ω) (ho : ∀ n, MeasurableSet (operation n))
    (n : ℕ) :
    μ.real (completePrefix entry operation n) = μ.real entry *
      ∏ j ∈ Finset.range n, (1 - actualError μ entry operation j) := by
  induction n with
  | zero => simp [completePrefix]
  | succ n ih => rw [prefix_mass_step μ entry operation ho n, ih, Finset.prod_range_succ,
      mul_assoc]

theorem conditional_prefix_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (operation : ℕ → Set Ω) (ho : ∀ n, MeasurableSet (operation n))
    (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (cert : ∀ j, 0 < μ.real (completePrefix entry operation j) →
      actualError μ entry operation j ≤ p j) (n : ℕ) :
    μ.real entry * (∏ j ∈ Finset.range n, (1 - p j)) ≤
      μ.real (completePrefix entry operation n) := by
  induction n with
  | zero => simp [completePrefix]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, prefix_mass_step μ entry operation ho n]
    have hn : 0 ≤ 1 - p n := sub_nonneg.mpr (hp n).2
    by_cases hpos : 0 < μ.real (completePrefix entry operation n)
    · exact (mul_le_mul_of_nonneg_right ih hn).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (cert n hpos) 1) measureReal_nonneg)
    · have hz : μ.real (completePrefix entry operation n) = 0 :=
        le_antisymm (le_of_not_gt hpos) measureReal_nonneg
      rw [hz]
      simpa only [hz, zero_mul] using mul_le_mul_of_nonneg_right ih hn

theorem product_error_sum (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    1 - (∏ j ∈ Finset.range n, (1 - p j)) ≤ ∑ j ∈ Finset.range n, p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, p j :=
      Finset.sum_nonneg fun j _ ↦ (hp j).1
    have hs := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hp n).2)
    nlinarith [mul_nonneg hsum (hp n).1]

/-- TM1.2: every physical/preparation/entry failure belongs to the complete
events. The two upper bounds concern the all-correct prefix, not actual
terminal error after arbitrary recovery. -/
theorem complete_error_bill (μ : Measure Ω) [IsProbabilityMeasure μ]
    (entry : Set Ω) (operation : ℕ → Set Ω)
    (he : MeasurableSet entry) (ho : ∀ n, MeasurableSet (operation n))
    (p₀ : ℝ) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hentry : 1 - p₀ ≤ μ.real entry)
    (p : ℕ → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    (cert : ∀ j, 0 < μ.real (completePrefix entry operation j) →
      actualError μ entry operation j ≤ p j) (n : ℕ) :
    μ.real (completePrefix entry operation n)ᶜ ≤
      1 - (1 - p₀) * (∏ j ∈ Finset.range n, (1 - p j)) ∧
    1 - (1 - p₀) * (∏ j ∈ Finset.range n, (1 - p j)) ≤
      min 1 (p₀ + ∑ j ∈ Finset.range n, p j) := by
  have hprod : 0 ≤ ∏ j ∈ Finset.range n, (1 - p j) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hp j).2
  have hprod1 : (∏ j ∈ Finset.range n, (1 - p j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hp j).2)
      (fun j _ ↦ by linarith [(hp j).1])
  have hl := (mul_le_mul_of_nonneg_right hentry hprod).trans
    (conditional_prefix_lower μ entry operation ho p hp cert n)
  have hc := probReal_add_probReal_compl (μ := μ) (completePrefix_measurable he ho n)
  refine ⟨by linarith, le_min ?_ ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp₀.2) hprod]
  · nlinarith [product_error_sum p hp n, mul_nonneg hp₀.1 (sub_nonneg.mpr hprod1)]

theorem fixed_error_budget {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    1 - (1 - p) ^ n ≤ (n : ℝ) * p := by
  simpa using product_error_sum (fun _ ↦ p) (fun _ ↦ hp) n

end
end MindFormal.A630PaperPrograms
