import MindFormal.Chapters.Ch10.OwnHistoryNative

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The scalar reference used in LM1.6 is constructed from its entire target
history. This file makes no acquisition claim: the nonnegative reference
target is a comparison, and a complete native target enclosure is still owed.
In particular the comparison is not asserted to be a stochastic mean. -/
namespace MindFormal.Logic.L82
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- LM1.6's unreflected integrating-factor path. Only an integrable
target is needed for continuity; its nonnegativity is used separately. -/
def referenceZ {H : ℝ} (hH : 0 ≤ H) (nu start : ℝ)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) :
    C(HorizonTime H, ℝ) :=
  let f := fun s ↦ Real.exp (nu*s)*target s
  have hi : IntervalIntegrable f volume 0 H :=
    ht.continuousOn_mul (by fun_prop)
  ⟨fun t ↦ start+nu*∫ s in (0:ℝ)..(t:ℝ), f s, by
    have hp : ContinuousOn (fun r ↦ ∫ s in (0:ℝ)..r, f s) (Icc (0:ℝ) H) := by
      have hg : IntegrableOn f (uIcc (0:ℝ) H) := by
        rw [uIcc_of_le hH]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp hi
      simpa only [uIcc_of_le hH] using
        intervalIntegral.continuousOn_primitive_interval hg
    exact continuous_const.add (continuous_const.mul
      (hp.comp_continuous continuous_subtype_val (fun t ↦ t.property)))⟩

def referenceActivity {H : ℝ} (hH : 0 ≤ H) (nu start : ℝ)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H)
    (t : HorizonTime H) : ℝ :=
  Real.exp (-nu*t)*referenceZ hH nu start target ht t

theorem referenceZ_zero {H : ℝ} (hH : 0 ≤ H) (nu start : ℝ)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) :
    referenceZ hH nu start target ht ⟨0,le_rfl,hH⟩ = start := by
  simp [referenceZ]

theorem referenceActivity_zero {H : ℝ} (hH : 0 ≤ H) (nu start : ℝ)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) :
    referenceActivity hH nu start target ht ⟨0,le_rfl,hH⟩ = start := by
  simp [referenceActivity, referenceZ_zero]

theorem referenceZ_nonnegative {H : ℝ} (hH : 0 ≤ H) {nu start : ℝ}
    (hnu : 0 ≤ nu) (hstart : 0 ≤ start)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H)
    (hn : ∀ s ∈ Icc (0:ℝ) H, 0 ≤ target s) (t : HorizonTime H) :
    0 ≤ referenceZ hH nu start target ht t := by
  apply add_nonneg hstart
  apply mul_nonneg hnu
  apply intervalIntegral.integral_nonneg t.property.1
  intro s hs
  exact mul_nonneg (Real.exp_pos _).le (hn s ⟨hs.1,hs.2.trans t.property.2⟩)

/-- The comparison driver never reaches the negative half line, hence its
minimal floor regulator is exactly zero, including at a zero initial state. -/
theorem reference_regulator_zero {H : ℝ} (hH : 0 ≤ H) {nu start : ℝ}
    (hnu : 0 ≤ nu) (hstart : 0 ≤ start)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H)
    (hn : ∀ s ∈ Icc (0:ℝ) H, 0 ≤ target s) (t : HorizonTime H) :
    floorRegulator (referenceZ hH nu start target ht) t = 0 := by
  apply le_antisymm
  · apply floorRegulator_le _ t le_rfl
    intro s _
    exact neg_nonpos.mpr (referenceZ_nonnegative hH hnu hstart target ht hn s)
  · exact (floorReflection_nonnegative _ t).1

theorem reference_reflection {H : ℝ} (hH : 0 ≤ H) {nu start : ℝ}
    (hnu : 0 ≤ nu) (hstart : 0 ≤ start)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H)
    (hn : ∀ s ∈ Icc (0:ℝ) H, 0 ≤ target s) (t : HorizonTime H) :
    floorReflection (referenceZ hH nu start target ht) t =
      referenceZ hH nu start target ht t := by
  change referenceZ hH nu start target ht t+floorRegulator _ t = _
  rw [reference_regulator_zero hH hnu hstart target ht hn,add_zero]

/-- Prefix-wise control, rather than only terminal control, is what pays
the factor two in LM1.6. Reflection remains in the actual activity. -/
theorem reflected_reference_error {H : ℝ} (hH : 0 ≤ H) {nu start d : ℝ}
    (hnu : 0 ≤ nu) (hstart : 0 ≤ start)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H)
    (hn : ∀ s ∈ Icc (0:ℝ) H, 0 ≤ target s)
    (Z : C(HorizonTime H,ℝ)) (t : HorizonTime H)
    (hd : 0 ≤ d)
    (hclose : ∀ s, s ≤ t → |Z s-referenceZ hH nu start target ht s| ≤ d) :
    |Real.exp (-nu*t)*floorReflection Z t-
      referenceActivity hH nu start target ht t| ≤ 2*Real.exp (-nu*t)*d := by
  have he := floorReflection_error Z (referenceZ hH nu start target ht) t hd hclose
  rw [reference_reflection hH hnu hstart target ht hn t] at he
  change |Real.exp (-nu*t)*floorReflection Z t-
    Real.exp (-nu*t)*referenceZ hH nu start target ht t| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-nu*t)*(2*d) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = _ := by ring

/-- A strict scalar error smaller than the reference clearance preserves
D7's equality-on membership. A probability tie is dealt with separately. -/
theorem awareness_on_of_error {actual reference alpha error : ℝ}
    (herror : |actual-reference| ≤ error)
    (hmargin : alpha+error ≤ reference) : alpha ≤ actual := by
  have h := (abs_le.mp herror).1
  linarith

theorem awareness_off_of_error {actual reference alpha error : ℝ}
    (herror : |actual-reference| ≤ error)
    (hmargin : reference < alpha-error) : actual < alpha := by
  have h := (abs_le.mp herror).2
  linarith

theorem awareness_iff_of_gap {actual reference alpha error : ℝ}
    (herror : |actual-reference| ≤ error)
    (hmargin : error < |reference-alpha|) :
    (alpha ≤ actual ↔ alpha ≤ reference) := by
  by_cases h : alpha ≤ reference
  · have hg : alpha+error ≤ reference := by
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hmargin
      linarith
    exact iff_of_true (awareness_on_of_error herror hg) h
  · have hg : reference < alpha-error := by
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))] at hmargin
      linarith
    exact iff_of_false (not_le.mpr (awareness_off_of_error herror hg)) h

end
end MindFormal.Logic.L82
