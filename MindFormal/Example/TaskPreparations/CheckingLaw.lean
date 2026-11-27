import MindFormal.Example.TaskPreparations.UniformEvents
set_option linter.style.header false

/-! The printed two-point received law, including the lower-arm mass used in
the failure test. Combining it with the native event requires no independence. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

def uncertainLaw : Measure ℝ :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac (3 / 35) + (1 / 4 : ℝ≥0∞) • Measure.dirac (1 / 7)

theorem uncertain_support {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {χ : Ω → ℝ}
    (hlaw : HasLaw χ uncertainLaw P) : ∀ᵐ ω ∂P, χ ω = 3 / 35 ∨ χ ω = 1 / 7 := by
  rw [ae_iff]
  have hh := hlaw.measure_eq (p := fun z ↦ ¬ (z = 3 / 35 ∨ z = 1 / 7))
    ((measurableSet_singleton (3 / 35 : ℝ)).union (measurableSet_singleton (1 / 7 : ℝ))).compl
  simpa [uncertainLaw, Measure.add_apply, Measure.smul_apply] using hh

theorem uncertain_low_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {χ : Ω → ℝ}
    (hlaw : HasLaw χ uncertainLaw P) : P.real {ω | χ ω = 3 / 35} = 3 / 4 := by
  rw [hlaw.measureReal_eq (p := fun z ↦ z = 3 / 35)
    (measurableSet_singleton (3 / 35 : ℝ))]
  norm_num [uncertainLaw, measureReal_def, Measure.add_apply, Measure.smul_apply]

theorem mass_from_good_inter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {good arm answer : Set Ω} {Q p : ℝ}
    (hm : MeasurableSet good) (hp : 1 - Q ≤ P.real good) (ha : P.real arm = p)
    (hresult : good ∩ arm ⊆ answer) : p - Q ≤ P.real answer := by
  have hdecomp := measureReal_inter_add_sdiff (μ := P) (s := arm) hm
  have hdiff : arm \ good ⊆ goodᶜ := fun _ h ↦ h.2
  have hd := measureReal_mono (μ := P) hdiff
  have hc := probReal_add_probReal_compl (μ := P) hm
  have hs := measureReal_mono (μ := P) hresult
  rw [inter_comm] at hdecomp
  linarith

end
end MindFormal.TaskPreparations
