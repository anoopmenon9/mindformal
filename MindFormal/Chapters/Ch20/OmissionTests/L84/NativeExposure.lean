import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureCase
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false

/-! The exposure comparison with the question's held native-focus mode.
The known cue input pays for its positive focus drive. The actual held-mode
event is a later consumer, not an assumed focus schedule. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Equality of the actual drive values and primary reward preserves the
entire assembled drift, including every prediction and III contributor. -/
theorem exposure_drift_congr (d : MindDriftData (Fin 6) 1 Unit Unit)
    (u q u' q' : Fin 6 → ℝ) (s : MindState (Fin 6) 1 Unit Unit)
    (he : ∀ i, d.drive (u i) (q i) (mindValue s i) =
      d.drive (u' i) (q' i) (mindValue s i)) (hr : d.reward u = d.reward u') :
    assembledDrift d u q s = assembledDrift d u' q' s := by
  have hres : assembledResidual d u s = assembledResidual d u' s := by
    ext a b
    simp only [assembledResidual, hr]
  have hinputs : assembledInputs d u q s = assembledInputs d u' q' s := by
    ext i
    simp only [assembledInputs, rawInput, he]
  ext c
  rcases c with ⟨i, j⟩ | (i | (iba | il))
  · simp only [assembledDrift, Sum.elim_inl, he, hres]
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hinputs]
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hres]
  · rfl

def focusPaidInput (f : ℝ) (u : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  u i-if i = 2 then f else 0

theorem focusPaidInput_labels (f : ℝ) (u : Fin 6 → ℝ) :
    focusPaidInput f u 0 = u 0 ∧ focusPaidInput f u 1 = u 1 ∧
      focusPaidInput f u 5 = u 5 := by
  norm_num [focusPaidInput]

section Primitive
variable {ν lam focus : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (hf : 0 < focus)
    (noise : ℝ)

private abbrev mind := (exposureData ν lam focus).toInstance
  (exposureData_admissible hν hlam hf) noise

/-- The payment is precisely the original positive focus drive. All
value arguments, not just their reference values, are covered. -/
theorem focus_paid_drive (u : Fin 6 → ℝ) (i : Fin 6)
    (v : Fin 1 → Unit → ℝ) :
    (mind hν hlam hf noise).drift.drive (focusPaidInput focus u i)
      (heldMode (some (2 : Fin 6)) i) v =
    (mind hν hlam hf noise).drift.drive (u i) 0 v := by
  norm_num only [mind, exposureData, omissionData, RationalMind.toInstance,
    EquationInstance.drift, focusPaidInput, heldMode, Rat.cast_one, one_mul]
  by_cases hi : i = 2 <;> simp [hi, eq_comm]

/-- Only the nonprimary question channel is changed. The complete
primary reward and all full III residuals are therefore identical. -/
theorem focus_paid_reward (u : Fin 6 → ℝ) :
    (mind hν hlam hf noise).drift.reward (focusPaidInput focus u) =
      (mind hν hlam hf noise).drift.reward u := by
  ext b
  change (∑ i : {i // i ∈ ({5} : Finset (Fin 6))},
    _ * focusPaidInput focus u i) = ∑ i : {i // i ∈ ({5} : Finset (Fin 6))}, _*u i
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : Fin 6) = 5 := Finset.mem_singleton.mp i.property
  rw [hi]
  simp [focusPaidInput]

def nativeExposureReference {H : ℝ≥0}
    (R : LearningReference (mind hν hlam hf noise).drift H)
    (hmode : R.mode = fun _ ↦ 0)
    (hinput : ∀ t ∈ Icc (0 : ℝ) H, (focus : ℝ) ≤ R.input t 2) :
    LearningReference (mind hν hlam hf noise).drift H := by
  let u := fun t ↦ focusPaidInput focus (R.input t)
  let q := fun _ : ℝ ↦ heldMode (some (2 : Fin 6))
  have he : learningForcing (mind hν hlam hf noise).drift H.coe_nonneg u q R.path =
      learningForcing (mind hν hlam hf noise).drift H.coe_nonneg R.input R.mode R.path := by
    funext t
    unfold learningForcing
    rw [hmode]
    apply exposure_drift_congr _ _ _ _ _ _
      (fun i ↦ focus_paid_drive hν hlam hf noise (R.input t) i _)
      (focus_paid_reward hν hlam hf noise (R.input t))
  have hi : IntervalIntegrable
      (learningForcing (mind hν hlam hf noise).drift H.coe_nonneg u q R.path) volume 0 H := by
    rw [he]
    exact R.integrable
  exact {
    start := R.start
    input := u
    mode := q
    input_measurable := by
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply i).comp R.input_measurable).sub measurable_const
    mode_measurable := measurable_const
    input_nonnegative := by
      intro t ht i
      dsimp [u, focusPaidInput]
      split_ifs with hi
      · subst i
        exact sub_nonneg.mpr (hinput t ht)
      · simpa using R.input_nonnegative t ht i
    mode_binary := by
      intro t ht i
      dsimp [q, heldMode]
      split_ifs <;> simp
    path := R.path
    physical := R.physical
    integrable := hi
    equation := by simpa only [he] using R.equation }

end Primitive

end
end MindFormal.OmissionTests.L84
