import MindFormal.Chapters.Ch20.OmissionTests.Protocols
import MindFormal.Run.WorldProcess

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Same-mind omission protocols and their native probability laws. The
original experiment constructor changes only the declared world presentation. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Stop and continue use the existing experiment with identical mind,
pretrial state, Brownian ground and native reads. Only the world is selected. -/
def omissionExperiment (E : StateExperiment Ω N n T Λ J)
    (continued : ConstructedWorld E.mind E.ground) (b : Bool) :
    StateExperiment Ω N n T Λ J :=
  {E with world := if b then continued else E.world}

/-- A presentation identity on every chronological history reaches the
actual own run on its solver's full-measure construction event. -/
theorem omission_actual_input (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (hω : E.own.data.toPhysicalNoiseData.Good ω) {t : ℝ} (ht : 0 ≤ t) :
    (E.supportHistory ω).input t = strictPastInput E.world.world t
      (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val ω := by
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData t.toNNReal ω
  rw [ite_eq_left hω] at he
  change (E.supportHistory ω).input t.toNNReal = strictPastInput E.world.world t.toNNReal
    (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val ω at he
  simpa only [Real.coe_toNNReal t ht] using he

/-- D5's probability calculation on already derived native events.
It neither assumes independence nor treats a missing record as a correct answer. -/
theorem omission_native_probability (S C : StateExperiment Ω N n T Λ J)
    (hground : S.ground.μ = C.ground.μ) (H : ℝ≥0) (correct : Fin N)
    (good : Set Ω) (hgood : MeasurableSet good) {ε : ℝ}
    (hmass : 1-ε ≤ S.ground.μ.real good)
    (hS : ∀ ω ∈ good, (S.supportRecord H false 0 ω).2 = Sum.inl correct)
    (hC : ∀ ω ∈ good, (C.supportRecord H false 0 ω).2 ≠ Sum.inl correct) :
    1-ε ≤ S.ground.μ.real {ω | (S.supportRecord H false 0 ω).2 = Sum.inl correct} ∧
    C.ground.μ.real {ω | (C.supportRecord H false 0 ω).2 = Sum.inl correct} ≤ ε ∧
    1-2*ε ≤ S.ground.μ.real {ω | (S.supportRecord H false 0 ω).2 = Sum.inl correct}-
      C.ground.μ.real {ω | (C.supportRecord H false 0 ω).2 = Sum.inl correct} := by
  let := S.ground.probability
  let := C.ground.probability
  have hs : 1-ε ≤ S.ground.μ.real
      {ω | (S.supportRecord H false 0 ω).2 = Sum.inl correct} :=
    hmass.trans (measureReal_mono (μ := S.ground.μ) hS)
  have hc := measureReal_mono (μ := C.ground.μ)
    (s₁ := {ω | (C.supportRecord H false 0 ω).2 = Sum.inl correct})
    (s₂ := goodᶜ) (fun ω hω hg ↦ hC ω hg hω)
  rw [measureReal_compl hgood] at hc
  have hmc : 1-ε ≤ C.ground.μ.real good := by simpa only [hground] using hmass
  simp only [probReal_univ] at hc
  exact ⟨hs,by linarith,by linarith⟩

end
end MindFormal.OmissionTests
