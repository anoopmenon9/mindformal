import MindFormal.Run.ActualWriting

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Arithmetic
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- An affine comparison on a later window of the same original path.
The entering state and both original driver endpoints are retained. -/
theorem coordinate_affine (G : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : mindFloor c=false)
    {a t slope error noise : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hnoise : |G.driver t.toNNReal c-G.driver a.toNNReal c| ≤ noise)
    (hfield : ∀ r∈Ioo a t,
      |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) c-slope| ≤ error) :
    |G.state t c-G.state a c-slope*(t-a)| ≤ error*(t-a)+noise := by
  have he := physicalGlobal_increment G c hc ha hat
  have hi := physicalGlobal_drift_coordinate_integrable G c ha hat
  have hdiff : G.state t c-G.state a c-slope*(t-a)=
      (∫ r in a..t,(assembledDrift G.data (G.input r) (G.pulse r) (G.state r) c-slope))+
        (G.driver t.toNNReal c-G.driver a.toNNReal c) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    linarith
  rw [hdiff]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hnoise
  calc
    _ ≤ ∫ r in a..t,|assembledDrift G.data (G.input r) (G.pulse r) (G.state r) c-slope| :=
      intervalIntegral.abs_integral_le_integral_abs hat
    _ ≤ ∫ _ in a..t,error := intervalIntegral.integral_mono_on_of_le_Ioo hat
      (hi.sub intervalIntegrable_const).abs intervalIntegrable_const hfield
    _ = error*(t-a) := by simp [mul_comm]

end
end MindFormal.A640Arithmetic
