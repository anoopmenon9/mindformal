import MindFormal.Run.PhysicalNonexplosion
import MindFormal.Run.LearningReference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Construct a zero-driver full-state comparison using the installed
physical solver. Consumers supply primitive data, start and prescribed
input/focus; the complete integral equation and D4 are outputs.
Native agreement and Brownian error prices are separate consumer obligations. -/
def fullReference (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (hrate : ∀ l,0≤d.rate l)
    (H : ℝ≥0) (X : PhysicalState N n T Λ) (u q : ℝ → Fin N → ℝ)
    (hu : Measurable u) (hq : Measurable q) {U : ℝ} (hU : 0≤U)
    (hub : ∀ t∈Icc (0:ℝ) H,‖u t‖≤U)
    (hun : ∀ t∈Icc (0:ℝ) H,0≤u t)
    (hqb : ∀ t∈Icc (0:ℝ) H,∀ i,q t i∈({0,1}:Set ℝ)) : LearningReference d H :=
  let ex := physicalDrift_nonexplosion d hd hrate H.coe_nonneg hU u q hu hq hub hun hqb
    X.val X.property 0 rfl (fun _ _ _ ↦ rfl)
  let x := Classical.choose ex
  let hx := (Classical.choose_spec ex).1
  {start := X
   input := u
   mode := q
   input_measurable := hu
   mode_measurable := hq
   input_nonnegative := hun
   mode_binary := hqb
   path := x
   physical := hx.2.1
   integrable := hx.2.2.choose
   equation := hx.2.2.choose_spec}

end
end MindFormal.A595Carried
