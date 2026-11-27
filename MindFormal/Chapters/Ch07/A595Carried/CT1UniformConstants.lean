import MindFormal.Chapters.Ch07.A595Carried.CT1ProbeConstants
import MindFormal.Chapters.Ch07.A595Carried.CT1PulseFamily

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ}

def unitParameters : Parameters := ⟨1,1,1,by norm_num,by norm_num,by norm_num⟩

theorem sourceLK_unit_bound (P : Parameters) (hν : P.ν=1) (hr : P.rate=1)
    (hm : (P.m : ℝ) ≤ 1) {U X K V : ℝ} (hU : 0 ≤ U) (hX : 0 ≤ X) (hK : 0 ≤ K) :
    sourceLK N P U X K V ≤ sourceLK N unitParameters U X K V := by
  unfold sourceLK
  apply max_le_max
  · apply max_le_max
    · simp only [sourceLx,hν,unitParameters,Rat.cast_one,le_refl]
    · simp only [sourceLr,hr,unitParameters,Rat.cast_one,le_refl]
  · apply max_le_max
    · unfold sourceLW
      norm_num only [unitParameters,Rat.cast_one]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    · simp only [sourceLv,hr,unitParameters,Rat.cast_one,le_refl]

namespace ControlledBank
variable {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
  {x u : ℝ → Fin N → ℝ} (B : ControlledBank P H S x u)

theorem bounded_interior (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {K δ : ℝ} (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K)
    (t : HorizonTime H) :
    InFormationInterior (1+δ) (K+δ) δ δ (B.state t) := by
  refine ⟨B.physical t t.property,?_,?_,?_,?_⟩
  · intro i
    rw [B.activity]
    linarith [(hx t t.property i).2]
  · intro i
    linarith [(B.trace_unit hS hx t.property i).2]
  · intro i j
    have hh := (norm_le_pi_norm (fullBank (B.state t)) (i,j)).trans (hW t t.property)
    change |mindRelation (B.state t) i j| ≤ K at hh
    linarith
  · intro i
    rw [B.value]
    norm_num

end ControlledBank
end
end MindFormal.A595Carried.CT1
