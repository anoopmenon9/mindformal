import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A bounded scored failure includes late/no-act outcomes. Outside it the
actual native score equals the intended completed program's score exactly.
This lemma retains the full conditional event B throughout. -/
theorem coupled_payment_integral (actual ideal : Ω → ℝ) (ha : Integrable actual μ)
    (hi : Integrable ideal μ) (bad B : Set Ω) (hm : MeasurableSet bad)
    (R : ℝ) (hrange : ∀ ω,ideal ω-actual ω≤R)
    (hagree : ∀ ω,ω∉bad → actual ω=ideal ω) :
    (∫ ω in B,ideal ω ∂μ)-R*μ.real (B ∩ bad)≤∫ ω in B,actual ω ∂μ := by
  have hp : ∀ ω,ideal ω-actual ω≤bad.indicator (fun _ ↦ R) ω := by
    intro ω
    by_cases h : ω∈bad
    · simpa only [indicator_of_mem h] using hrange ω
    · rw [indicator_of_notMem h,hagree ω h]
      simp
  have hb : Integrable (bad.indicator (fun _ : Ω ↦ R)) μ :=
    (integrable_const R).indicator hm
  have h : (∫ ω in B,ideal ω-actual ω ∂μ)≤
      ∫ ω in B,bad.indicator (fun _ ↦ R) ω ∂μ :=
    integral_mono_ae (hi.sub ha).integrableOn hb.integrableOn
    (Filter.Eventually.of_forall hp)
  rw [integral_sub hi.integrableOn ha.integrableOn,setIntegral_indicator hm,
    setIntegral_const,smul_eq_mul] at h
  linarith

/-- Every measured component of the printed bill is retained. In
particular the rejection price is added to, rather than folded into, the
ordinary/Draw/initialization/paper execution discrepancy. -/
theorem priced_payment_integral (actual ideal : Ω → ℝ) (ha : Integrable actual μ)
    (hi : Integrable ideal μ) (bad B : Set Ω) (hm : MeasurableSet bad)
    (R p threshold : ℝ) (hR : 0≤R) (hrange : ∀ ω,ideal ω-actual ω≤R)
    (hagree : ∀ ω,ω∉bad → actual ω=ideal ω)
    (hbad : μ.real (B ∩ bad)≤p*μ.real B)
    (hsecurity : threshold*μ.real B≤∫ ω in B,ideal ω ∂μ) :
    (threshold-R*p)*μ.real B≤∫ ω in B,actual ω ∂μ := by
  have h := coupled_payment_integral μ actual ideal ha hi bad B hm R hrange hagree
  have hp := mul_le_mul_of_nonneg_left hbad hR
  nlinarith

end
end MindFormal.A695LogicPaper.SecurityProgram
