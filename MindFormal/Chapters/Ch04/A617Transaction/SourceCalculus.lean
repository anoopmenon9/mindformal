import MindTag
import MindFormal.Run.A617Transaction.SourceRead
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped NNReal

/-- S8 at every exposure, retaining equal rates, equality at the turning
point, both possible positive-turn directions and negative turning times.
The cycle formula divides exposure by the declared positive cycle length. -/
@[clause "04.27" 6]
theorem result_04_27_6_L619 (Z KS KI DS DI aS aI h : ℝ)
    (hKS : 0 < KS) (hKI : 0 < KI) (hDS : 0 < DS) (hDI : 0 < DI)
    (haS : 0 < aS) (haI : 0 < aI) (hh : 0 < h) :
    let AS := KS*aS*DS
    let AI := KI*aI*DI
    let turn := Real.log (AS/AI)/(aS-aI)
    (∀ T, HasDerivAt (sourceContrast Z KS KI DS DI aS aI)
      (AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T)) T) ∧
    (∀ T, (0 < AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T) ↔
        (aS-aI)*T < Real.log (AS/AI)) ∧
      (AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T)=0 ↔
        (aS-aI)*T=Real.log (AS/AI)) ∧
      (AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T) < 0 ↔
        Real.log (AS/AI) < (aS-aI)*T)) ∧
    (aS≠aI → (∀ T, AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T)=0 ↔ T=turn) ∧
      (0 < turn ↔ (AI < AS ∧ aI < aS) ∨ (AS < AI ∧ aS < aI))) ∧
    (∀ n : ℝ, n*h < turn ↔ n < turn/h) ∧
    (aS=aI → ∀ T, AS*Real.exp (-aS*T)-AI*Real.exp (-aI*T)=
      (AS-AI)*Real.exp (-aS*T)) := by
  intro AS AI turn
  refine ⟨fun T ↦ sourceContrast_deriv Z KS KI DS DI aS aI T,
    fun T ↦ source_rate_sign (mul_pos (mul_pos hKS haS) hDS)
      (mul_pos (mul_pos hKI haI) hDI),?_,?_,?_⟩
  · exact fun hne ↦ source_turn (mul_pos (mul_pos hKS haS) hDS)
      (mul_pos (mul_pos hKI haI) hDI) hne
  · exact fun n ↦ (lt_div_iff₀ hh).symm
  · rintro rfl T
    ring

section Strength
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- S9's four route terms, with a possible ordinary initial-context term.
Its finite sign conclusions use the actual first native reports in two
complete released experiments and pay both CDF widths and failure bills. -/
@[clause "04.27" 7]
theorem result_04_27_7_L619
    {KS KI T z z' : ℝ} {Z DS DI aS aI : ℝ → ℝ} {dZ dDS dDI daS daI : ℝ}
    (hZ : HasDerivAt Z dZ z) (hDS : HasDerivAt DS dDS z)
    (hDI : HasDerivAt DI dDI z) (haS : HasDerivAt aS daS z) (haI : HasDerivAt aI daI z)
    (r r' : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (seen imagined : Fin (M a))
    (entry deadline δ δ' k k' : ℝ) (hk : 0 < k) (hk' : 0 < k')
    (θ : Ω → ℝ) (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ) (bad bad' : Set Ω) {ε ε' : ℝ}
    (hb : μ.real bad ≤ ε) (hb' : μ.real bad' ≤ ε')
    (hc : ∀ ω, ω ∉ bad → BinaryReleaseCoupling r H a index seen imagined entry deadline
      (k * δ) (fun ω ↦ k * (sourceContrast (Z z) KS KI (DS z) (DI z) (aS z) (aI z) T - θ ω)) ω)
    (hc' : ∀ ω, ω ∉ bad' → BinaryReleaseCoupling r' H a index seen imagined entry deadline
      (k' * δ') (fun ω ↦ k' * (sourceContrast (Z z') KS KI (DS z') (DI z') (aS z') (aI z') T - θ ω)) ω) :
    let contrast := fun z ↦ sourceContrast (Z z) KS KI (DS z) (DI z) (aS z) (aI z) T
    let P := μ.real {ω | FirstMark (nativeHistories r H ω) a index seen entry deadline}
    let P' := μ.real {ω | FirstMark (nativeHistories r' H ω) a index seen entry deadline}
    HasDerivAt contrast
      (dZ+KS*(dDS*(1-Real.exp (-aS z*T))+DS z*T*daS*Real.exp (-aS z*T))-
        KI*(dDI*(1-Real.exp (-aI z*T))+DI z*T*daI*Real.exp (-aI z*T))) z ∧
    (cdf law (contrast z+δ)+ε+ε' < cdf law (contrast z'-δ') → P < P') ∧
    (cdf law (contrast z'+δ')+ε'+ε < cdf law (contrast z-δ) → P' < P) := by
  intro contrast P P'
  refine ⟨source_strength_deriv hZ hDS hDI haS haI,?_⟩
  exact source_probability_order
    (native_source_bounds r H a index seen imagined entry deadline (contrast z) δ k hk θ law hθ bad hb hc)
    (native_source_bounds r' H a index seen imagined entry deadline (contrast z') δ' k' hk' θ law hθ bad' hb' hc')

end Strength
end
end MindFormal.A617Transaction
