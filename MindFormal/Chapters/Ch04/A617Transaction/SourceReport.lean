import MindTag
import MindFormal.Run.A617Transaction.SourceRelease
set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped NNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- S4--S7, with the S6 allowance derived from the full native I path
and III value read. Fixed initial ordinary-context bias requires no
independence from the innovation event. No report conclusion is assumed. -/
@[clause "04.27" 3]
theorem result_04_27_3_L619
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (seen imagined : Fin (M a))
    (entry deadline ell ν P Z δ d0 dT bx dR : ℝ) (θ : Ω → ℝ)
    (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ) (bad : Set Ω) {ε : ℝ} (hb : μ.real bad ≤ ε)
    (C : SourceReadControl r H a index seen imagined entry deadline ell ν P Z δ d0 dT bx dR θ bad) :
    cdf law (Z-δ)-ε ≤ μ.real {ω | FirstMark (nativeHistories r H ω) a index seen entry deadline} ∧
    μ.real {ω | FirstMark (nativeHistories r H ω) a index seen entry deadline} ≤ cdf law (Z+δ)+ε := by
  have hk : 0 < (1-Real.exp (-ν*ell))/P := by
    apply div_pos _ C.pool
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    nlinarith [C.elapsed,C.rate_pos]
  exact native_source_bounds r H a index seen imagined entry deadline Z δ
    ((1-Real.exp (-ν*ell))/P) hk θ law hθ bad hb (fun _ hω ↦ C.coupling hω)

end
end MindFormal.A617Transaction
