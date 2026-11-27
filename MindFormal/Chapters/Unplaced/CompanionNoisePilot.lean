import MindFormal.Chapters.Unplaced.CompanionNoisePilot.OneContent
import MindFormal.Chapters.Unplaced.CompanionNoisePilot.TwoContent
import MindFormal.Chapters.Unplaced.CompanionNoisePilot.Awareness
import MindFormal.Chapters.Unplaced.CompanionNoisePilot.ActiveGrain
import MindFormal.Chapters.Unplaced.CompanionNoisePilot.FirstWin
import MindTag
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory

/-- 07.11.3. In the declared active equal-rate constant-gain family,
prepare x=r>0, both scores below one and constant nonnegative U. Each fine
label has positive probability to be the actual positive-time first native
winner, already by horizon one. This is derived on the original four-source
ground from the two independent nondegenerate value drivers and the shared
activity/relation drivers, retaining the full pool, both learning writers,
D4, reflection, simultaneous focus/action and later causal compensation.
The complete runs and whole-run conjugacy are included; no desired label,
event, trajectory, margin, source control or positive chance is supplied. -/
@[clause "07.11" 3]
theorem result_07_11_3 {Ω : Type*} [MeasurableSpace Ω]
    (F : PhysicalBrownianData Ω 2 2 Unit Unit (Fin 4))
    (C : PhysicalBrownianData Ω 1 2 Unit Unit (Fin 4))
    [IsProbabilityMeasure F.μ] {γ : ℝ} {ε : Fin 2 → ℝ}
    {x w U : ℝ} {z : Fin 2 → ℝ} (P : GrainWinProtocol F C γ ε x w z U) :
    F.EvaluatedCompleteRun ∧ C.EvaluatedCompleteRun ∧
    (∀ᵐ ω ∂F.μ,
      (∀ t, (F.globalData ω).driver t = F.driver.path t ω) ∧
      (∀ t, (C.globalData ω).driver t = C.driver.path t ω) ∧
      GrainRunCertificate (F.globalData ω) (C.globalData ω)) ∧
    ∀ i : Fin 2, 0 < F.μ {ω | ∃ t ∈ Ioc (0 : ℝ) 1,
      (F.globalData ω).finiteEvent 1 false 0 = some (t,i)} := first_win_native_candidate F C P

end
end MindFormal.CompanionNoisePilot
