import MindFormal.Run.A641Practice.Teaching
import MindFormal.Tools.A641Practice.DependentDilution

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped Topology
variable {C : ℕ → Type*} [∀ k, Fintype (C k)] {T Λ E : Type*}
  [Fintype Λ] [MeasurableSpace E] {n : ℕ}

/-- Increasing factor counts compare different finite instances. Each
member retains the complete II coefficient occupation, the held profiles,
equal initial links and the actual averaged-row differential equation. -/
structure AveragedTeachingFamily (C : ℕ → Type*) [∀ k, Fintype (C k)]
    (n : ℕ) (T Λ E : Type*) [Fintype Λ] [MeasurableSpace E]
    (β Ccue xcue eteach xteach w₀ : ℝ) (m₁ m₂ mcap : ℕ → ℝ) where
  mind : ∀ k, MindDriftData (C k) n T Λ
  binding : ∀ k, (mind k).β=β
  factors : ∀ k, Fin (k+1) → C k
  outcome : ∀ k, C k
  W : ∀ k, ℝ → Fin (k+1) → ℝ
  profiles : ∀ k t, TeachingProfiles (E:=E) (mind k) (factors k) (outcome k) (W k t)
    Ccue xcue eteach xteach (m₁ k) (m₂ k) (mcap k)
  start : ∀ k j, W k 0 j=w₀
  equation : ∀ k t, 0 ≤ t → ∀ j,
    HasDerivWithinAt (fun s ↦ W k s j) ((profiles k t).meanWriter j) (Ici 0) t
  pair_nonnegative : ∀ k, 0 ≤ m₂ k
  self_pair : ∀ k, m₂ k ≤ m₁ k
  joint_positive : ∀ k, 0 < mcap k

namespace AveragedTeachingFamily
variable {β Ccue xcue eteach xteach w₀ : ℝ} {m₁ m₂ mcap : ℕ → ℝ}
  (F : AveragedTeachingFamily C n T Λ E β Ccue xcue eteach xteach w₀ m₁ m₂ mcap)
include F

theorem trajectory (hβ : β ∈ Ioo (0:ℝ) 1) (hC : 0 < Ccue) (hx : 0 < xcue)
    (hi : 0 < xteach) (k : ℕ) :
    (∀ t, 0 ≤ t → ∀ j, F.W k t j=teachingCurve
      (teachingAverage (k+1) ((1-β)*Ccue*xcue) (β*xteach) (m₁ k) (m₂ k) (mcap k))
      (Ccue*((1-β)*eteach+β*xteach)*mcap k) w₀ t) ∧
    ∀ j, Tendsto (fun t ↦ F.W k t j) atTop
      (𝓝 ((Ccue*((1-β)*eteach+β*xteach)*mcap k)/
        teachingAverage (k+1) ((1-β)*Ccue*xcue) (β*xteach) (m₁ k) (m₂ k) (mcap k))) := by
  apply teaching_trajectory (Nat.succ_pos k)
    (mul_nonneg (mul_nonneg (sub_pos.mpr hβ.2).le hC.le) hx.le) (mul_pos hβ.1 hi)
    (F.pair_nonnegative k) (F.self_pair k) (F.joint_positive k) (F.W k) (F.start k)
  intro t ht j
  simpa only [(F.profiles k t).mean_writer j,F.binding k] using F.equation k t ht j

end AveragedTeachingFamily
end
end MindFormal.A641Practice
