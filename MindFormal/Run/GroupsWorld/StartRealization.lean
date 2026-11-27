import MindFormal.Run.GroupsWorld.InputProperties
import Mathlib.MeasureTheory.Function.Floor
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Arbitrary measurable entering states are localized on countably many
events known at time zero. Original drivers, preparations, and receipt values
are retained; no square-integrable preparation is imposed globally. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

def startLevel (s₀ : Ω → MindState C n V Λ) (ω : Ω) : ℕ := ⌈‖s₀ ω‖⌉₊

theorem startLevel_measurable {s₀ : Ω → MindState C n V Λ}
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) : Measurable[ℱ 0] (startLevel s₀) := by
  let : MeasurableSpace Ω := ℱ 0
  exact hs₀.measurable.norm.nat_ceil

omit mΩ in
theorem startLevel_identifies (s₀ : Ω → MindState C n V Λ) (ω : Ω) :
    clampBox (startLevel s₀ ω) (s₀ ω) = s₀ ω :=
  clampBox_of_mem (mem_closedBall_zero_iff.mpr (Nat.le_ceil ‖s₀ ω‖))

structure NativeStartRealization (d : MindDriftData C n V Λ)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (s₀ : Ω → MindState C n V Λ) (u q : ℝ≥0 → Ω → C → ℝ) where
  bounded : ∀ k : ℕ, NativeInputRealization d a hB H (fun ω ↦ clampBox k (s₀ ω)) u q
  path : ℝ≥0 → Ω → MindState C n V Λ
  adapted : StronglyAdapted ℱ path
  continuous : ∀ ω, Continuous fun t ↦ path t ω
  identifies : ∀ ω t, path t ω = (bounded (startLevel s₀ ω)).path t ω

theorem exists_native_start_realization [ℱ.IsRightContinuous]
    (d : MindDriftData C n V Λ) (hd : MindCoefficientRegularity d)
    (a : NativeHSLoading C n V Λ J) (hB : BrownianFiltration μ ℱ B)
    (u q : ℝ≥0 → Ω → C → ℝ) (hu : Progressive ℱ u) (hq : Progressive ℱ q)
    (hlocal : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hqb : ∀ t ω, ‖q t ω‖ ≤ 1) {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hs₀ : StronglyMeasurable[ℱ 0] s₀) :
    Nonempty (NativeStartRealization d a hB H s₀ u q) := by
  classical
  have hb (k : ℕ) : MemLp (fun ω ↦ clampBox k (s₀ ω)) 2 μ := by
    apply MemLp.of_le (g := fun _ : Ω ↦ (k : ℝ)) (memLp_const _)
      ((clampBox_lipschitz k).continuous.comp_stronglyMeasurable
        (hs₀.mono (ℱ.le 0))).aestronglyMeasurable
    exact .of_forall fun ω ↦ by
      simpa only [Real.norm_natCast, NNReal.coe_natCast] using
        (mem_closedBall_zero_iff.mp (clampBox_mem (k : ℝ≥0) (s₀ ω)))
  let r : ∀ k : ℕ, NativeInputRealization d a hB H (fun ω ↦ clampBox k (s₀ ω)) u q :=
    fun k ↦ Classical.choice (exists_native_input_realization d hd a hB u q hu hq hlocal hqb
      hnull ((clampBox_lipschitz k).continuous.comp_stronglyMeasurable hs₀) (hb k))
  let X : ℝ≥0 → Ω → MindState C n V Λ := fun t ω ↦ (r (startLevel s₀ ω)).path t ω
  refine ⟨⟨r, X, ?_, fun ω ↦ (r (startLevel s₀ ω)).continuous ω, fun _ _ ↦ rfl⟩⟩
  intro t
  have hlevel : Measurable[ℱ t] (startLevel s₀) :=
    (startLevel_measurable hs₀).mono (ℱ.mono zero_le) le_rfl
  let Y : ℕ → Ω → MindState C n V Λ := fun k ↦ (r k).path t
  have had : ∀ k, StronglyMeasurable[ℱ t] (Y k) := fun k ↦ (r k).adapted t
  let : MeasurableSpace Ω := ℱ t
  have hj : Measurable (fun p : ℕ × Ω ↦ Y p.1 p.2) :=
    measurable_from_prod_countable_right fun k ↦ (had k).measurable
  exact (hj.comp (hlevel.prodMk measurable_id)).stronglyMeasurable

end
end MindFormal.GroupsWorld
