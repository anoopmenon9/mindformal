/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Chapters.Ch07.A716RecallConsumers.OrderedRead
import MindFormal.Tools.A716RecallConsumers.HistoryPassage
import MindFormal.Tools.A716RecallConsumers.ReferenceConstruction
import MindFormal.Run.A716RecallConsumers.Loading
import MindFormal.Chapters.Ch07.A716RecallConsumers.PairedProbe

/-! The complete ordered pool is read by the constructed calibrated probe. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory BrownianAbsorption
open scoped NNReal BigOperators
open A699Shared

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ]
  {I : EquationInstance N n V Λ J}

variable {C : HeldComparison I} (D : OrderedHistoryData C)

/-- P: the declared finite ordered relaxing/steady history computes every
carried trace and full row-matrix endpoint, hence all signed probe inputs.
H: the literal multi-rate affine coefficients, nonnegative arbitrary nominal
entering activity, rectified full pool and one fixed physical calibration.
C: the constructed stateful-noise reference and its principal chart,
explicit cosine coefficients/rates, convergence and truncation evaluate the
same awareness event. Initial awareness and zero threshold/deadline are
separate branches. At fixed positive threshold/deadline the uniform strict
zero-target/zero-start floor excludes every all-delay decay to zero. -/
@[clause "12.28" 3]
theorem result_12_28_3_L717 (P : RecallCoefficients I.drift)
    (x e : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (rectify : ∀ z, I.transform.ψ z = max z 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {χ α : ℝ}
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * I.activity.ν) * α < χ) (H : ℝ≥0) :
    ((∀ k ≤ D.count, mindTrace (C.path (D.start k)) = D.traces k) ∧
    (∀ i, ((mindRelation (C.path (D.start D.count)) i, 1) : AugRow N) = D.row P i) ∧
    (∀ i, normalizedTarget I.activity.σ I.activity.g
      (assembledInputs I.drift e 0 (D.star x)) i = D.target P x e i) ∧
    (∀ i, μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB I.activity.ν χ α
        (normalizedTarget I.activity.σ I.activity.g
          (assembledInputs I.drift e 0 (D.star x)) i) (min (x i) α) H t ω} =
      historyPassage I.activity.ν χ α (D.target P x e i) (x i) H) ∧
    (∀ i, α ≤ x i → historyPassage I.activity.ν χ α (D.target P x e i) (x i) H = 1) ∧
    (∀ i, historyPassage I.activity.ν χ 0 (D.target P x e i) (x i) H = 1) ∧
    (∀ i, historyPassage I.activity.ν χ α (D.target P x e i) (x i) 0 =
      if α ≤ x i then 1 else 0) ∧
    (0 < α → 0 < H →
      (∀ i, Summable (fun j ↦ |mixedCosineTerm
        (ell H (calibratedLength I.activity.ν χ (D.target P x e i) α))
        (Real.pi / (2 * calibratedLength I.activity.ν χ (D.target P x e i) α) *
          calibratedTransform I.activity.ν χ (D.target P x e i) (x i)) j|)) ∧
      (∀ i K, |calibratedPassage I.activity.ν χ (D.target P x e i) α (x i) H -
        (1 - (4 / Real.pi) * ∑ j ∈ Finset.range K,
          mixedCosineTerm (ell H (calibratedLength I.activity.ν χ (D.target P x e i) α))
            (Real.pi / (2 * calibratedLength I.activity.ν χ (D.target P x e i) α) *
              calibratedTransform I.activity.ν χ (D.target P x e i) (x i)) j)| ≤
        (4 / Real.pi) * magnitude (ell H (calibratedLength I.activity.ν χ
          (D.target P x e i) α)) K /
          (1 - Real.exp (-8 * ell H (calibratedLength I.activity.ν χ (D.target P x e i) α) *
            ((K : ℝ) + 1)))) ∧
      (0 < calibratedPassage I.activity.ν χ 0 α 0 H ∧
        ∀ i, calibratedPassage I.activity.ν χ 0 α 0 H ≤
          historyPassage I.activity.ν χ α (D.target P x e i) (x i) H))) ∧
    (∀ i, rawInput (fun j ↦ I.drive (e j) 0 (mindValue (D.star x) j))
      (fun j ↦ I.residue (mindTrace (D.star x) j))
      (mindRelation (D.star x)) (mindActivity (D.star x)) i = D.raw P x e i) ∧
    (∀ i, ReferenceConstruction hB H I.activity.ν χ α (D.target P x e i) (min (x i) α)) ∧
    (∀ i, LocallyLipschitz (fun s : MindState (Fin N) n V Λ ↦
      calibratedAmplitudeExtension I.activity.ν χ α (P.fullTarget e s i, mindActivity s i))) ∧
    (∀ s : MindState (Fin N) n V Λ, PhysicalMindState s → ∀ i,
      0 < Real.sqrt (χ ^ 2 - 2 * I.activity.ν * α ^ 2) ∧
      Real.sqrt (χ ^ 2 - 2 * I.activity.ν * α ^ 2) ≤
        calibratedAmplitude I.activity.ν χ α (P.fullTarget e s i) (mindActivity s i) ∧
      calibratedAmplitude I.activity.ν χ α (P.fullTarget e s i) (mindActivity s i) ≤
        Real.sqrt (χ ^ 2 + 4 * I.activity.ν * (1 - I.activity.g) * α)) ∧
    (∀ i k, k ≤ D.count → (D.block P i k).r0 = D.traces k) ∧
    (∀ i k L, Summable (fun m ↦ ‖propCoeff ((D.block P i k).gen i) m‖ * |L| ^ m)) ∧
    (∀ i, 0 < α → x i < α → 0 < H →
      historyPassage I.activity.ν χ α (D.target P x e i) (x i) H =
        1 - (4 / Real.pi) * ∑' j, mixedCosineTerm
          (ell H (calibratedLength I.activity.ν χ (D.target P x e i) α))
          (Real.pi / (2 * calibratedLength I.activity.ν χ (D.target P x e i) α) *
            calibratedTransform I.activity.ν χ (D.target P x e i) (x i)) j) ∧
    (0 < α → 0 < H → ∀ (T y : ℝ → ℝ),
      (∀ d, 0 ≤ d → 0 ≤ T d ∧ 0 ≤ y d) →
      ¬ Tendsto (fun d ↦ historyPassage I.activity.ν χ α (T d) (y d) H) atTop (𝓝 0)) := by
  refine ⟨D.ordered_probability P x e hx rectify hB hα hχ H,
    D.raw_eq P x e, ?_, ?_, ?_, D.block_traces P, ?_, ?_, ?_⟩
  · intro i
    exact construct_reference hB H I.activity.ν_pos hα hχ (D.target_nonneg P x e i)
      ⟨le_min (hx i) hα, min_le_right _ _⟩
  · intro i
    exact P.full_loading_local e i hα hχ
  · intro s hs i
    exact P.full_loading_bounds e s i hα hχ (hs.1 i)
  · intro i k L
    exact propCoeff_summable _ ((D.block P i k).gen_summable i) L
  · intro i _ hxi hH
    simp only [historyPassage, not_le_of_gt hxi, ite_false,
      not_le_of_gt (show (0 : ℝ) < H from hH), calibratedPassage, mixedCosineSeries]
  · intro ha hH T y hy
    have hf := historyPassage_floor hB I.activity.ν_pos ha hχ hH
    exact positive_floor_excludes_zero_limit hf.1
      (fun d hd ↦ hf.2 (T d) (y d) (hy d hd).1 (hy d hd).2)

end
end MindFormal.A716RecallConsumers
