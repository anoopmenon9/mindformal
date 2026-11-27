import MindFormal.Run.A908NativePairs.ResponsiveRun
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Tools.CompanionNoisePilot.FiniteTube
import MindFormal.Tools.CompanionNoisePilot.MeasurableCore
set_option linter.style.header false

/-! 04.30.4 on the primitive stochastic data: the responsive family with
eight original independent Brownian sources (every relation, activity
and value coordinate its own, positive amplitudes at most 1/10000; the
traces carry none), zero world input, and the synchronously coupled pair
that changes only the receiver's initial value from 1 to 2. On a
measurable event of probability at least 1-16exp(-50) > 1/2 the actual
native examination of the receiver, the larger surprise and gain of the
high run, and its strictly weaker final link all hold. -/

namespace MindFormal.A908NativePairs
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

/-- Each relation, activity and value coordinate has its own original source. -/
def respSource : RespIndex → Option (Fin 8)
  | .inl (a, b) => some ⟨2 * a.val + b.val, by have := a.isLt; have := b.isLt; omega⟩
  | .inr (.inl a) => some ⟨4 + a.val, by have := a.isLt; omega⟩
  | .inr (.inr (.inl (a, _, _))) => some ⟨6 + a.val, by have := a.isLt; omega⟩
  | .inr (.inr (.inr _)) => none

def respMatrix (ε : Fin 8 → ℝ) (c : RespIndex) (j : Fin 8) : ℝ :=
  if respSource c = some j then ε j else 0

/-- The physical start with receiver value v. -/
def respStartPhys (v : ℝ) : PhysicalState 2 1 Unit Unit := ⟨respStart v, respStart_physical v⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The printed responsive pair's primitive protocol (low run). -/
structure RespProtocol (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (ε : Fin 8 → ℝ) :
    Prop where
  data : D.data = respData
  world : ∀ t h ω, D.world t h ω = 0
  reads : D.reads = respReads
  focus_pause : D.pause true = 1
  action_pause : D.pause false = 1
  matrix : D.noise.matrix = respMatrix ε
  ε_pos : ∀ j, 0 < ε j
  ε_le : ∀ j, ε j ≤ 1 / 10000
  start : ∀ ω, D.start ω = respStartPhys 1
  sources : BrownianFiltration D.μ D.filtration D.noise.brownian

/-- The high partner: the same data, noise, world, reads and clocks; only
the receiver's initial value changes, from 1 to 2. -/
def respHigh (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) :
    PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8) :=
  { D with start := fun _ ↦ respStartPhys 2, start_measurable := measurable_const }

variable {D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)} {ε : Fin 8 → ℝ}

theorem respHigh_driver (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (ω : Ω) (t : ℝ≥0) :
    ((respHigh D).globalData ω).driver t = (D.globalData ω).driver t := rfl

theorem RespProtocol.setup (P : RespProtocol D ε) (ω : Ω) :
    RespSetup (D.globalData ω) 1 ∧ RespSetup ((respHigh D).globalData ω) 2 := by
  classical
  have hin (E : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (hw : ∀ t h ω, E.world t h ω = 0)
      (t : ℝ) : (E.globalData ω).input t = 0 := by
    change (if E.Good ω then E.world (max t 0) _ ω else 0) = 0
    rw [hw]
    split_ifs <;> rfl
  refine ⟨⟨P.data, hin D P.world, P.reads, P.focus_pause, P.action_pause, ?_, le_rfl,
    by norm_num⟩, ⟨P.data, hin (respHigh D) P.world, P.reads, P.focus_pause, P.action_pause, ?_,
    by norm_num, le_rfl⟩⟩
  · rw [physicalGlobal_state_zero]
    change (D.start ω).val = _
    rw [P.start ω]; rfl
  · rw [physicalGlobal_state_zero]; rfl

theorem RespProtocol.complete_run (P : RespProtocol D ε) :
    D.EvaluatedCompleteRun ∧ (respHigh D).EvaluatedCompleteRun := by
  have hc : ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt respData.presence
      (presenceDifferential respData r) {r | 0 ≤ r} r := by
    intro r _
    simpa [respData, presenceDifferential] using (hasFDerivAt_apply () r).hasFDerivWithinAt
  exact ⟨physicalBrownian_evaluatedCompleteRun _ (by rw [P.data]; exact hc),
    physicalBrownian_evaluatedCompleteRun (respHigh D) (by
      change ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt D.data.presence
        (presenceDifferential D.data r) {r | 0 ≤ r} r
      rw [P.data]; exact hc)⟩

/-- On the original-source tube every innovation stays below b through H. -/
theorem resp_driver_tube (P : RespProtocol D ε) {H : ℝ≥0} {b : ℝ} (ω : Ω)
    (htube : ω ∈ rawTube D.noise.brownian ε H b) (hb : 0 ≤ b) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |(D.globalData ω).driver t.toNNReal c| ≤ b := by
  classical
  intro t ht c
  have hle : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  by_cases hg : D.Good ω
  · have he : (D.globalData ω).driver t.toNNReal c =
        constantLoading (respMatrix ε) D.noise.brownian t.toNNReal ω c := by
      simp only [PhysicalNoiseData.globalData, hg, dite_eq_left, ite_true, ContinuousMap.coe_mk]
      change constantLoading D.noise.matrix D.noise.brownian t.toNNReal ω c = _
      rw [P.matrix]
    rw [he]
    unfold constantLoading respMatrix
    cases hs : respSource c with
    | none => simp [hb]
    | some k =>
      simp only [Option.some.injEq]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simpa using (htube k t.toNNReal hle).le
  · simp [PhysicalNoiseData.globalData, hg, hb]

theorem exp_neg_fifty_small : 16 * Real.exp (-50) < 1 / 2 := by
  have h := Real.add_one_le_exp (50 : ℝ)
  have hp := Real.exp_pos (50 : ℝ)
  rw [Real.exp_neg]
  rw [mul_inv_lt_iff₀ hp]
  linarith

/-- The whole native responsive pair: on a measurable event of probability
at least 1-16exp(-50), both runs use the original innovations, IV examines
the receiver from zero through h, the high run has strictly larger absolute
surprise and gain throughout, and it ends with a strictly weaker link. -/
theorem resp_native (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : RespProtocol D ε) :
    D.EvaluatedCompleteRun ∧ (respHigh D).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-50) ≤ D.μ.real E ∧
      ∀ ω ∈ E,
        (∀ t, (D.globalData ω).driver t = D.driver.path t ω) ∧
        (∀ t, ((respHigh D).globalData ω).driver t = D.driver.path t ω) ∧
        ((((respHigh D).globalData ω).native respH true).search 0).event = some (0, 0) ∧
        (((D.globalData ω).native respH true).search 0).event = some (0, 0) ∧
        (∀ t ∈ Icc 0 respH, ((respHigh D).globalData ω).pulse t = respPulse ∧
          (D.globalData ω).pulse t = respPulse ∧
          (|respDelta ((D.globalData ω).state t)| <
            |respDelta (((respHigh D).globalData ω).state t)|) ∧
          respData.gain (fun a b ↦ |assembledResidual respData ((D.globalData ω).input t)
              ((D.globalData ω).state t) a b|) <
            respData.gain (fun a b ↦ |assembledResidual respData
              (((respHigh D).globalData ω).input t) (((respHigh D).globalData ω).state t) a b|)) ∧
        mindRelation (((respHigh D).globalData ω).state respH) 0 1 -
          mindRelation ((D.globalData ω).state respH) 0 1 ≤ -(respH / 50) := by
  let Hn : ℝ≥0 := ⟨respH, by norm_num⟩
  have hm : MeasurableSet {ω | D.Good ω} :=
    (D.filtration.le 0) _ (physicalBrownian_good_measurable D)
  have hbill := finite_tube_failure_uniform D.noise.brownian P.sources.brownian ε P.ε_pos
    (1 / 10000) (by norm_num) P.ε_le Hn (by change (0 : ℝ) < respH; norm_num) respB
    (by norm_num)
  obtain ⟨E, hE, hp, hs⟩ := measurable_success_core D.μ
    (rawTube D.noise.brownian ε Hn respB) {ω | D.Good ω} hm (physicalBrownian_good_ae D) _ hbill
  have hrun := P.complete_run
  refine ⟨hrun.1, hrun.2, E, hE, ?_, ?_⟩
  · have e : (2 : ℝ) * Fintype.card (Fin 8) * Real.exp (-respB ^ 2 / (2 * (1 / 10000) ^ 2 *
        ((Hn : ℝ≥0) : ℝ))) = 16 * Real.exp (-50) := by
      simp only [Fintype.card_fin]
      change (2 : ℝ) * (8 : ℕ) * Real.exp (-respB ^ 2 / (2 * (1 / 10000) ^ 2 * respH)) = _
      norm_num
    linarith
  intro ω hω
  have hg : D.Good ω := (hs hω).2
  have hi (t : ℝ≥0) : (D.globalData ω).driver t = D.driver.path t ω := by
    simp [PhysicalNoiseData.globalData, hg]
  have hn := resp_driver_tube P (H := Hn) ω (hs hω).1 (by norm_num)
  obtain ⟨SL, SH⟩ := P.setup ω
  have hpair := resp_pair ((respHigh D).globalData ω) (D.globalData ω) SH SL
    (respHigh_driver D ω) hn
  exact ⟨hi, fun t ↦ (respHigh_driver D ω t).trans (hi t), hpair.1, hpair.2.1, hpair.2.2.1,
    hpair.2.2.2⟩

/-- Pr(W_H(h) < W_L(h)) > 1/2. -/
theorem resp_native_half (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8))
    [IsProbabilityMeasure D.μ] {ε : Fin 8 → ℝ} (P : RespProtocol D ε) :
    1 / 2 < D.μ.real {ω | mindRelation (((respHigh D).globalData ω).state respH) 0 1 <
      mindRelation ((D.globalData ω).state respH) 0 1} := by
  obtain ⟨-, -, E, -, hp, hω⟩ := resp_native D P
  have hsub : E ⊆ {ω | mindRelation (((respHigh D).globalData ω).state respH) 0 1 <
      mindRelation ((D.globalData ω).state respH) 0 1} := by
    intro ω h
    have h1 := (hω ω h).2.2.2.2.2
    have h2 : (0 : ℝ) < respH / 50 := by norm_num
    simp only [mem_ofPred_eq]
    linarith
  have := measureReal_mono hsub (μ := D.μ)
  linarith [exp_neg_fifty_small]

end
end MindFormal.A908NativePairs
