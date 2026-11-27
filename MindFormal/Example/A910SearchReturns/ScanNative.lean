import MindFormal.Run.A910SearchReturns.ScanWorld
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Tools.CompanionNoisePilot.FiniteTube
import MindFormal.Tools.CompanionNoisePilot.MeasurableCore
set_option linter.style.header false
set_option linter.style.longLine false

/-! The 11.9 scan family on the primitive stochastic data: one admitted
instance with twenty-four original independent Brownian sources (every
relation, activity and value coordinate its own, positive amplitudes at most
10⁻¹²; traces carry none), the empty start, and for every list length n and
target position K the synchronously coupled run whose world reads the run's
own strict-past action record. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

abbrev ScanIndex := CoordinateIndex (Fin 4) 1 Unit Unit

/-- Each relation, activity and value coordinate has its own original source. -/
def scanSource : ScanIndex → Option (Fin 24)
  | .inl (a, b) => some ⟨4 * a.val + b.val, by have := a.isLt; have := b.isLt; omega⟩
  | .inr (.inl a) => some ⟨16 + a.val, by have := a.isLt; omega⟩
  | .inr (.inr (.inl (a, _, _))) => some ⟨20 + a.val, by have := a.isLt; omega⟩
  | .inr (.inr (.inr _)) => none

def scanMatrix (ε : Fin 24 → ℝ) (c : ScanIndex) (j : Fin 24) : ℝ :=
  if scanSource c = some j then ε j else 0

/-- The empty physical start: no activity, trace, link or value. -/
def scanStartPhys : PhysicalState 4 1 Unit Unit :=
  ⟨0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

/-- The world's read at the strict past is jointly measurable. -/
theorem scanRead_past_measurable (n K : ℕ) :
    Measurable (fun q : ℝ × FiniteActionHistory (Fin 4) ↦ scanRead n K q.1 (actionPast q.1 q.2)) :=
  (scanRead_measurable n K).comp (measurable_fst.prodMk actionPast_measurable)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The family's primitive protocol. -/
structure ScanProtocol (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) (ε : Fin 24 → ℝ) :
    Prop where
  data : D.data = scanData
  reads : D.reads = scanReads
  focus_pause : D.pause true = 1
  action_pause : D.pause false = 30
  matrix : D.noise.matrix = scanMatrix ε
  ε_pos : ∀ j, 0 < ε j
  ε_le : ∀ j, ε j ≤ 1 / 10 ^ 12
  start : ∀ ω, D.start ω = scanStartPhys
  sources : BrownianFiltration D.μ D.filtration D.noise.brownian

/-- The run for an n-item list with its target at K: the world reads the run's own strict-past
record; everything else (instance, noise, start, reads, clocks) is D's. -/
def scanRun (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) (n K : ℕ) :
    PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24) :=
  { D with
    world := fun t h _ ↦ scanRead n K t h
    causal := {
      joint := (scanRead_past_measurable n K).comp
        ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
      history_progressive := fun _ ↦ (scanRead_past_measurable n K).comp
        ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
      common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
        ⟨1, zero_le_one, fun t _ ↦ by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
          have hb := scanRead_bounds n K t (actionPast t h) i
          change ‖scanRead n K t (actionPast t h) i‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2⟩ }
    nonnegative := fun _ h _ t _ i ↦ (scanRead_bounds n K t (actionPast t h) i).1 }

variable {D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)} {ε : Fin 24 → ℝ}

/-- On its good event each run's driver is the original noise driver of D. -/
theorem scanRun_driver (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) {n K : ℕ} {ω : Ω}
    (hg : (scanRun D n K).Good ω) (t : ℝ≥0) :
    ((scanRun D n K).globalData ω).driver t = D.driver.path t ω := by
  simp only [PhysicalNoiseData.globalData, hg, dite_true, ContinuousMap.coe_mk]
  rfl

theorem ScanProtocol.setup (P : ScanProtocol D ε) (ω : Ω) {n K : ℕ} (hg : (scanRun D n K).Good ω) :
    ScanSetup ((scanRun D n K).globalData ω) n K := by
  classical
  refine ⟨P.data, ?_, P.reads, P.focus_pause, P.action_pause, ?_⟩
  · intro t h _
    change (if (scanRun D n K).Good ω then scanRead n K t h else 0) = scanRead n K t h
    simp only [hg, ite_true]
  · rw [physicalGlobal_state_zero]
    change (D.start ω).val = 0
    rw [P.start ω]; rfl

theorem ScanProtocol.complete_run (P : ScanProtocol D ε) (n K : ℕ) :
    (scanRun D n K).EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  change ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt D.data.presence
    (presenceDifferential D.data r) {r | 0 ≤ r} r
  rw [P.data]
  intro r _
  simpa [scanData, presenceDifferential] using (hasFDerivAt_apply () r).hasFDerivWithinAt

/-- On the original-source tube every innovation of every run stays within b through 780. -/
theorem ScanProtocol.tube (P : ScanProtocol D ε) {n K : ℕ} {b : ℝ} (hb : 0 ≤ b) {ω : Ω}
    (hg : (scanRun D n K).Good ω) (htube : ω ∈ rawTube D.noise.brownian ε (780 : ℝ≥0) b) :
    ScanNoise ((scanRun D n K).globalData ω) b := by
  classical
  intro t ht c
  have hle : t.toNNReal ≤ (780 : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2)
  rw [scanRun_driver D hg]
  change |constantLoading D.noise.matrix D.noise.brownian t.toNNReal ω c| ≤ b
  rw [P.matrix]
  unfold constantLoading scanMatrix
  cases hs : scanSource c with
  | none => simp [hb]
  | some k =>
    simp only [Option.some.injEq]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simpa using (htube k t.toNNReal hle).le

theorem scan_bill_small :
    (2 : ℝ) * Fintype.card (Fin 24) * Real.exp (-(1 / 10 ^ 8 : ℝ) ^ 2 /
      (2 * (1 / 10 ^ 12 : ℝ) ^ 2 * ((780 : ℝ≥0) : ℝ))) ≤ 48 * Real.exp (-60000) := by
  simp only [Fintype.card_fin]
  rw [show ((780 : ℝ≥0) : ℝ) = 780 by norm_num]
  have h : -(1 / 10 ^ 8 : ℝ) ^ 2 / (2 * (1 / 10 ^ 12 : ℝ) ^ 2 * 780) ≤ -60000 := by
    norm_num
  have := Real.exp_le_exp.mpr h
  push_cast
  linarith

/-- All scan runs at once: on one measurable event of probability at least 1-48exp(-60000),
every run (every list length n and target position K) uses the original innovations, starts
empty, reads its own record, and stays in the box with every innovation within 10⁻⁸. -/
theorem scan_event (D : PhysicalBrownianData Ω 4 1 Unit Unit (Fin 24)) [IsProbabilityMeasure D.μ]
    {ε : Fin 24 → ℝ} (P : ScanProtocol D ε) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 48 * Real.exp (-60000) ≤ D.μ.real E ∧ ∀ ω ∈ E, ∀ n K : ℕ,
      (∀ t, ((scanRun D n K).globalData ω).driver t = D.driver.path t ω) ∧
      ScanSetup ((scanRun D n K).globalData ω) n K ∧
      ScanNoise ((scanRun D n K).globalData ω) (1 / 10 ^ 8) := by
  have hm : MeasurableSet {ω | ∀ n K : ℕ, (scanRun D n K).Good ω} := by
    have : {ω | ∀ n K : ℕ, (scanRun D n K).Good ω} =
        ⋂ n : ℕ, ⋂ K : ℕ, {ω | (scanRun D n K).Good ω} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun K ↦
      (D.filtration.le 0) _ (physicalBrownian_good_measurable (scanRun D n K))
  have hae : ∀ᵐ ω ∂D.μ, ω ∈ {ω | ∀ n K : ℕ, (scanRun D n K).Good ω} := by
    have : ∀ n K : ℕ, ∀ᵐ ω ∂D.μ, (scanRun D n K).Good ω := fun n K ↦
      physicalBrownian_good_ae (scanRun D n K)
    simpa only [mem_ofPred_eq, ae_all_iff] using this
  have hbill := finite_tube_failure_uniform D.noise.brownian P.sources.brownian ε P.ε_pos
    (1 / 10 ^ 12) (by norm_num) P.ε_le (780 : ℝ≥0) (by norm_num) (1 / 10 ^ 8) (by norm_num)
  obtain ⟨E, hE, hp, hs⟩ := measurable_success_core D.μ
    (rawTube D.noise.brownian ε (780 : ℝ≥0) (1 / 10 ^ 8)) _ hm hae _ hbill
  refine ⟨E, hE, by linarith [scan_bill_small], fun ω hω n K ↦ ?_⟩
  obtain ⟨htube, hg⟩ := hs hω
  exact ⟨scanRun_driver D (hg n K), P.setup ω (hg n K), P.tube (by norm_num) (hg n K) htube⟩

end
end MindFormal.A910SearchReturns
