import MindFormal.Run.A910SearchReturns.CueQuery
import MindFormal.Example.A908NativePairs.ResponsiveNative
import MindFormal.Run.EvaluatedGlobalRun
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Tools.CompanionNoisePilot.FiniteTube
import MindFormal.Tools.CompanionNoisePilot.MeasurableCore
set_option linter.style.header false
set_option linter.style.longLine false

/-! The 11.6 cue family on the primitive stochastic data: one admitted
instance with eight original independent Brownian sources (every activity,
relation and value coordinate its own, positive amplitudes at most 10⁻¹⁰;
traces carry none), the empty start, and two synchronously coupled runs
that differ only in the world's query (the cue at 1, or at 1/2500). -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot MindFormal.A908NativePairs
open scoped NNReal

/-- The empty physical start: no activity, trace, link or value. -/
def cueStartPhys : PhysicalState 2 1 Unit Unit :=
  ⟨0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

theorem cueSched_measurable (κ : ℝ) : Measurable (cueSched κ) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold cueSched
  refine Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The family's primitive protocol. -/
structure CueProtocol (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (ε : Fin 8 → ℝ) :
    Prop where
  data : D.data = cueData
  reads : D.reads = cueReads
  focus_pause : D.pause true = 1
  action_pause : D.pause false = 1
  matrix : D.noise.matrix = respMatrix ε
  ε_pos : ∀ j, 0 < ε j
  ε_le : ∀ j, ε j ≤ 1 / 10 ^ 10
  start : ∀ ω, D.start ω = cueStartPhys
  sources : BrownianFiltration D.μ D.filtration D.noise.brownian

/-- The run whose world co-presents, blanks, and then presents the cue at κ ∈ [0,1];
everything else (instance, noise, start, reads, clocks) is D's. -/
def cueRun (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) (κ : ℝ) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) :
    PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8) :=
  { D with
    world := fun t _ _ ↦ cueSched κ t
    causal := {
      joint := (cueSched_measurable κ).comp
        (measurable_coe_nnreal_real.comp measurable_fst.fst)
      history_progressive := fun _ ↦ (cueSched_measurable κ).comp
        (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
      common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
        ⟨1, zero_le_one, fun t _ ↦ by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
          have hb := cueSched_bounds hκ hκ1 t i
          change ‖cueSched κ t i‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2⟩ }
    nonnegative := fun _ _ _ t _ i ↦ (cueSched_bounds hκ hκ1 t i).1 }

variable {D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)} {ε : Fin 8 → ℝ}

/-- On its good event each run's driver is the original noise driver of D. -/
theorem cueRun_driver (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1) {ω : Ω} (hg : (cueRun D κ hκ hκ1).Good ω) (t : ℝ≥0) :
    ((cueRun D κ hκ hκ1).globalData ω).driver t = D.driver.path t ω := by
  simp only [PhysicalNoiseData.globalData, hg, dite_true, ContinuousMap.coe_mk]
  rfl

theorem CueProtocol.setup (P : CueProtocol D ε) (ω : Ω) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hg : (cueRun D κ hκ hκ1).Good ω) :
    CueSetup ((cueRun D κ hκ hκ1).globalData ω) κ := by
  classical
  refine ⟨P.data, ?_, P.reads, ?_, hκ, hκ1⟩
  · intro t ht
    change (if (cueRun D κ hκ hκ1).Good ω then cueSched κ (max t 0) else 0) = cueSched κ t
    rw [max_eq_left ht]; simp only [hg, ite_true]
  · rw [physicalGlobal_state_zero]
    change (D.start ω).val = 0
    rw [P.start ω]; rfl

theorem CueProtocol.complete_run (P : CueProtocol D ε) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (cueRun D κ hκ hκ1).EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  change ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt D.data.presence
    (presenceDifferential D.data r) {r | 0 ≤ r} r
  rw [P.data]
  intro r _
  simpa [cueData, presenceDifferential] using (hasFDerivAt_apply () r).hasFDerivWithinAt

/-- On the original-source tube every innovation of either run stays within b through 218. -/
theorem CueProtocol.tube (P : CueProtocol D ε) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {b : ℝ}
    (hb : 0 ≤ b) {ω : Ω} (hg : (cueRun D κ hκ hκ1).Good ω)
    (htube : ω ∈ rawTube D.noise.brownian ε (218 : ℝ≥0) b) :
    CueNoise ((cueRun D κ hκ hκ1).globalData ω) b := by
  classical
  intro t ht c
  have hle : t.toNNReal ≤ (218 : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2)
  rw [cueRun_driver D hκ hκ1 hg]
  change |constantLoading D.noise.matrix D.noise.brownian t.toNNReal ω c| ≤ b
  rw [P.matrix]
  unfold constantLoading respMatrix
  cases hs : respSource c with
  | none => simp [hb]
  | some k =>
    simp only [Option.some.injEq]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simpa using (htube k t.toNNReal hle).le

theorem cue_bill_small :
    (2 : ℝ) * Fintype.card (Fin 8) * Real.exp (-(1 / 10 ^ 7 : ℝ) ^ 2 /
      (2 * (1 / 10 ^ 10 : ℝ) ^ 2 * ((218 : ℝ≥0) : ℝ))) ≤ 16 * Real.exp (-2000) := by
  simp only [Fintype.card_fin]
  rw [show ((218 : ℝ≥0) : ℝ) = 218 by norm_num]
  have h : -(1 / 10 ^ 7 : ℝ) ^ 2 / (2 * (1 / 10 ^ 10 : ℝ) ^ 2 * 218) ≤ -2000 := by
    norm_num
  have := Real.exp_le_exp.mpr h
  push_cast
  linarith

/-- The two coupled native runs: on one measurable event of probability at least
1-16exp(-2000), both runs use the original innovations, never focus, and
every one of their facts below holds. -/
theorem cue_native (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : CueProtocol D ε) :
    (cueRun D 1 zero_le_one le_rfl).EvaluatedCompleteRun ∧
    (cueRun D (1 / 2500) (by norm_num) (by norm_num)).EvaluatedCompleteRun ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - 16 * Real.exp (-2000) ≤ D.μ.real E ∧ ∀ ω ∈ E,
      let R := (cueRun D 1 zero_le_one le_rfl).globalData ω
      let F := (cueRun D (1 / 2500) (by norm_num) (by norm_num)).globalData ω
      (∀ t, R.driver t = D.driver.path t ω) ∧ (∀ t, F.driver t = D.driver.path t ω) ∧
      R.state 0 = 0 ∧ F.state 0 = 0 ∧
      (∀ t, 0 ≤ t → R.input t = cueSched 1 t) ∧ (∀ t, 0 ≤ t → F.input t = cueSched (1 / 2500) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 218, R.pulse t = 0 ∧ F.pulse t = 0) ∧
      (∀ t ∈ Icc (200 : ℝ) 218, ∀ i j, 13 / 20000 ≤ mindRelation (R.state t) i j ∧
        13 / 20000 ≤ mindRelation (F.state t) i j) ∧
      mindActivity (R.state 212) 1 < 1 / 20000 ∧ 1 / 12000 ≤ mindActivity (R.state 218) 1 ∧
      93 / 200 ≤ mindActivity (R.state 218) 0 ∧
      (∀ t ∈ Icc (212 : ℝ) 218, mindActivity (F.state t) 1 < 1 / 20000) ∧
      3 / 10000 ≤ mindActivity (F.state 218) 0 := by
  have h1 : (0 : ℝ) ≤ 1 / 2500 := by norm_num
  have h2 : (1 / 2500 : ℝ) ≤ 1 := by norm_num
  let Rd := cueRun D 1 zero_le_one le_rfl
  let Fd := cueRun D (1 / 2500) h1 h2
  have hmR : MeasurableSet {ω | Rd.Good ω} := (D.filtration.le 0) _ (physicalBrownian_good_measurable Rd)
  have hmF : MeasurableSet {ω | Fd.Good ω} := (D.filtration.le 0) _ (physicalBrownian_good_measurable Fd)
  have hae : ∀ᵐ ω ∂D.μ, ω ∈ {ω | Rd.Good ω} ∩ {ω | Fd.Good ω} := by
    filter_upwards [physicalBrownian_good_ae Rd, physicalBrownian_good_ae Fd] with ω hR hF
    exact ⟨hR, hF⟩
  have hbill := finite_tube_failure_uniform D.noise.brownian P.sources.brownian ε P.ε_pos
    (1 / 10 ^ 10) (by norm_num) P.ε_le (218 : ℝ≥0) (by norm_num) (1 / 10 ^ 7) (by norm_num)
  obtain ⟨E, hE, hp, hs⟩ := measurable_success_core D.μ
    (rawTube D.noise.brownian ε (218 : ℝ≥0) (1 / 10 ^ 7)) ({ω | Rd.Good ω} ∩ {ω | Fd.Good ω})
    (hmR.inter hmF) hae _ hbill
  refine ⟨P.complete_run zero_le_one le_rfl, P.complete_run h1 h2, E, hE,
    by linarith [cue_bill_small], fun ω hω ↦ ?_⟩
  obtain ⟨htube, hgR, hgF⟩ := hs hω
  have SR := P.setup ω zero_le_one le_rfl hgR
  have SF := P.setup ω h1 h2 hgF
  have nR := P.tube zero_le_one le_rfl (by norm_num) hgR htube
  have nF := P.tube h1 h2 (by norm_num) hgF htube
  have hb : (1 / 10 ^ 7 : ℝ) ≤ 1 / 10 ^ 7 := le_rfl
  refine ⟨cueRun_driver D zero_le_one le_rfl hgR, cueRun_driver D h1 h2 hgF, SR.start, SF.start,
    SR.input, SF.input, fun t ht ↦ ⟨SR.pulse0 nR hb t ht, SF.pulse0 nF hb t ht⟩,
    fun t ht i j ↦ ⟨SR.link_learned nR hb i j ht, SF.link_learned nF hb i j ht⟩, ?_,
    SR.strong_recruits nR hb rfl, SR.strong_cue_activity nR hb rfl ⟨by norm_num, le_rfl⟩,
    fun t ht ↦ SF.weak_leaves_below nF hb rfl ht, SF.weak_cue_aware nF hb rfl⟩
  have := SR.query_entry nR hb 1
  linarith

end
end MindFormal.A910SearchReturns
