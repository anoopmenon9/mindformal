import MindFormal.Run.A771GlobalWellPosed.Comparison
set_option linter.style.header false

/-!
02.12, G01: **the bridge's state solves the mind's equation on its own records.** At almost every
time of the horizon, the bridge's final coefficients read, at every state, exactly the arguments
the mind's own coefficients read along its final state: the stage whose piece is read accepted
every record of the final state before its next switch (`final_args_own`, the argument of
`drift_own_at` at every state, with both clamps kept). The final state solves its staged equation;
so, truncated at the bridge's radius and read through its clamp, it solves the equation of the
mind's own coefficients, from its start, at every time up to its exit from the ball
(`final_solvesOwn`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData MindFormal.ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- **The bridge's final coefficients are the mind's own coefficients along its final state**:
almost surely, at almost every time of the horizon, at every state. -/
theorem final_args_own :
    ∀ᵐ ω ∂M.μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 M.horizon)), ∀ x,
      M.finalStage.coeff.drift (s, ω) x =
          (ownCoeff M M.finalStage.cont M.finalStage.adapted).drift (s, ω) x ∧
        M.finalStage.coeff.amp (s, ω) x =
          (ownCoeff M M.finalStage.cont M.finalStage.adapted).amp (s, ω) x := by
  classical
  filter_upwards [M.ae_agree] with ω hag
  have hpv : ∀ k : ℕ, ∀ᵐ s : ℝ≥0 ∂timeMeasure,
      predVersion (pieceInput M.world M.inputBound (M.stage k).time (M.stage k).hist) (s, ω) =
        pieceInput M.world M.inputBound (M.stage k).time (M.stage k).hist s ω ∧
      predVersion (piecePulse (M.pause true) (M.stage k).time (M.stage k).hist) (s, ω) =
        piecePulse (M.pause true) (M.stage k).time (M.stage k).hist s ω := fun k ↦
    (ae_predVersion_eq (norm_pieceInput_le _ _ _ _) (measurable_pieceInput_time M.causal _ _ _)
      ω).and (ae_predVersion_eq (norm_piecePulse_le _ _ _) (measurable_piecePulse_time _ _ _) ω)
  have hown : ∀ᵐ s : ℝ≥0 ∂timeMeasure,
      predVersion (pieceInput M.world M.inputBound (fun _ ↦ 0)
          (ownRecs M M.finalStage.cont)) (s, ω) =
        pieceInput M.world M.inputBound (fun _ ↦ 0) (ownRecs M M.finalStage.cont) s ω ∧
      predVersion (piecePulse (M.pause true) (fun _ ↦ 0) (ownRecs M M.finalStage.cont)) (s, ω) =
        piecePulse (M.pause true) (fun _ ↦ 0) (ownRecs M M.finalStage.cont) s ω :=
    (ae_predVersion_eq (norm_pieceInput_le _ _ _ _) (measurable_pieceInput_time M.causal _ _ _)
      ω).and (ae_predVersion_eq (norm_piecePulse_le _ _ _) (measurable_piecePulse_time _ _ _) ω)
  have hpt : ∀ k : ℕ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, ((s : ℝ≥0) : WithTop ℝ≥0) ≠ (M.stage k).time ω := by
    intro k
    by_cases htop : (M.stage k).time ω = ⊤
    · exact Eventually.of_forall fun s ↦ by rw [htop]; exact WithTop.coe_ne_top
    · obtain ⟨θ0, hθ0⟩ := WithTop.ne_top_iff_exists.mp htop
      have hz : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ θ0 := by
        refine ae_iff.mpr ?_
        simpa using MathFin.ItoIntegralL2.timeMeasure_singleton θ0
      filter_upwards [hz] with s hs
      rw [← hθ0]
      exact fun h ↦ hs (WithTop.coe_injective h)
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [ae_all_iff.mpr hpv, hown, ae_all_iff.mpr hpt] with s hs1 hso hs2 hsI x
  have hs0 : 0 < s := hsI.1
  -- the stage whose piece the final coefficients read at `s`
  have hsK : (s : WithTop ℝ≥0) ≤ (M.stage (M.stages - 1 + 1)).time ω := by
    rw [show M.stages - 1 + 1 = M.stages by simp [stages]]
    rw [show (M.stage M.stages).time ω = ⊤ from finalStage_time hag]
    exact le_top
  have hex : ∃ k, (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω := ⟨_, hsK⟩
  have hk1 : (s : WithTop ℝ≥0) ≤ (M.stage (Nat.find hex + 1)).time ω := Nat.find_spec hex
  have hkK : Nat.find hex + 1 ≤ M.stages := by
    have := Nat.find_min' hex hsK
    have h1 : 1 ≤ M.stages := by simp [stages]
    omega
  have hk0 : (M.stage (Nat.find hex)).time ω < (s : WithTop ℝ≥0) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      change ((0 : ℝ≥0) : WithTop ℝ≥0) < s
      exact WithTop.coe_lt_coe.mpr hs0
    · have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hm
      exact not_le.mp hm
  set k := Nat.find hex
  have hlt : (s : WithTop ℝ≥0) < (M.stage (k + 1)).time ω := lt_of_le_of_ne hk1 (hs2 (k + 1))
  -- the stage's accepted records are the final state's records before its next switch
  have hstate := stage_state_eq hag hkK
  have hinv := stage_inv hag k
  have hacc1 : ∀ c j, SlotFull (((M.stage k).hist ω c).val.val j) →
      ((M.stage k).hist ω c).val.val j = (M.finalStage.records ω c).val j := by
    intro c j hf
    obtain ⟨h1, h2⟩ := hinv.1 c j hf
    rw [h1]
    have hf' : SlotFull (((M.stage k).records ω c).val j) := by rw [← h1]; exact hf
    have h2' : slotTime (((M.stage k).records ω c).val j) ≤ (M.stage (k + 1)).time ω := by
      rw [← h1]
      exact h2.trans ((M.stage k).le_next ω)
    exact (M.records_transfer (M.stage k).cont M.finalStage.cont hstate c j hf' h2').symm
  have hacc2 : ∀ c j, SlotFull ((M.finalStage.records ω c).val j) →
      slotTime ((M.finalStage.records ω c).val j) < (M.stage (k + 1)).time ω →
        SlotFull (((M.stage k).hist ω c).val.val j) := by
    intro c j hf hlt'
    have htr : ((M.stage k).records ω c).val j = (M.finalStage.records ω c).val j :=
      M.records_transfer M.finalStage.cont (M.stage k).cont (fun t ht ↦ (hstate t ht).symm) c j
        hf hlt'.le
    have hf' : SlotFull (((M.stage k).records ω c).val j) := by rw [htr]; exact hf
    have hlt'' : slotTime (((M.stage k).records ω c).val j) < (M.stage k).next.time ω := by
      rw [htr]
      exact hlt'
    exact (M.stage k).accepted hinv c j hf' hlt''
  have hpast : actionPast s ((M.stage k).hist ω false).val =
      actionPast s (M.finalStage.records ω false) :=
    actionPast_eq_of_accept ((M.stage k).hist ω false).property
      (pathRecord_chronological _ _ _ _ _ _) (hacc1 false) (hacc2 false) hk1
  have hpulse : historyPulse (M.pause true) ((M.stage k).hist ω true).val s =
      historyPulse (M.pause true) (M.finalStage.records ω true) s :=
    historyPulse_eq_of_accept (pathRecord_chronological _ _ _ _ _ _) (hacc1 true) (hacc2 true)
      _ hlt
  -- the piece read at `s` and the mind's own coefficients read the same arguments
  have hargs : M.pieceArgs (M.stage k).time (M.stage k).hist (s, ω) x =
      M.pieceArgs (fun _ ↦ 0) (ownRecs M M.finalStage.cont) (s, ω) x := by
    obtain ⟨hu, hq⟩ := hs1 k
    obtain ⟨hu', hq'⟩ := hso
    simp only [pieceArgs]
    rw [hu, hq, hu', hq']
    have h0s : ((fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ω) < (s : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.mpr hs0
    simp only [pieceInput, piecePulse, ite_eq_left hk0, ite_eq_left h0s]
    have hin : strictPastInput M.world s ((M.stage k).hist ω false).val ω =
        strictPastInput M.world s ((ownRecs M M.finalStage.cont ω) false).val ω := by
      simp only [strictPastInput, hpast]
      rfl
    rw [hin, hpulse]
    rfl
  refine ⟨?_, ?_⟩
  · change (M.stage M.stages).coeff.drift (s, ω) x = M.driftMap _
    rw [stage_coeff_eq hkK hk1, stage_coeff_piece k hk0, hargs]
  · change (M.stage M.stages).coeff.amp (s, ω) x = M.amp _
    rw [stage_amp_eq hkK hk1, stage_amp_piece k hk0, hargs]

/-- **At the activity floor, the bridge's state starts at its start.** -/
theorem final_start (hM : M.ranges = floorRanges) :
    ∀ᵐ ω ∂M.μ, M.finalStage.state 0 ω = (M.start ω).val := by
  obtain ⟨-, -, hm, heq⟩ := M.finalStage.sol
  filter_upwards [heq, M.finalStage.coeff.continuous_freePath (μ := M.μ) (T := M.horizon)
    M.brownian (fun ω ↦ (M.start ω).val) (hm.toLp _)] with ω h hc
  rw [h 0]
  change reflectPath M.ranges.pathReflection M.horizon _ 0 = _
  rw [reflectPath_of_continuous _ _ hc, hM, floorRanges_pathReflection]
  have hpt : horizonPoint M.horizon 0 = ⟨0, le_rfl, M.horizon.coe_nonneg⟩ := by
    simp [horizonPoint]
  change productReflection mindFloor _ _ = _
  rw [hpt, productReflection_initial M.horizon.coe_nonneg]
  · change M.finalStage.coeff.freePath M.sources (fun ω ↦ (M.start ω).val) (hm.toLp _)
      (Real.toNNReal 0) ω = _
    simp only [Real.toNNReal_zero, LocalCoeff.freePath, driftPath, min_eq_left zero_le,
      Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero,
      (itoVecCont_spec M.brownian M.horizon _).2.1]
    exact add_zero _
  · intro i hi
    change 0 ≤ M.finalStage.coeff.freePath M.sources (fun ω ↦ (M.start ω).val) (hm.toLp _)
      (Real.toNNReal 0) ω i
    simp only [Real.toNNReal_zero, LocalCoeff.freePath, driftPath, min_eq_left zero_le,
      Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero,
      (itoVecCont_spec M.brownian M.horizon _).2.1]
    change 0 ≤ (M.start ω).val i + 0
    rw [add_zero]
    cases i with
    | inl _ => simp [mindFloor] at hi
    | inr i =>
      cases i with
      | inl i => exact (M.start ω).property.1 i
      | inr i => cases i <;> simp [mindFloor] at hi

/-- **02.12, G01: the bridge's final state solves the mind's equation on its own records**, from
its start, at the activity floor. -/
theorem final_solvesOwn (hM : M.ranges = floorRanges) :
    SolvesOwn M.finalStage.cont M.finalStage.adapted (fun ω ↦ (M.start ω).val) := by
  refine ⟨final_start M hM, ?_⟩
  obtain ⟨-, -, hm, heq⟩ := M.finalStage.coeff.isSolutionUntil_truncate M.brownian
    M.ranges.pathReflection M.finalStage.sol M.radius
    (isStoppingTime_exitTime M.finalStage.adapted M.finalStage.cont M.radius) (fun _ ↦ le_rfl)
  have h1 := solPath_congr_coeff (B := M.sources) (M.finalStage.coeff.truncate M.radius)
    ((ownCoeff M M.finalStage.cont M.finalStage.adapted).truncate M.radius)
    M.ranges.pathReflection (fun ω ↦ (M.start ω).val) (hm.toLp _) (by
      filter_upwards [final_args_own M] with ω hω
      filter_upwards [hω] with s hs x
      exact ⟨(hs (clampBox M.radius x)).1, (hs (clampBox M.radius x)).2⟩)
  have h2 := truncate_solPath_clamp (B := M.sources)
    (ownCoeff M M.finalStage.cont M.finalStage.adapted)
    M.ranges.pathReflection (fun ω ↦ (M.start ω).val) M.radius M.finalStage.cont
    M.finalStage.adapted hm
  filter_upwards [heq, h1, h2] with ω he e1 e2 t ht _
  rw [he t (ht.trans (min_le_left _ _)), e1 t, e2 t]
  rfl

end
end MindFormal.A771GlobalWellPosed
