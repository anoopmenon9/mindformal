import MindFormal.Run.StateOwn
set_option linter.style.header false

/-!
02.12: **the clamp's exit, and two truncations agreeing up to the smaller exit.** The world input
along the state's own action record is progressive: up to a time, the record's strict past is that
of its record on the shorter horizon, known then (`progressive_ownInput`). Its excess over the
clamp (one where the input exceeds the clamp, zero elsewhere) has a running integral that is
continuous, adapted and nondecreasing; the clamp's exit is the last time it is zero
(`clampExit`): a time is at most the exit exactly when the input stays within the clamp at almost
every earlier time (`le_clampExit_iff_input`). The exit need not be a stopping time (the input is
only progressive), but `[0, exit]` is the zero set of a continuous adapted process, hence
predictable. The truncation's exit is the earlier of the radius's exit and the clamp's
(`ownExit`). Two truncations, the second at a radius and a clamp no smaller, agree up to the first's
exit (`state_retrunc_exit`): stage by stage, up to that exit the piece read at a time sees the same
input under both clamps at almost every earlier time, so the two clamped input versions agree, and
`state_agree_until` closes. Up to the first's exit the two world inputs agree too, and the first's
exit is at most the second's (`ownExit_le_retrunc`).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- **Censoring a history at `θ` leaves its strict past at every time up to `θ`.** -/
theorem actionPast_censorHistory {C : Type*} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) {θ : WithTop ℝ≥0} {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ θ) :
    actionPast s (censorHistory θ h) = actionPast s h := by
  classical
  refine actionPast_eq_of_accept (censorHistory_chronological θ hh) hh (fun j hf ↦ ?_)
    (fun j hf hlt ↦ ?_) hs
  · rw [censorHistory_val] at hf ⊢
    split_ifs at hf ⊢ with hle
    · rfl
    · exact absurd hf (by simp [SlotFull, emptyActionSlot])
  · rw [censorHistory_val, ite_eq_left hlt.le]
    exact hf

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-! ### The world input along the state's own action record -/

/-- The world input along the final state's own action record is measurable in time. -/
theorem measurable_ownInput_time (ω : Ω) :
    Measurable fun s : ℝ≥0 ↦ strictPastInput M.world s (M.finalStage.records ω false) ω :=
  M.causal.joint.comp ((measurable_id.prodMk (measurable_const
    (a := (⟨M.finalStage.records ω false, pathRecord_chronological _ _ _ _ _ _⟩ :
      {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})))).prodMk
        (measurable_const (a := ω)))

/-- **The world input along the final state's own action record is progressive**: up to a time
`t`, the strict past of the record is that of the record on `[0, t ∧ H]`, known at `t`. -/
theorem progressive_ownInput :
    Progressive M.filtration fun s ω ↦
      strictPastInput M.world s (M.finalStage.records ω false) ω := by
  intro t
  have hrec : Measurable[M.filtration t] fun ω ↦
      (⟨procRecord M.reads M.pause M.pause_pos M.finalStage.cont (min t M.horizon) ω false,
        pathRecord_chronological _ _ _ _ _ _⟩ :
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) :=
    ((measurable_procRecord M.reads M.pause M.pause_pos M.finalStage.adapted
      M.finalStage.cont (min t M.horizon) false).mono (M.filtration.mono (min_le_left t M.horizon))
        le_rfl).subtype_mk
  have heq : (fun p : Set.Iic t × Ω ↦
      strictPastInput M.world ((p.1 : ℝ≥0) : ℝ) (M.finalStage.records p.2 false) p.2) =
      fun p ↦ strictPastInput M.world ((p.1 : ℝ≥0) : ℝ)
        (procRecord M.reads M.pause M.pause_pos M.finalStage.cont (min t M.horizon) p.2 false)
          p.2 := by
    funext p
    refine strictPastInput_causal _ _ _ _ _ ?_
    rw [procRecord_le M.reads M.pause M.pause_pos M.finalStage.cont (min_le_right t M.horizon)]
    by_cases htH : t ≤ M.horizon
    · refine (actionPast_censorHistory (pathRecord_chronological _ _ _ _ _ _) ?_).symm
      rw [min_eq_left htH]
      exact_mod_cast p.1.2
    · rw [min_eq_right (le_of_not_ge htH)]
      congr 1
      refine Subtype.ext (funext fun j ↦ ?_)
      rw [censorHistory_val]
      split_ifs with hle
      · rfl
      · by_cases hf : SlotFull ((M.finalStage.records p.2 false).val j)
        · exact absurd (procRecord_slotTime_le M.reads M.pause M.pause_pos M.finalStage.cont
            M.horizon p.2 false j hf) hle
        · exact (pathRecord_chronological _ _ _ _ _ _).2.2.2 j (not_not.mp hf)
  have hprog := M.causal.history_progressive t
  change StronglyMeasurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (M.filtration t)]
    fun p : Set.Iic t × Ω ↦
      strictPastInput M.world ((p.1 : ℝ≥0) : ℝ) (M.finalStage.records p.2 false) p.2
  rw [heq]
  let : MeasurableSpace Ω := M.filtration t
  exact (hprog.comp ((measurable_fst.prodMk (hrec.comp measurable_snd)).prodMk
    measurable_snd)).stronglyMeasurable

/-! ### The clamp's exit -/

/-- 02.12: **the clamp's excess**: one where the world input along the state's own action record
exceeds the clamp, zero elsewhere. -/
def clampExcess (s : ℝ≥0) (ω : Ω) : ℝ :=
  if (M.inputBound : ℝ) < ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ then 1 else 0

theorem clampExcess_nonneg (s : ℝ≥0) (ω : Ω) : 0 ≤ M.clampExcess s ω := by
  unfold clampExcess
  split_ifs <;> norm_num

theorem norm_clampExcess_le (s : ℝ≥0) (ω : Ω) : ‖M.clampExcess s ω‖ ≤ 1 := by
  unfold clampExcess
  split_ifs <;> norm_num

theorem measurable_clampExcess_time (ω : Ω) : Measurable fun s ↦ M.clampExcess s ω :=
  Measurable.ite (measurableSet_lt measurable_const (M.measurable_ownInput_time ω).norm)
    measurable_const measurable_const

theorem progressive_clampExcess : Progressive M.filtration M.clampExcess := by
  intro t
  have h := (M.progressive_ownInput t).measurable
  let : MeasurableSpace Ω := M.filtration t
  exact (Measurable.ite (measurableSet_lt measurable_const h.norm) measurable_const
    measurable_const).stronglyMeasurable

theorem continuous_clampRun (ω : Ω) : Continuous fun t ↦ runInt M.clampExcess t ω :=
  continuous_runInt M.norm_clampExcess_le M.measurable_clampExcess_time ω

theorem integrableOn_clampExcess (ω : Ω) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ M.clampExcess s ω) (Ioc 0 t) timeMeasure :=
  Measure.integrableOn_of_bounded (M := 1) (by
    rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (M.measurable_clampExcess_time ω).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ M.norm_clampExcess_le s ω)

theorem clampRun_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ runInt M.clampExcess t ω :=
  setIntegral_nonneg measurableSet_Ioc fun s _ ↦ M.clampExcess_nonneg s ω

theorem clampRun_mono {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    runInt M.clampExcess s ω ≤ runInt M.clampExcess t ω :=
  setIntegral_mono_set (M.integrableOn_clampExcess ω t)
    (Eventually.of_forall fun r ↦ M.clampExcess_nonneg r ω)
    (Eventually.of_forall (Ioc_subset_Ioc_right hst))

/-- The running excess is zero up to `t` exactly when the world input stays within the clamp at
almost every time of `(0, t]`. -/
theorem clampRun_eq_zero_iff (t : ℝ≥0) (ω : Ω) :
    runInt M.clampExcess t ω = 0 ↔ ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
      ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound := by
  rw [runInt, setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun r ↦ M.clampExcess_nonneg r ω) (M.integrableOn_clampExcess ω t),
    EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  refine eventually_congr (Eventually.of_forall fun s ↦ imp_congr_right fun _ ↦ ?_)
  simp only [clampExcess, Pi.zero_apply]
  split_ifs with h
  · simp only [one_ne_zero, false_iff, not_le]
    exact h
  · simp only [true_iff]
    exact le_of_not_gt h

open Classical in
/-- 02.12: **the clamp's exit**: the last time up to which the world input along the state's own
action record stays within the clamp at almost every time; infinite if it always does. -/
def clampExit (ω : Ω) : WithTop ℝ≥0 :=
  if ∃ t, runInt M.clampExcess t ω ≠ 0 then
    ((sSup {t | runInt M.clampExcess t ω = 0} : ℝ≥0) : WithTop ℝ≥0) else ⊤

/-- A time is at most the clamp's exit exactly when the running excess is zero there. -/
theorem le_clampExit_iff {t : ℝ≥0} {ω : Ω} :
    (t : WithTop ℝ≥0) ≤ M.clampExit ω ↔ runInt M.clampExcess t ω = 0 := by
  classical
  unfold clampExit
  split_ifs with h
  · obtain ⟨t1, ht1⟩ := h
    set Z := {t | runInt M.clampExcess t ω = 0}
    have hpos : 0 < runInt M.clampExcess t1 ω :=
      lt_of_le_of_ne (M.clampRun_nonneg t1 ω) (Ne.symm ht1)
    have hbdd : BddAbove Z := ⟨t1, fun t ht ↦ by
      by_contra hlt
      have := M.clampRun_mono (not_le.mp hlt).le ω
      rw [show runInt M.clampExcess t ω = 0 from ht] at this
      linarith⟩
    have h0 : (0 : ℝ≥0) ∈ Z := by
      change runInt M.clampExcess 0 ω = 0
      simp [runInt]
    have hcl : IsClosed Z := isClosed_eq (M.continuous_clampRun ω) continuous_const
    have hmem : sSup Z ∈ Z := hcl.csSup_mem ⟨0, h0⟩ hbdd
    rw [WithTop.coe_le_coe]
    constructor
    · intro hle
      exact le_antisymm ((M.clampRun_mono hle ω).trans (le_of_eq hmem)) (M.clampRun_nonneg t ω)
    · exact fun ht ↦ le_csSup hbdd ht
  · push Not at h
    exact ⟨fun _ ↦ h t, fun _ ↦ le_top⟩

/-- **A time is at most the clamp's exit exactly when the world input along the state's own action
record stays within the clamp at almost every earlier time.** -/
theorem le_clampExit_iff_input {t : ℝ≥0} {ω : Ω} :
    (t : WithTop ℝ≥0) ≤ M.clampExit ω ↔ ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
      ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound :=
  M.le_clampExit_iff.trans (M.clampRun_eq_zero_iff t ω)

/-- **`[0, clamp's exit]` is predictable**: it is the zero set of the running excess, continuous and
adapted. -/
theorem measurableSet_stopSet_clampExit :
    MeasurableSet[M.filtration.predictable] (ItoFiltration.stopSet M.clampExit) := by
  have hA : StronglyMeasurable[M.filtration.predictable] fun z : ℝ≥0 × Ω ↦
      runInt M.clampExcess z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (stronglyAdapted_runInt M.progressive_clampExcess)
      fun ω _ ↦ (M.continuous_clampRun ω).continuousWithinAt
  have he : ItoFiltration.stopSet M.clampExit = {z | runInt M.clampExcess z.1 z.2 = 0} := by
    ext z
    exact M.le_clampExit_iff
  rw [he]
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  exact hA.measurableSet_eq_fun stronglyMeasurable_const

/-- 02.12: **the truncation's exit**: the first time the state reaches the truncation radius, or
the clamp's exit, whichever is first. -/
def ownExit (ω : Ω) : WithTop ℝ≥0 :=
  min (exitTime M.finalStage.state M.radius ω) (M.clampExit ω)

theorem measurableSet_stopSet_ownExit :
    MeasurableSet[M.filtration.predictable] (ItoFiltration.stopSet M.ownExit) := by
  have he : ItoFiltration.stopSet M.ownExit = ItoFiltration.stopSet
      (exitTime M.finalStage.state M.radius) ∩ ItoFiltration.stopSet M.clampExit := by
    ext z
    change (z.1 : WithTop ℝ≥0) ≤ min (exitTime M.finalStage.state M.radius z.2) (M.clampExit z.2) ↔
      (z.1 : WithTop ℝ≥0) ≤ exitTime M.finalStage.state M.radius z.2 ∧
        (z.1 : WithTop ℝ≥0) ≤ M.clampExit z.2
    exact le_min_iff
  rw [he]
  exact (ItoFiltration.measurableSet_stopSet (isStoppingTime_exitTime M.finalStage.adapted
    M.finalStage.cont M.radius)).inter M.measurableSet_stopSet_clampExit

/-- **Up to the clamp's exit, the world input stays within the clamp at almost every time.** -/
theorem ae_input_le_of_le_clampExit (ω : Ω) : ∀ᵐ s : ℝ≥0 ∂timeMeasure,
    (s : WithTop ℝ≥0) ≤ M.clampExit ω →
      ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound := by
  have hz : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ 0 := by
    refine ae_iff.mpr ?_
    simpa using MathFin.ItoIntegralL2.timeMeasure_singleton 0
  rcases eq_or_ne (M.clampExit ω) ⊤ with htop | hne
  · have h : ∀ n : ℕ, ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 (n : ℝ≥0) →
        ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound :=
      fun n ↦ M.le_clampExit_iff_input.mp (by rw [htop]; exact le_top)
    filter_upwards [hz, ae_all_iff.mpr h] with s hs0 hs _
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact hs n ⟨pos_iff_ne_zero.mpr hs0, hn⟩
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
    filter_upwards [hz, M.le_clampExit_iff_input.mp (le_of_eq ha)] with s hs0 hs hsσ
    rw [← ha] at hsσ
    exact hs ⟨pos_iff_ne_zero.mpr hs0, WithTop.coe_le_coe.mp hsσ⟩

/-- **02.12, the bridge up to the truncation's exit**: at the activity floor, almost surely, up to
every time within the horizon and the truncation's exit, the state is physical and the run is the
state. -/
theorem run_is_state_exit (hM : M.ranges = floorRanges) : ∀ᵐ ω ∂M.μ, ∀ a ≤ M.horizon,
    (a : WithTop ℝ≥0) ≤ M.ownExit ω →
    ∀ t ≤ a, PhysicalMindState (M.finalStage.state t ω) ∧
      ((M.toNoiseData.globalData ω).path t).val = M.finalStage.state t ω := by
  have h := run_eq_state_on M.toNoiseData (by
      change M.ranges.pathReflection = _
      rw [hM, floorRanges_pathReflection]) (fun _ ↦ rfl)
    (fun s ω ↦ (s : WithTop ℝ≥0) ≤ M.ownExit ω) (by
      filter_upwards [M.drift_own_at] with ω hd
      filter_upwards [hd, M.ae_input_le_of_le_clampExit ω] with s hs hin h0 hsς
      exact hs h0 (norm_le_of_le_exitTime (M.finalStage.cont ω) h0 (hsς.trans (min_le_left _ _)))
        (hin (hsς.trans (min_le_right _ _))))
  filter_upwards [h] with ω hω a ha haς
  exact hω a ha fun s _ hs ↦ (WithTop.coe_le_coe.mpr hs).trans haς

/-! ### Two truncations agree up to the smaller exit -/

/-- **Before a stage's next switch, its accepted records have the strict past of the final state's
records.** -/
theorem stage_actionPast_eq {ω : Ω} (hag : ∀ k : ℕ, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω → (M.stage (k + 1)).state t ω =
      (M.stage k).state t ω) {k : ℕ} (hkK : k + 1 ≤ M.stages) (c : Bool) {s : ℝ≥0}
    (hk1 : (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω) :
    actionPast s ((M.stage k).hist ω c).val = actionPast s (M.finalStage.records ω c) := by
  have hstate := stage_state_eq hag hkK
  have hinv := stage_inv hag k
  have hacc1 : ∀ j, SlotFull (((M.stage k).hist ω c).val.val j) →
      ((M.stage k).hist ω c).val.val j = (M.finalStage.records ω c).val j := by
    intro j hf
    obtain ⟨h1, h2⟩ := hinv.1 c j hf
    rw [h1]
    have hf' : SlotFull (((M.stage k).records ω c).val j) := by rw [← h1]; exact hf
    have h2' : slotTime (((M.stage k).records ω c).val j) ≤ (M.stage (k + 1)).time ω := by
      rw [← h1]
      exact h2.trans ((M.stage k).le_next ω)
    exact (M.records_transfer (M.stage k).cont M.finalStage.cont hstate c j hf' h2').symm
  have hacc2 : ∀ j, SlotFull ((M.finalStage.records ω c).val j) →
      slotTime ((M.finalStage.records ω c).val j) < (M.stage (k + 1)).time ω →
        SlotFull (((M.stage k).hist ω c).val.val j) := by
    intro j hf hlt'
    have htr : ((M.stage k).records ω c).val j = (M.finalStage.records ω c).val j :=
      M.records_transfer M.finalStage.cont (M.stage k).cont (fun t ht ↦ (hstate t ht).symm) c j
        hf hlt'.le
    have hf' : SlotFull (((M.stage k).records ω c).val j) := by rw [htr]; exact hf
    have hlt'' : slotTime (((M.stage k).records ω c).val j) < (M.stage k).next.time ω := by
      rw [htr]
      exact hlt'
    exact (M.stage k).accepted hinv c j hf' hlt''
  exact actionPast_eq_of_accept ((M.stage k).hist ω c).property
    (pathRecord_chronological _ _ _ _ _ _) hacc1 hacc2 hk1

variable {M}

/-- **Up to the smaller exit, each stage's coefficients of two truncations agree**: for the same
mind truncated again at a radius and a clamp no smaller, wherever the stages agree up to the first
truncation's exit, the two truncations' coefficients of a stage agree along the first's state at
almost every positive time up to that exit and the stage's next switch. There the piece read sees
the world input within the smaller clamp at almost every earlier time, so the two clamped input
versions agree (`predVersion_congr_ae`) and the coefficients agree (`stage_coeff_retrunc`). -/
theorem coeff_retrunc_exit {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) (hMU : M.inputBound ≤ U) (k : ℕ)
    (hk : ∀ᵐ ω ∂M.μ, StagesAgree M (M.retrunc r hr U A hA) k ω (M.ownExit ω)) :
    ∀ᵐ ω ∂M.μ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s →
      (s : WithTop ℝ≥0) ≤ min (M.ownExit ω) ((M.stage (k + 1)).time ω) →
      ((M.retrunc r hr U A hA).stage k).coeff.drift (s, ω) ((M.stage k).state s ω) =
          (M.stage k).coeff.drift (s, ω) ((M.stage k).state s ω) ∧
        ((M.retrunc r hr U A hA).stage k).coeff.amp (s, ω) ((M.stage k).state s ω) =
          (M.stage k).coeff.amp (s, ω) ((M.stage k).state s ω) := by
  have hpv : ∀ᵐ ω ∂M.μ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, ∀ j : ℕ,
      predVersion (pieceInput M.world M.inputBound (M.stage j).time (M.stage j).hist) (s, ω) =
        pieceInput M.world M.inputBound (M.stage j).time (M.stage j).hist s ω :=
    Eventually.of_forall fun ω ↦ ae_all_iff.mpr fun j ↦
      ae_predVersion_eq (norm_pieceInput_le _ _ _ _) (measurable_pieceInput_time M.causal _ _ _) ω
  filter_upwards [hk, M.stage_state_final, M.ae_agree, hpv] with ω hAg hf hag hpvω
  filter_upwards [hpvω] with s hpvs hs0 hsρ
  have hsς : (s : WithTop ℝ≥0) ≤ M.ownExit ω := hsρ.trans (min_le_left _ _)
  have hs1 : (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω := hsρ.trans (min_le_right _ _)
  have hx : ‖(M.stage k).state s ω‖ ≤ M.radius := by
    rw [hf k s hs1]
    exact norm_le_of_le_exitTime (M.finalStage.cont ω) hs0 (hsς.trans (min_le_left _ _))
  have hinput := M.le_clampExit_iff_input.mp (hsς.trans (min_le_right _ _))
  refine stage_coeff_retrunc hMr k hAg hs0 hsς hs1 (fun j _ hθj hsj ↦ ?_) hx
  have hjK : j + 1 ≤ M.stages := by
    by_contra hcon
    have hle := M.stage_time_mono (show M.stages ≤ j by omega) ω
    rw [show (M.stage M.stages).time ω = ⊤ from finalStage_time hag] at hle
    exact absurd ((top_le_iff.mp hle) ▸ hθj) (not_lt.mpr le_top)
  have hu : ∀ᵐ v ∂timeMeasure, v ∈ Ioc 0 s →
      pieceInput M.world M.inputBound (M.stage j).time (M.stage j).hist v ω =
        pieceInput M.world U (M.stage j).time (M.stage j).hist v ω := by
    filter_upwards [hinput] with v hv hvI
    simp only [pieceInput]
    split_ifs with hθv
    · have hpast := M.stage_actionPast_eq hag hjK false
        ((WithTop.coe_le_coe.mpr hvI.2).trans hsj)
      have hraw : strictPastInput M.world v ((M.stage j).hist ω false).val ω =
          strictPastInput M.world v (M.finalStage.records ω false) ω := by
        simp only [strictPastInput, hpast]
      rw [hraw]
      have hb := hv hvI
      rw [clampBox_of_mem (mem_closedBall_zero_iff.mpr hb),
        clampBox_of_mem (mem_closedBall_zero_iff.mpr (hb.trans (by exact_mod_cast hMU)))]
    · rfl
  have hpveq := predVersion_congr_ae hu (le_refl s)
  have hbound : ‖predVersion (pieceInput M.world M.inputBound (M.stage j).time (M.stage j).hist)
      (s, ω)‖ ≤ M.inputBound := by
    rw [hpvs j]
    exact norm_pieceInput_le _ _ _ _ _ _
  rw [← hpveq,
    clampBox_of_mem (mem_closedBall_zero_iff.mpr (hbound.trans (by exact_mod_cast hMU))),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hbound)]

/-- **02.12: two truncations agree up to the smaller exit.** For the same mind truncated again at a
radius and a clamp no smaller, with any allowances, almost surely the stages agree up to the first
truncation's exit and the two final states agree at every time up to it; the exit is not a
stopping time, but `[0, exit]` is predictable (`state_agree_until`). -/
theorem state_retrunc_exit {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) (hMU : M.inputBound ≤ U) :
    ∀ᵐ ω ∂M.μ, (∀ k, StagesAgree M (M.retrunc r hr U A hA) k ω (M.ownExit ω)) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ M.ownExit ω →
        (M.retrunc r hr U A hA).finalStage.state t ω = M.finalStage.state t ω :=
  state_agree_until M.ownExit M.measurableSet_stopSet_ownExit (coeff_retrunc_exit hMr hMU)

/-- **Up to the smaller exit, the two truncations' final amplitudes agree along the state**: almost
surely, at almost every positive time up to the first truncation's exit, the second's final
amplitude at the first's state is the first's. -/
theorem amp_retrunc_exit {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) (hMU : M.inputBound ≤ U) :
    ∀ᵐ ω ∂M.μ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s → (s : WithTop ℝ≥0) ≤ M.ownExit ω →
      (M.retrunc r hr U A hA).finalStage.coeff.amp (s, ω) (M.finalStage.state s ω) =
        M.finalStage.coeff.amp (s, ω) (M.finalStage.state s ω) := by
  have hst := state_retrunc_exit (hr := hr) (A := A) (hA := hA) hMr hMU
  have hk := coeff_retrunc_exit (hr := hr) (A := A) (hA := hA) hMr hMU M.stages (by
    filter_upwards [hst] with ω hω using hω.1 M.stages)
  filter_upwards [hk, M.ae_agree] with ω hω hag
  filter_upwards [hω] with s hs hs0 hsς
  have htop : (M.stage (M.stages + 1)).time ω = ⊤ :=
    top_le_iff.mp ((finalStage_time hag).symm.le.trans (M.stage_time_mono (Nat.le_succ _) ω))
  exact (hs hs0 (le_min hsς (htop ▸ le_top))).2

/-- **Up to the smaller exit, the two truncations' world inputs agree**: almost surely, at every
time up to the first truncation's exit, the world input along the second's own action record is the
first's. -/
theorem ownInput_retrunc {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) (hMU : M.inputBound ≤ U) :
    ∀ᵐ ω ∂M.μ, ∀ v : ℝ≥0, (v : WithTop ℝ≥0) ≤ M.ownExit ω →
      strictPastInput M.world v ((M.retrunc r hr U A hA).finalStage.records ω false) ω =
        strictPastInput M.world v (M.finalStage.records ω false) ω := by
  filter_upwards [state_retrunc_exit (hr := hr) (A := A) (hA := hA) hMr hMU] with ω hω v hv
  refine strictPastInput_causal _ _ _ _ _ ?_
  have hc := M.censor_eq_of_agree M.finalStage.cont (M.retrunc r hr U A hA).finalStage.cont
    hω.2 le_rfl false
  have e1 := actionPast_censorHistory
    (h := (M.retrunc r hr U A hA).finalStage.records ω false)
    (pathRecord_chronological _ _ _ _ _ _) hv
  have e2 := actionPast_censorHistory (h := M.finalStage.records ω false)
    (pathRecord_chronological _ _ _ _ _ _) hv
  rw [← e1, ← e2]
  exact congrArg (actionPast v) hc

/-- **The first truncation's exit is at most the second's**: almost surely, up to the first's exit
the second's state is the first's, inside the smaller ball, and its world input the first's,
within the smaller clamp at almost every time. -/
theorem ownExit_le_retrunc {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) (hMU : M.inputBound ≤ U) :
    ∀ᵐ ω ∂M.μ, M.ownExit ω ≤ (M.retrunc r hr U A hA).ownExit ω := by
  set M' := M.retrunc r hr U A hA
  filter_upwards [state_retrunc_exit (hr := hr) (A := A) (hA := hA) hMr hMU,
    ownInput_retrunc (hr := hr) (A := A) (hA := hA) hMr hMU] with ω hω hin
  have hall : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ M.ownExit ω → (t : WithTop ℝ≥0) ≤ M'.ownExit ω := by
    intro t ht
    refine le_min ?_ ?_
    · by_contra hlt
      push Not at hlt
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      obtain ⟨u, hu, hR⟩ := (exitTime_le_iff (M'.finalStage.cont ω) a).mp (le_of_eq ha.symm)
      have hat : (a : WithTop ℝ≥0) < t := by rw [ha]; exact hlt
      have hut : (u : WithTop ℝ≥0) < M.ownExit ω :=
        lt_of_lt_of_le (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hu) hat) ht
      have hx := norm_lt_of_lt_exitTime (M.finalStage.cont ω) (hut.trans_le (min_le_left _ _))
      rw [hω.2 u hut.le] at hR
      have hRr : (M.radius : ℝ) ≤ r := by exact_mod_cast hMr
      change (r : ℝ) ≤ ‖M.finalStage.state u ω‖ at hR
      linarith
    · refine M'.le_clampExit_iff_input.mpr ?_
      filter_upwards [M.le_clampExit_iff_input.mp (ht.trans (min_le_right _ _))] with v hv hvI
      have hvς : (v : WithTop ℝ≥0) ≤ M.ownExit ω := (WithTop.coe_le_coe.mpr hvI.2).trans ht
      change ‖strictPastInput M.world v (M'.finalStage.records ω false) ω‖ ≤ U
      rw [hin v hvς]
      exact (hv hvI).trans (by exact_mod_cast hMU)
  by_cases htop : M.ownExit ω = ⊤
  · rw [htop]
    refine top_le_iff.mpr ?_
    by_contra hne
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
    have h1 := hall (a + 1) (by rw [htop]; exact le_top)
    rw [← ha, WithTop.coe_le_coe] at h1
    exact absurd h1 (not_le.mpr (lt_add_one a))
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← ha]
    exact hall a (by rw [ha])

end StateMindData

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- **02.12: up to the truncation's exit, the run is on its own noise**: almost surely, up to every
time within the horizon and the exit (the first time the state reaches the radius, or the clamp's
exit), the run is the mind's run on its own noise; the world input need stay within the clamp only
at almost every time. -/
theorem onOwnNoise_of_exit : ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
    (t : WithTop ℝ≥0) ≤ E.bridge.ownExit ω → E.OnOwnNoise ω t := by
  filter_upwards [E.bridge.run_is_state_exit rfl, E.bridge.amp_own_at] with ω hrun hamp t ht htς
  refine ⟨hrun t ht htς, ?_⟩
  filter_upwards [hamp, E.bridge.ae_input_le_of_le_clampExit ω] with s hs hin hsI
  have hsς : (s : WithTop ℝ≥0) ≤ E.bridge.ownExit ω := (WithTop.coe_le_coe.mpr hsI.2).trans htς
  change E.bridge.finalStage.coeff.amp (s, ω) _ = _
  rw [hs hsI.1 (norm_le_of_le_exitTime (E.bridge.finalStage.cont ω) hsI.1
    (hsς.trans (min_le_left _ _))) (hin (hsς.trans (min_le_right _ _)))]
  refine extendedAmplitude_eq E.mind ((hrun t ht htς) s hsI.2).1 ?_ fun i ↦ ?_
  · exact E.world.nonnegative ω _ (pathRecord_chronological _ _ _ _ _ _) s s.coe_nonneg
  · change historyPulse _ _ _ i ∈ _
    unfold historyPulse
    split_ifs <;> simp

end StateExperiment

end
end MindFormal
