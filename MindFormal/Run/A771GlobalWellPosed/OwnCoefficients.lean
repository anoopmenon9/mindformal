import MindFormal.Run.ClampExit
set_option linter.style.header false

/-!
02.12, G01: **the mind's own coefficients read along any process.** For a process `X` with
continuous paths, adapted to the ground's filtration, its two native records on the bridge's
horizon are read with the bridge's guards, scores and pauses (`ownRecs`). The world input along
its own action record and the pulse of its own focus record, both read after time zero, the input
clamped at the bridge's clamp, are progressive: up to a time `t` the strict past of the record is
that of its record on `[0, t]`, known at `t`, and the pulse at `t` reads only focus events at or
before `t` (`progressive_ownInput`, `progressive_ownPulse`). Their predictable versions, with the
state clamped to the bridge's ball, are the arguments of the mind's drift and amplitude
(`ownCoeff`): the coefficients of the mind's equation read at the process's own records. No stage,
solution or constructed run is used; this is a coefficient of any candidate process.
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)
  {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)

/-- 02.12: the two native records of a process on the bridge's horizon. -/
def ownRecs (ω : Ω) : ClockHistories N := procRecords M.reads M.pause M.pause_pos hX M.horizon ω

/-- 02.12: the world input along a process's own action record, read after time zero and clamped
at the bridge's clamp. -/
def ownInput : ℝ≥0 → Ω → Fin N → ℝ :=
  pieceInput M.world M.inputBound (fun _ ↦ 0) (ownRecs M hX)

/-- 02.12: the pulse of a process's own focus record, read after time zero. -/
def ownPulse : ℝ≥0 → Ω → Fin N → ℝ :=
  piecePulse (M.pause true) (fun _ ↦ 0) (ownRecs M hX)

theorem ownRecs_val (ω : Ω) (c : Bool) :
    (ownRecs M hX ω c).val = procRecord M.reads M.pause M.pause_pos hX M.horizon ω c := rfl

/-- The strict past of a record at a time is that of the record on `[0, min t H]`, at any time
`s ≤ t`. -/
theorem actionPast_procRecord_min {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) (c : Bool) :
    actionPast (s : ℝ) (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c) =
      actionPast (s : ℝ) (procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) ω c) := by
  rw [procRecord_le M.reads M.pause M.pause_pos hX (min_le_right t M.horizon)]
  by_cases htH : t ≤ M.horizon
  · refine (actionPast_censorHistory (pathRecord_chronological _ _ _ _ _ _) ?_).symm
    rw [min_eq_left htH]
    exact_mod_cast hst
  · rw [min_eq_right (le_of_not_ge htH)]
    congr 1
    refine Subtype.ext (funext fun j ↦ ?_)
    rw [censorHistory_val]
    split_ifs with hle
    · rfl
    · by_cases hf : SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j)
      · exact absurd (procRecord_slotTime_le M.reads M.pause M.pause_pos hX M.horizon ω c j hf)
          hle
      · exact (pathRecord_chronological _ _ _ _ _ _).2.2.2 j (not_not.mp hf)

/-- Censoring a history at `θ` leaves its pulse at every time up to `θ`. -/
theorem historyPulse_censorHistory {C : Type*} (ρ : ℝ) (h : FiniteActionHistory C)
    {θ : WithTop ℝ≥0} {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ θ) (hh : ChronologicalHistory h) :
    historyPulse ρ (censorHistory θ h) s = historyPulse ρ h s := by
  classical
  funext i
  have hiff : (∃ k, ((censorHistory θ h).val k).2 = Sum.inl i ∧ ((censorHistory θ h).val k).1 ≤ s ∧
      (s : ℝ) < ((censorHistory θ h).val k).1 + ρ) ↔
      (∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ s ∧ (s : ℝ) < (h.val k).1 + ρ) := by
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      rw [censorHistory_val] at h1 h2 h3
      split_ifs at h1 h2 h3 with hle
      · exact ⟨k, h1, h2, h3⟩
      · simp [emptyActionSlot] at h1
    · rintro ⟨k, h1, h2, h3⟩
      refine ⟨k, ?_⟩
      have h0 : 0 ≤ (h.val k).1 := hh.1 k i h1
      have hle : slotTime (h.val k) ≤ θ :=
        (WithTop.coe_le_coe.mpr ((Real.toNNReal_le_iff_le_coe).mpr h2)).trans hs
      rw [censorHistory_val, ite_eq_left hle]
      exact ⟨h1, h2, h3⟩
  unfold historyPulse
  split_ifs with H1 H2 H2
  · rfl
  · exact absurd (hiff.mp H1) H2
  · exact absurd (hiff.mpr H2) H1
  · rfl

/-- The pulse of a record at a time is that of the record on `[0, min t H]`, at any time
`s ≤ t`. -/
theorem historyPulse_procRecord_min {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    historyPulse (M.pause true) (procRecord M.reads M.pause M.pause_pos hX M.horizon ω true) s =
      historyPulse (M.pause true)
        (procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) ω true) s := by
  rw [procRecord_le M.reads M.pause M.pause_pos hX (min_le_right t M.horizon)]
  by_cases htH : t ≤ M.horizon
  · refine (historyPulse_censorHistory _ _ ?_ (pathRecord_chronological _ _ _ _ _ _)).symm
    rw [min_eq_left htH]
    exact_mod_cast hst
  · rw [min_eq_right (le_of_not_ge htH)]
    congr 1
    refine Subtype.ext (funext fun j ↦ ?_)
    rw [censorHistory_val]
    split_ifs with hle
    · rfl
    · by_cases hf : SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω true).val j)
      · exact absurd (procRecord_slotTime_le M.reads M.pause M.pause_pos hX M.horizon ω true j hf)
          hle
      · exact (pathRecord_chronological _ _ _ _ _ _).2.2.2 j (not_not.mp hf)

/-- After time zero is the stochastic interval `(0, t]` read on `[0, t]`. -/
theorem measurableSet_pos (t : ℝ≥0) :
    MeasurableSet[(inferInstance : MeasurableSpace (Set.Iic t)).prod (M.filtration t)]
      {p : Set.Iic t × Ω | ((fun _ : Ω ↦ (0 : WithTop ℝ≥0)) p.2) < ((p.1 : ℝ≥0) : WithTop ℝ≥0)} :=
  measurableSet_after (isStoppingTime_const M.filtration 0) t

variable (hXa : StronglyAdapted M.filtration X)

include hXa in
/-- **The world input along a process's own action record is progressive.** -/
theorem progressive_ownInput : Progressive M.filtration (ownInput M hX) := by
  intro t
  have hset := measurableSet_pos M t
  have hrec : Measurable[M.filtration t] fun ω ↦
      (⟨procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) ω false,
        pathRecord_chronological _ _ _ _ _ _⟩ :
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) :=
    ((measurable_procRecord M.reads M.pause M.pause_pos hXa hX (min t M.horizon) false).mono
      (M.filtration.mono (min_le_left t M.horizon)) le_rfl).subtype_mk
  have hprog := M.causal.history_progressive t
  have heq : (fun p : Set.Iic t × Ω ↦ ownInput M hX p.1 p.2) = fun p ↦
      if ((fun _ : Ω ↦ (0 : WithTop ℝ≥0)) p.2) < ((p.1 : ℝ≥0) : WithTop ℝ≥0) then
        clampBox M.inputBound (strictPastInput M.world ((p.1 : ℝ≥0) : ℝ)
          (procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) p.2 false) p.2) else 0 := by
    funext p
    simp only [ownInput, pieceInput]
    split_ifs with hlt
    · congr 1
      refine strictPastInput_causal _ _ _ _ _ ?_
      exact actionPast_procRecord_min M hX p.1.property p.2 false
    · rfl
  rw [heq]
  have hcl := (clampBox_lipschitz (I := Fin N) M.inputBound).continuous.measurable
  let : MeasurableSpace Ω := M.filtration t
  exact (Measurable.ite hset (hcl.comp
    (hprog.comp ((measurable_fst.prodMk (hrec.comp measurable_snd)).prodMk measurable_snd)))
    measurable_const).stronglyMeasurable

include hXa in
/-- **The pulse of a process's own focus record is progressive.** -/
theorem progressive_ownPulse : Progressive M.filtration (ownPulse M hX) := by
  intro t
  have hset := measurableSet_pos M t
  have hrec : Measurable[M.filtration t] fun ω ↦
      procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) ω true :=
    (measurable_procRecord M.reads M.pause M.pause_pos hXa hX (min t M.horizon) true).mono
      (M.filtration.mono (min_le_left t M.horizon)) le_rfl
  have heq : (fun p : Set.Iic t × Ω ↦ ownPulse M hX p.1 p.2) = fun p ↦
      if ((fun _ : Ω ↦ (0 : WithTop ℝ≥0)) p.2) < ((p.1 : ℝ≥0) : WithTop ℝ≥0) then
        historyPulse (M.pause true)
          (procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) p.2 true)
            ((p.1 : ℝ≥0) : ℝ) else 0 := by
    funext p
    simp only [ownPulse, piecePulse]
    split_ifs with hlt
    · rw [ownRecs_val]
      exact historyPulse_procRecord_min M hX p.1.property p.2
    · rfl
  rw [heq]
  have hpj := measurable_historyPulse_joint (N := N) (M.pause true)
  let : MeasurableSpace Ω := M.filtration t
  exact (Measurable.ite hset (hpj.comp
    ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (hrec.comp measurable_snd))) measurable_const).stronglyMeasurable

include hXa in
/-- **The arguments the mind's coefficients read along a process are predictable.** -/
theorem stronglyMeasurable_ownArgs (x : MindState (Fin N) n T Λ) :
    StronglyMeasurable[M.filtration.predictable]
      fun z ↦ M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) z x := by
  have hu := stronglyMeasurable_predVersion (progressive_ownInput M hX hXa)
    (norm_pieceInput_le M.world M.inputBound _ _) (measurable_pieceInput_time M.causal _ _ _)
  have hq := stronglyMeasurable_predVersion (progressive_ownPulse M hX hXa)
    (norm_piecePulse_le (M.pause true) _ _) (measurable_piecePulse_time (M.pause true) _ _)
  exact ((clampBox_lipschitz _).continuous.comp_stronglyMeasurable hu).prodMk
    (((clampBox_lipschitz _).continuous.comp_stronglyMeasurable hq).prodMk
      stronglyMeasurable_const)

/-- **02.12, G01: the mind's own coefficients along a process**: the mind's drift (on real
coordinates) and its amplitude, read at the predictable versions of the world input along the
process's own action record (clamped at the bridge's clamp) and of the pulse of its own focus
record, and at the state clamped to the bridge's ball. Lipschitz and bounded. -/
def ownCoeff : ItoFiltration.LocalCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J where
  drift z x := M.driftMap (M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) z x)
  amp z x := M.amp (M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) z x)
  drift_meas x := M.driftMap_regular.continuous.comp_stronglyMeasurable
    (stronglyMeasurable_ownArgs M hX hXa x)
  amp_meas x := M.amp_regular.continuous.comp_stronglyMeasurable
    (stronglyMeasurable_ownArgs M hX hXa x)
  lip _ := M.pieceLip
  drift_lip _ z := LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦
    (M.driftMap_lip.dist_le_mul _ (M.pieceArgs_mem _ _ z x) _ (M.pieceArgs_mem _ _ z y)).trans
      (mul_le_mul_of_nonneg_left (M.pieceArgs_dist _ _ z x y) M.pieceLip.coe_nonneg))
  amp_lip _ z := LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦
    (M.amp_lip.dist_le_mul _ (M.pieceArgs_mem _ _ z x) _ (M.pieceArgs_mem _ _ z y)).trans
      (mul_le_mul_of_nonneg_left (M.pieceArgs_dist _ _ z x y) M.pieceLip.coe_nonneg))
  K := M.pieceBound
  drift_growth z x := (M.driftMap_bound (M.pieceArgs_mem _ _ z x)).trans
    (le_mul_of_one_le_right M.pieceBound.coe_nonneg (le_add_of_nonneg_right (norm_nonneg x)))
  amp_growth z x := (M.amp_bound (M.pieceArgs_mem _ _ z x)).trans
    (le_mul_of_one_le_right M.pieceBound.coe_nonneg (le_add_of_nonneg_right (norm_nonneg x)))

/-! ### The exit of a process from the bridge's ball and clamp -/

/-- 02.12: the raw world input along a process's own action record. -/
def rawInput (s : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  strictPastInput M.world s (procRecord M.reads M.pause M.pause_pos hX M.horizon ω false) ω

theorem measurable_rawInput_time (ω : Ω) : Measurable fun s ↦ rawInput M hX s ω :=
  M.causal.joint.comp ((measurable_id.prodMk (measurable_const
    (a := (⟨procRecord M.reads M.pause M.pause_pos hX M.horizon ω false,
      pathRecord_chronological _ _ _ _ _ _⟩ :
        {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})))).prodMk
          (measurable_const (a := ω)))

include hXa in
/-- **The raw world input along a process's own action record is progressive.** -/
theorem progressive_rawInput : Progressive M.filtration (rawInput M hX) := by
  intro t
  have hrec : Measurable[M.filtration t] fun ω ↦
      (⟨procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) ω false,
        pathRecord_chronological _ _ _ _ _ _⟩ :
          {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) :=
    ((measurable_procRecord M.reads M.pause M.pause_pos hXa hX (min t M.horizon) false).mono
      (M.filtration.mono (min_le_left t M.horizon)) le_rfl).subtype_mk
  have hprog := M.causal.history_progressive t
  have heq : (fun p : Set.Iic t × Ω ↦ rawInput M hX p.1 p.2) = fun p ↦
      strictPastInput M.world ((p.1 : ℝ≥0) : ℝ)
        (procRecord M.reads M.pause M.pause_pos hX (min t M.horizon) p.2 false) p.2 := by
    funext p
    exact strictPastInput_causal _ _ _ _ _ (actionPast_procRecord_min M hX p.1.property p.2 false)
  change StronglyMeasurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (M.filtration t)]
    fun p : Set.Iic t × Ω ↦ rawInput M hX p.1 p.2
  rw [heq]
  let : MeasurableSpace Ω := M.filtration t
  exact (hprog.comp ((measurable_fst.prodMk (hrec.comp measurable_snd)).prodMk
    measurable_snd)).stronglyMeasurable

/-- 02.12: the clamp's excess along a process: one where its raw input exceeds the clamp. -/
def clampExcess (s : ℝ≥0) (ω : Ω) : ℝ :=
  if (M.inputBound : ℝ) < ‖rawInput M hX s ω‖ then 1 else 0

theorem clampExcess_nonneg (s : ℝ≥0) (ω : Ω) : 0 ≤ clampExcess M hX s ω := by
  unfold clampExcess
  split_ifs <;> norm_num

theorem norm_clampExcess_le (s : ℝ≥0) (ω : Ω) : ‖clampExcess M hX s ω‖ ≤ 1 := by
  unfold clampExcess
  split_ifs <;> norm_num

theorem measurable_clampExcess_time (ω : Ω) : Measurable fun s ↦ clampExcess M hX s ω :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_rawInput_time M hX ω).norm)
    measurable_const measurable_const

include hXa in
theorem progressive_clampExcess : Progressive M.filtration (clampExcess M hX) := by
  intro t
  have h := (progressive_rawInput M hX hXa t).measurable
  let : MeasurableSpace Ω := M.filtration t
  exact (Measurable.ite (measurableSet_lt measurable_const h.norm) measurable_const
    measurable_const).stronglyMeasurable

theorem continuous_clampRun (ω : Ω) : Continuous fun t ↦ runInt (clampExcess M hX) t ω :=
  continuous_runInt (norm_clampExcess_le M hX) (measurable_clampExcess_time M hX) ω

theorem integrableOn_clampExcess (ω : Ω) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ clampExcess M hX s ω) (Ioc 0 t) timeMeasure :=
  Measure.integrableOn_of_bounded (M := 1) (by
    rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
    (measurable_clampExcess_time M hX ω).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ norm_clampExcess_le M hX s ω)

theorem clampRun_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ runInt (clampExcess M hX) t ω :=
  setIntegral_nonneg measurableSet_Ioc fun s _ ↦ clampExcess_nonneg M hX s ω

theorem clampRun_mono {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    runInt (clampExcess M hX) s ω ≤ runInt (clampExcess M hX) t ω :=
  setIntegral_mono_set (integrableOn_clampExcess M hX ω t)
    (Eventually.of_forall fun r ↦ clampExcess_nonneg M hX r ω)
    (Eventually.of_forall (Ioc_subset_Ioc_right hst))

theorem clampRun_eq_zero_iff (t : ℝ≥0) (ω : Ω) :
    runInt (clampExcess M hX) t ω = 0 ↔ ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
      ‖rawInput M hX s ω‖ ≤ M.inputBound := by
  rw [runInt, setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun r ↦ clampExcess_nonneg M hX r ω) (integrableOn_clampExcess M hX ω t),
    EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  refine eventually_congr (Eventually.of_forall fun s ↦ imp_congr_right fun _ ↦ ?_)
  simp only [clampExcess, Pi.zero_apply]
  split_ifs with h
  · simp only [one_ne_zero, false_iff, not_le]
    exact h
  · simp only [true_iff]
    exact le_of_not_gt h

open Classical in
/-- 02.12: **the clamp's exit of a process**: the last time up to which its raw input stays within
the clamp at almost every time; infinite if it always does. -/
def clampExit (ω : Ω) : WithTop ℝ≥0 :=
  if ∃ t, runInt (clampExcess M hX) t ω ≠ 0 then
    ((sSup {t | runInt (clampExcess M hX) t ω = 0} : ℝ≥0) : WithTop ℝ≥0) else ⊤

theorem le_clampExit_iff {t : ℝ≥0} {ω : Ω} :
    (t : WithTop ℝ≥0) ≤ clampExit M hX ω ↔ runInt (clampExcess M hX) t ω = 0 := by
  classical
  unfold clampExit
  split_ifs with h
  · obtain ⟨t1, ht1⟩ := h
    set Z := {t | runInt (clampExcess M hX) t ω = 0}
    have hpos : 0 < runInt (clampExcess M hX) t1 ω :=
      lt_of_le_of_ne (clampRun_nonneg M hX t1 ω) (Ne.symm ht1)
    have hbdd : BddAbove Z := ⟨t1, fun t ht ↦ by
      by_contra hlt
      have := clampRun_mono M hX (not_le.mp hlt).le ω
      rw [show runInt (clampExcess M hX) t ω = 0 from ht] at this
      linarith⟩
    have h0 : (0 : ℝ≥0) ∈ Z := by
      change runInt (clampExcess M hX) 0 ω = 0
      simp [runInt]
    have hcl : IsClosed Z := isClosed_eq (continuous_clampRun M hX ω) continuous_const
    have hmem : sSup Z ∈ Z := hcl.csSup_mem ⟨0, h0⟩ hbdd
    rw [WithTop.coe_le_coe]
    constructor
    · intro hle
      exact le_antisymm ((clampRun_mono M hX hle ω).trans (le_of_eq hmem))
        (clampRun_nonneg M hX t ω)
    · exact fun ht ↦ le_csSup hbdd ht
  · push Not at h
    exact ⟨fun _ ↦ h t, fun _ ↦ le_top⟩

/-- **A time is at most a process's clamp exit exactly when its raw input stays within the clamp
at almost every earlier time.** -/
theorem le_clampExit_iff_input {t : ℝ≥0} {ω : Ω} :
    (t : WithTop ℝ≥0) ≤ clampExit M hX ω ↔ ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
      ‖rawInput M hX s ω‖ ≤ M.inputBound :=
  (le_clampExit_iff M hX).trans (clampRun_eq_zero_iff M hX t ω)

include hXa in
/-- **`[0, clamp's exit]` is predictable.** -/
theorem measurableSet_stopSet_clampExit :
    MeasurableSet[M.filtration.predictable] (ItoFiltration.stopSet (clampExit M hX)) := by
  have hA : StronglyMeasurable[M.filtration.predictable] fun z : ℝ≥0 × Ω ↦
      runInt (clampExcess M hX) z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (stronglyAdapted_runInt (progressive_clampExcess M hX hXa))
      fun ω _ ↦ (continuous_clampRun M hX ω).continuousWithinAt
  have he : ItoFiltration.stopSet (clampExit M hX) =
      {z | runInt (clampExcess M hX) z.1 z.2 = 0} := by
    ext z
    exact le_clampExit_iff M hX
  rw [he]
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  exact hA.measurableSet_eq_fun stronglyMeasurable_const

/-- 02.12: **a process's own exit**: the first time it reaches the bridge's radius, or its clamp's
exit, whichever is first. -/
def ownExit (ω : Ω) : WithTop ℝ≥0 :=
  min (exitTime X M.radius ω) (clampExit M hX ω)

include hXa in
theorem measurableSet_stopSet_ownExit :
    MeasurableSet[M.filtration.predictable] (ItoFiltration.stopSet (ownExit M hX)) := by
  have he : ItoFiltration.stopSet (ownExit M hX) = ItoFiltration.stopSet
      (exitTime X M.radius) ∩ ItoFiltration.stopSet (clampExit M hX) := by
    ext z
    change (z.1 : WithTop ℝ≥0) ≤ min (exitTime X M.radius z.2) (clampExit M hX z.2) ↔
      (z.1 : WithTop ℝ≥0) ≤ exitTime X M.radius z.2 ∧ (z.1 : WithTop ℝ≥0) ≤ clampExit M hX z.2
    exact le_min_iff
  rw [he]
  exact (ItoFiltration.measurableSet_stopSet (isStoppingTime_exitTime hXa hX M.radius)).inter
    (measurableSet_stopSet_clampExit M hX hXa)

end
end MindFormal.A771GlobalWellPosed
