import MindFormal.Run.StatePieces
set_option linter.style.header false

/-!
02.12: **the bridge.** The admitted mind's run, with noise that depends on the state, is the state
of the case `stateCase` for coefficients switched at the state's own native events. The switching
is built in stages. Stage `0` reads the empty histories. Stage `k + 1` takes the state of stage
`k`, finds its first native event not yet accepted (a stopping time, never before the current
switch), accepts its records up to that time (known there), and switches its coefficients there to
the piece that reads them (`switchAt`); before the switch the two stages' states agree. Each stage
with a new event accepts at least one more record, and the count caps bound the records, so after
`2 (⌊H/ρ₀⌋ + ⌊H/ρ₁⌋ + 1) + 1` stages none remain: the last stage's coefficients read, between
consecutive switches, exactly its own records. Before the state leaves the ball of the truncation
radius and its world input leaves the clamp, its drift is therefore the mind's drift at its own
native records. The state is reflected at the declared ranges (`StateMindData.ranges`): the floor
`0` on every activity and any further floors and caps. At the activity floor alone
(`floorRanges`, whose reflection is the floor's, `floorRanges_pathReflection`) `run_eq_state_on`
makes the run the state, with the state's noise its own; the trace rows carry no noise.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)


/-! ### Histories that accept a record's early slots -/

section Accept

variable {C : Type*}

/-- If every full slot of `h` is a slot of `r`, and every full slot of `r` before `b` is full in
`h`, the two histories have the same strict past at every time up to `b`. -/
theorem actionPast_eq_of_accept {h r : FiniteActionHistory C} (hh : ChronologicalHistory h)
    (hr : ChronologicalHistory r) {b : WithTop ℝ≥0}
    (h1 : ∀ j, SlotFull (h.val j) → h.val j = r.val j)
    (h2 : ∀ j, SlotFull (r.val j) → slotTime (r.val j) < b → SlotFull (h.val j))
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ b) : actionPast s h = actionPast s r := by
  apply Subtype.ext
  funext j
  simp only [actionPast]
  by_cases hf : SlotFull (h.val j)
  · rw [h1 j hf]
  · have he : h.val j = emptyActionSlot C := hh.2.2.2 j (by
      simp only [SlotFull, ne_eq, not_not] at hf
      exact hf)
    rw [he]
    by_cases hfr : SlotFull (r.val j)
    · by_cases hlt : (r.val j).1 < s
      · exfalso
        obtain ⟨c, hc⟩ : ∃ c, (r.val j).2 = Sum.inl c := by
          rcases hrj : (r.val j).2 with c | u
          · exact ⟨c, rfl⟩
          · exact absurd hrj hfr
        have h0 : 0 ≤ (r.val j).1 := hr.1 j c hc
        have hst : slotTime (r.val j) < b := by
          refine lt_of_lt_of_le ?_ hs
          exact WithTop.coe_lt_coe.mpr ((Real.toNNReal_lt_iff_lt_coe h0).mpr hlt)
        exact hf (h2 j hfr hst)
      · rw [ite_eq_right hlt]
        split_ifs <;> rfl
    · have he' : r.val j = emptyActionSlot C := hr.2.2.2 j (by
        simp only [SlotFull, ne_eq, not_not] at hfr
        exact hfr)
      rw [he']

/-- Under the same acceptance, the two histories have the same pulse before `b`. -/
theorem historyPulse_eq_of_accept {h r : FiniteActionHistory C} (hr : ChronologicalHistory r)
    {b : WithTop ℝ≥0}
    (h1 : ∀ j, SlotFull (h.val j) → h.val j = r.val j)
    (h2 : ∀ j, SlotFull (r.val j) → slotTime (r.val j) < b → SlotFull (h.val j))
    (ρ : ℝ) {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < b) :
    historyPulse ρ h s = historyPulse ρ r s := by
  funext i
  have hiff : (∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ s ∧ (s : ℝ) < (h.val k).1 + ρ) ↔
      (∃ k, (r.val k).2 = Sum.inl i ∧ (r.val k).1 ≤ s ∧ (s : ℝ) < (r.val k).1 + ρ) := by
    constructor
    · rintro ⟨k, hk1, hk2, hk3⟩
      have hf : SlotFull (h.val k) := by simp [SlotFull, hk1]
      rw [h1 k hf] at hk1 hk2 hk3
      exact ⟨k, hk1, hk2, hk3⟩
    · rintro ⟨k, hk1, hk2, hk3⟩
      have hf : SlotFull (r.val k) := by simp [SlotFull, hk1]
      have h0 : 0 ≤ (r.val k).1 := hr.1 k i hk1
      have hst : slotTime (r.val k) < b :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr ((Real.toNNReal_le_iff_le_coe).mpr hk2)) hs
      have hfh := h2 k hf hst
      rw [← h1 k hfh] at hk1 hk2 hk3
      exact ⟨k, hk1, hk2, hk3⟩
  unfold historyPulse
  split_ifs with H1 H2 H2
  · rfl
  · exact absurd (hiff.mp H1) H2
  · exact absurd (hiff.mpr H2) H1
  · rfl

end Accept

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

instance : IsProbabilityMeasure M.μ := M.probability

/-- 02.12: the reflected equation at the declared ranges, from the run's start, with coefficients
`c`. -/
def noiseOf (c : ItoFiltration.LocalCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J) :
    ItoFiltration.StateNoise M.μ M.filtration (CoordinateIndex (Fin N) n T Λ) J where
  probability := M.probability
  sources := M.sources
  brownian := M.brownian
  null := M.complete
  coeff := c
  reflect := M.ranges.pathReflection
  start ω := (M.start ω).val
  start_measurable := M.start_measurable.stronglyMeasurable
  start_sq := M.start_sq
  horizon := M.horizon
  radius := M.radius
  radius_pos := M.radius_pos
  allow := M.allow
  allow_pos := M.allow_pos

/-- The count cap: no clock has a full slot at or beyond this index on the horizon. -/
def cap : ℕ := ⌊(M.horizon : ℝ) / M.pause false⌋₊ + ⌊(M.horizon : ℝ) / M.pause true⌋₊ + 1

theorem lt_cap (c : Bool) : ⌊(M.horizon : ℝ) / M.pause c⌋₊ < M.cap := by
  unfold cap
  cases c <;> omega

/-- **02.12: a stage of the switching**: the current switch, a stopping time; the records
accepted there, known there; and the coefficients. -/
structure Stage where
  time : Ω → WithTop ℝ≥0
  stop : IsStoppingTime M.filtration time
  hist : Ω → ClockHistories N
  known : KnownAt M.filtration time (emptyClocks N) hist
  coeff : ItoFiltration.LocalCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J

variable {M}

/-- The state of a stage. -/
def Stage.state (st : M.Stage) : ℝ≥0 → Ω → MindState (Fin N) n T Λ := (M.noiseOf st.coeff).state

theorem Stage.sol (st : M.Stage) :
    st.coeff.IsSolution (μ := M.μ) (T := M.horizon) M.sources M.ranges.pathReflection
      (fun ω ↦ (M.start ω).val) st.state :=
  (M.noiseOf st.coeff).state_spec.1

theorem Stage.cont (st : M.Stage) (ω : Ω) : Continuous fun t ↦ st.state t ω :=
  st.sol.1 ω

theorem Stage.adapted (st : M.Stage) : StronglyAdapted M.filtration st.state :=
  st.sol.2.1

/-- The records of a stage's state on the horizon. -/
def Stage.records (st : M.Stage) (ω : Ω) (c : Bool) : FiniteActionHistory (Fin N) :=
  procRecord M.reads M.pause M.pause_pos st.cont M.horizon ω c

/-- The next switch of a stage. -/
def Stage.nextTime (st : M.Stage) : Ω → WithTop ℝ≥0 :=
  stepTime M.reads M.pause M.pause_pos st.cont M.horizon M.cap st.time st.hist

theorem Stage.nextTime_stop (st : M.Stage) : IsStoppingTime M.filtration st.nextTime :=
  isStoppingTime_stepTime M.reads M.pause M.pause_pos st.adapted st.cont M.horizon M.cap st.stop
    st.known

/-- The records accepted at the next switch. -/
def Stage.nextHist (st : M.Stage) : Ω → ClockHistories N :=
  stepHist M.reads M.pause M.pause_pos st.cont M.horizon M.cap st.time st.hist

theorem Stage.nextHist_known (st : M.Stage) :
    KnownAt M.filtration st.nextTime (emptyClocks N) st.nextHist :=
  knownAt_stepHist M.reads M.pause M.pause_pos st.adapted st.cont M.horizon M.cap st.stop st.known

variable (M)

/-- Stage `0`: switched at time `0`, reading the empty histories. -/
def baseStage : M.Stage where
  time _ := 0
  stop := isStoppingTime_const _ 0
  hist _ := emptyClocks N
  known := knownAt_const _ _
  coeff := M.piece (isStoppingTime_const _ 0) (knownAt_const _ _)

variable {M}

/-- **The next stage**: switched at the next switch to the piece reading the records accepted
there. -/
def Stage.next (st : M.Stage) : M.Stage where
  time := st.nextTime
  stop := st.nextTime_stop
  hist := st.nextHist
  known := st.nextHist_known
  coeff := st.coeff.switchAt (M.piece st.nextTime_stop st.nextHist_known) st.nextTime_stop

variable (M)

/-- The stages. -/
def stage : ℕ → M.Stage
  | 0 => M.baseStage
  | k + 1 => (stage k).next

theorem stage_succ (k : ℕ) : M.stage (k + 1) = (M.stage k).next := rfl

variable {M}

theorem Stage.le_next (st : M.Stage) (ω : Ω) : st.time ω ≤ st.next.time ω :=
  le_max_left _ _

/-- Up to the next switch, the next stage's coefficients are the stage's. -/
theorem Stage.next_coeff_of_le (st : M.Stage) {s : ℝ≥0} {ω : Ω}
    (hs : (s : WithTop ℝ≥0) ≤ st.next.time ω) (x : MindState (Fin N) n T Λ) :
    st.next.coeff.drift (s, ω) x = st.coeff.drift (s, ω) x ∧
      st.next.coeff.amp (s, ω) x = st.coeff.amp (s, ω) x := by
  have hm : (s, ω) ∈ ItoFiltration.stopSet st.nextTime := hs
  simp [Stage.next, ItoFiltration.LocalCoeff.switchAt, hm]

/-- After the switch, the next stage's coefficients are its piece's. -/
theorem Stage.next_coeff_of_lt (st : M.Stage) {s : ℝ≥0} {ω : Ω}
    (hs : st.next.time ω < (s : WithTop ℝ≥0)) (x : MindState (Fin N) n T Λ) :
    st.next.coeff.drift (s, ω) x = M.driftMap (M.pieceArgs st.next.time st.next.hist (s, ω) x) := by
  have hm : (s, ω) ∉ ItoFiltration.stopSet st.nextTime := not_le.mpr hs
  simp [Stage.next, ItoFiltration.LocalCoeff.switchAt, hm, piece]

/-- **Before the next switch the two stages' states agree**, almost surely. -/
theorem Stage.next_agree (st : M.Stage) :
    ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ st.next.time ω →
      st.next.state t ω = st.state t ω := by
  exact st.next.coeff.eq_of_agree_until M.brownian M.ranges.pathReflection M.complete
    st.nextTime_stop st.coeff st.next.sol st.sol
    (Eventually.of_forall fun ω s _ hs ↦ st.next_coeff_of_le hs _)

/-! ### The invariant of the stages -/

variable (M) in
/-- Records are local in the state: where two processes agree up to `θ`, their full slots at or
before `θ` agree. -/
theorem records_transfer {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hX' : ∀ ω, Continuous fun t ↦ X' t ω) {ω : Ω}
    {θ : WithTop ℝ≥0} (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ θ → X' t ω = X t ω) (c : Bool)
    (j : ℕ) (hf : SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j))
    (hθ : slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) ≤ θ) :
    (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c).val j
      = (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j := by
  obtain ⟨p, -, hv, -, hpH⟩ := pathRecord_full M.reads M.pause M.pause_pos M.horizon.property
    (processPath hX M.horizon ω) c j hf
  change (pathRecord M.reads M.pause M.pause_pos M.horizon.property
    (processPath hX' M.horizon ω) c).val j = (pathRecord M.reads M.pause M.pause_pos
      M.horizon.property (processPath hX M.horizon ω) c).val j
  change slotTime ((pathRecord M.reads M.pause M.pause_pos M.horizon.property
    (processPath hX M.horizon ω) c).val j) ≤ θ at hθ
  rw [hv] at hθ
  induction θ using WithTop.recTopCoe with
  | top =>
    refine pathRecord_transfer M.reads M.pause M.pause_pos M.horizon.property
      (processPath hX M.horizon ω) (processPath hX' M.horizon ω) (a := M.horizon)
      (fun t _ ↦ (hag _ le_top).symm) c j hf ?_
    rw [hv]
    exact hpH
  | coe θ0 =>
    refine pathRecord_transfer M.reads M.pause M.pause_pos M.horizon.property
      (processPath hX M.horizon ω) (processPath hX' M.horizon ω) (a := θ0)
      (fun t ht ↦ (hag _ (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht))).symm)
      c j hf ?_
    rw [hv]
    exact Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp hθ)

/-- **The invariant of a stage**: every accepted record is a record of the stage's own state, at
or before the switch; and every record of its state before the switch is accepted. -/
def Stage.Inv (st : M.Stage) (ω : Ω) : Prop :=
  (∀ c j, SlotFull ((st.hist ω c).val.val j) →
    (st.hist ω c).val.val j = (st.records ω c).val j ∧
      slotTime ((st.hist ω c).val.val j) ≤ st.time ω) ∧
  (∀ c j, SlotFull ((st.records ω c).val j) → slotTime ((st.records ω c).val j) < st.time ω →
    SlotFull ((st.hist ω c).val.val j))

variable (M) in
theorem baseStage_inv (ω : Ω) : M.baseStage.Inv ω := by
  refine ⟨fun c j h ↦ ?_, fun c j _ h ↦ ?_⟩
  · exact absurd h (by simp [baseStage, emptyClocks, emptyHistory, SlotFull, emptyActionSlot])
  · exact absurd h (not_lt.mpr zero_le)

theorem Stage.nextHist_val (st : M.Stage) (ω : Ω) (c : Bool) (j : ℕ) :
    (st.next.hist ω c).val.val j = if slotTime ((st.records ω c).val j) ≤ st.next.time ω
      then (st.records ω c).val j else emptyActionSlot (Fin N) :=
  censorHistory_val _ _ j

/-- **The invariant passes to the next stage** wherever the two stages' states agree up to the
next switch. -/
theorem Stage.next_inv (st : M.Stage) {ω : Ω}
    (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ st.next.time ω → st.next.state t ω = st.state t ω) :
    st.next.Inv ω := by
  refine ⟨fun c j hf ↦ ?_, fun c j hf hlt ↦ ?_⟩
  · rw [st.nextHist_val] at hf ⊢
    split_ifs at hf ⊢ with hle
    · exact ⟨(M.records_transfer st.cont st.next.cont hag c j hf hle).symm, hle⟩
    · exact absurd hf (by simp [SlotFull, emptyActionSlot])
  · have htr : (st.records ω c).val j = (st.next.records ω c).val j :=
      M.records_transfer st.next.cont st.cont (fun t ht ↦ (hag t ht).symm) c j hf hlt.le
    rw [st.nextHist_val, htr, ite_eq_left hlt.le]
    exact hf

/-- **Every record of a stage's state before the next switch is accepted.** -/
theorem Stage.accepted (st : M.Stage) {ω : Ω} (hinv : st.Inv ω) (c : Bool) (j : ℕ)
    (hf : SlotFull ((st.records ω c).val j))
    (hlt : slotTime ((st.records ω c).val j) < st.next.time ω) :
    SlotFull ((st.hist ω c).val.val j) := by
  classical
  by_cases h1 : slotTime ((st.records ω c).val j) < st.time ω
  · exact hinv.2 c j hf h1
  · by_contra hn
    have hj : j < M.cap := (pathRecord_full_index M.reads M.pause M.pause_pos M.horizon.property
      _ c j hf).trans_lt (M.lt_cap c)
    have hfirst : firstNew M.cap (procRecords M.reads M.pause M.pause_pos st.cont M.horizon ω)
        (st.hist ω) ≤ slotTime ((st.records ω c).val j) := by
      unfold firstNew
      refine (Finset.inf_le (b := (c, j)) (by simp [hj])).trans (le_of_eq ?_)
      exact ite_eq_left ⟨hf, hn⟩
    have : st.next.time ω ≤ slotTime ((st.records ω c).val j) :=
      max_le (not_lt.mp h1) hfirst
    exact absurd hlt (not_lt.mpr this)

open Classical in
/-- The number of accepted records within the cap. -/
def Stage.accCount (st : M.Stage) (ω : Ω) : ℕ :=
  ((Finset.univ ×ˢ Finset.range M.cap).filter fun cj : Bool × ℕ ↦
    SlotFull ((st.hist ω cj.1).val.val cj.2)).card

theorem Stage.accCount_le (st : M.Stage) (ω : Ω) : st.accCount ω ≤ 2 * M.cap := by
  classical
  unfold accCount
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  simp [Finset.card_product]

/-- **A stage with a new record accepts one more.** -/
theorem Stage.accCount_lt (st : M.Stage) {ω : Ω} (hinv : st.Inv ω)
    (hne : firstNew M.cap (procRecords M.reads M.pause M.pause_pos st.cont M.horizon ω)
      (st.hist ω) ≠ ⊤) :
    st.accCount ω < st.next.accCount ω := by
  classical
  unfold accCount
  refine Finset.card_lt_card ⟨fun cj hcj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hcj ⊢
    refine ⟨hcj.1, ?_⟩
    obtain ⟨h1, h2⟩ := hinv.1 cj.1 cj.2 hcj.2
    rw [st.nextHist_val, ite_eq_left ((h1 ▸ h2).trans (st.le_next ω))]
    exact h1 ▸ hcj.2
  · have hs : (Finset.univ ×ˢ Finset.range M.cap).Nonempty :=
      ⟨(false, 0), by simp [cap]⟩
    obtain ⟨⟨c, j⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf _ hs fun cj : Bool × ℕ ↦
      if SlotFull (((procRecords M.reads M.pause M.pause_pos st.cont M.horizon ω) cj.1).val.val
          cj.2) ∧ ¬ SlotFull ((st.hist ω cj.1).val.val cj.2)
      then slotTime (((procRecords M.reads M.pause M.pause_pos st.cont M.horizon ω) cj.1).val.val
        cj.2) else ⊤
    have hfn : firstNew M.cap (procRecords M.reads M.pause M.pause_pos st.cont M.horizon ω)
        (st.hist ω) = _ := heq
    simp only at hfn
    split_ifs at hfn with hcond
    · have hle : slotTime ((st.records ω c).val j) ≤ st.next.time ω := by
        change _ ≤ max _ _
        rw [show firstNew M.cap (procRecords M.reads M.pause M.pause_pos st.cont M.horizon ω)
          (st.hist ω) = slotTime ((st.records ω c).val j) from hfn]
        exact le_max_right _ _
      have hin : (c, j) ∈ (Finset.univ ×ˢ Finset.range M.cap).filter fun cj : Bool × ℕ ↦
          SlotFull ((st.next.hist ω cj.1).val.val cj.2) := by
        simp only [Finset.mem_filter]
        refine ⟨hmem, ?_⟩
        rw [st.nextHist_val, ite_eq_left hle]
        exact hcond.1
      have := hsub hin
      simp only [Finset.mem_filter] at this
      exact hcond.2 this.2
    · exact hne hfn

theorem Stage.next_time_top (st : M.Stage) {ω : Ω}
    (h : firstNew M.cap (procRecords M.reads M.pause M.pause_pos st.cont M.horizon ω)
      (st.hist ω) = ⊤) : st.next.time ω = ⊤ := by
  change max _ _ = ⊤
  rw [h]
  exact max_eq_right le_top

/-! ### The stages together -/

variable (M)

/-- The number of stages: one more than the records the count caps allow. -/
def stages : ℕ := 2 * M.cap + 1

/-- The final stage. -/
def finalStage : M.Stage := M.stage M.stages

theorem stage_time_mono {k m : ℕ} (hkm : k ≤ m) (ω : Ω) :
    (M.stage k).time ω ≤ (M.stage m).time ω := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans ((M.stage m).le_next ω)

/-- Almost surely, every stage agrees with the next up to the next switch. -/
theorem ae_agree : ∀ᵐ ω ∂M.μ, ∀ k : ℕ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω →
    (M.stage (k + 1)).state t ω = (M.stage k).state t ω :=
  ae_all_iff.mpr fun k ↦ (M.stage k).next_agree

variable {M}

theorem stage_inv {ω : Ω} (hag : ∀ k : ℕ, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω → (M.stage (k + 1)).state t ω =
      (M.stage k).state t ω) (k : ℕ) : (M.stage k).Inv ω := by
  cases k with
  | zero => exact M.baseStage_inv ω
  | succ k => exact (M.stage k).next_inv (hag k)

/-- A later stage agrees with an earlier one up to the earlier one's next switch. -/
theorem stage_state_eq {ω : Ω} (hag : ∀ k : ℕ, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω → (M.stage (k + 1)).state t ω =
      (M.stage k).state t ω) {k m : ℕ} (hkm : k + 1 ≤ m) :
    ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω →
      (M.stage m).state t ω = (M.stage k).state t ω := by
  induction m, hkm using Nat.le_induction with
  | base => exact hag k
  | succ m hm ih =>
    intro t ht
    rw [hag m t (ht.trans (M.stage_time_mono (by omega) ω)), ih t ht]

/-- A later stage's coefficients are an earlier one's up to the earlier one's next switch. -/
theorem stage_coeff_eq {ω : Ω} {k m : ℕ} (hkm : k + 1 ≤ m) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω) (x : MindState (Fin N) n T Λ) :
    (M.stage m).coeff.drift (s, ω) x = (M.stage k).coeff.drift (s, ω) x := by
  induction m, hkm using Nat.le_induction with
  | base => exact ((M.stage k).next_coeff_of_le hs x).1
  | succ m hm ih =>
    rw [← ih]
    exact ((M.stage m).next_coeff_of_le (hs.trans (M.stage_time_mono (m := m + 1) (by omega) ω))
      x).1

/-- After its switch, a stage's coefficients are its piece's. -/
theorem stage_coeff_piece {ω : Ω} (k : ℕ) {s : ℝ≥0} (hs : (M.stage k).time ω < (s : WithTop ℝ≥0))
    (x : MindState (Fin N) n T Λ) :
    (M.stage k).coeff.drift (s, ω) x =
      M.driftMap (M.pieceArgs (M.stage k).time (M.stage k).hist (s, ω) x) := by
  cases k with
  | zero => rfl
  | succ k => exact (M.stage k).next_coeff_of_lt hs x

/-- **The switching ends**: on the agreement event, the final stage's switch is at infinity. -/
theorem finalStage_time {ω : Ω} (hag : ∀ k : ℕ, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω → (M.stage (k + 1)).state t ω =
      (M.stage k).state t ω) : M.finalStage.time ω = ⊤ := by
  by_contra hne
  have hall : ∀ k < M.stages, firstNew M.cap
      (procRecords M.reads M.pause M.pause_pos (M.stage k).cont M.horizon ω)
      ((M.stage k).hist ω) ≠ ⊤ := by
    intro k hk htop
    have h1 := (M.stage k).next_time_top htop
    have h2 := M.stage_time_mono (show k + 1 ≤ M.stages by omega) ω
    rw [show (M.stage (k + 1)).time ω = ⊤ from h1] at h2
    exact hne (top_le_iff.mp h2)
  have hcount : ∀ k ≤ M.stages, k ≤ (M.stage k).accCount ω := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (by omega)).trans_lt ((M.stage k).accCount_lt (stage_inv hag k) (hall k (by omega)))
  have := (hcount M.stages le_rfl).trans ((M.stage M.stages).accCount_le ω)
  simp [stages] at this

theorem stage_amp_trace (k : ℕ) (z : ℝ≥0 × Ω) (x : MindState (Fin N) n T Λ) (i : Fin N) (l : Λ)
    (j : J) : (M.stage k).coeff.amp z x (.inr (.inr (.inr (i, l)))) j = 0 := by
  classical
  induction k with
  | zero => exact congrFun (M.amp_trace _ i l) j
  | succ k ih =>
    change (if z ∈ ItoFiltration.stopSet (M.stage k).nextTime then (M.stage k).coeff.amp z x
      else M.amp (M.pieceArgs (M.stage k).nextTime (M.stage k).nextHist z x))
        (.inr (.inr (.inr (i, l)))) j = 0
    split_ifs
    · exact ih
    · exact congrFun (M.amp_trace _ i l) j

variable (M)

/-- **02.12: the run's data in the state-dependent case**: the run, reflected at the activity floor,
from the bridge's start, driven by the noise of the bridge's state (reflected at the declared
ranges, its coefficients switched by the stages at the state's native events); the noise loads no
trace row. -/
def toNoiseData :
    PhysicalNoiseData Ω N n T Λ J
      (ItoFiltration.stateCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  μ := M.μ
  filtration := M.filtration
  complete := M.complete
  data := M.data
  regular := M.regular
  rate_nonneg := M.rate_nonneg
  start := M.start
  start_measurable := M.start_measurable
  noise := M.noiseOf M.finalStage.coeff
  trace_zero t z i l := (M.noiseOf M.finalStage.coeff).driverPath_of_amp_zero
    (fun z x k ↦ stage_amp_trace _ z x i l k) t z
  world := M.world
  causal := M.causal
  nonnegative := M.nonnegative
  pause := M.pause
  pause_pos := M.pause_pos
  reads := M.reads

/-! ### The bridge -/

/-- **02.12: the state's drift is the mind's drift at its own native records, at each time it
is inside the truncation**: almost surely, at almost every positive time at which the state lies in
the ball of the truncation radius and its world input within the clamp, the final stage's drift
along its state is the mind's drift (on real coordinates) read at the world input of its own action
record and the pulse of its own focus record. -/
theorem drift_own_at :
    ∀ᵐ ω ∂M.μ, ∀ᵐ s ∂timeMeasure, 0 < s → ‖M.finalStage.state s ω‖ ≤ M.radius →
      ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound →
      M.finalStage.coeff.drift (s, ω) (M.finalStage.state s ω) =
        assembledDrift (extendMindData M.data)
          (strictPastInput M.world s (M.finalStage.records ω false) ω)
          (historyPulse (M.pause true) (M.finalStage.records ω true) s)
          (M.finalStage.state s ω) := by
  classical
  filter_upwards [M.ae_agree] with ω hag
  have hpv : ∀ k : ℕ, ∀ᵐ s : ℝ≥0 ∂timeMeasure,
      predVersion (pieceInput M.world M.inputBound (M.stage k).time (M.stage k).hist) (s, ω) =
        pieceInput M.world M.inputBound (M.stage k).time (M.stage k).hist s ω ∧
      predVersion (piecePulse (M.pause true) (M.stage k).time (M.stage k).hist) (s, ω) =
        piecePulse (M.pause true) (M.stage k).time (M.stage k).hist s ω := fun k ↦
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
  filter_upwards [ae_all_iff.mpr hpv, ae_all_iff.mpr hpt] with s hs1 hs2 hs0 hbR hbU
  -- the stage whose piece the final coefficients read at `s`
  have hone : 1 ≤ M.stages := by simp [stages]
  have hsK : (s : WithTop ℝ≥0) ≤ (M.stage (M.stages - 1 + 1)).time ω := by
    rw [show M.stages - 1 + 1 = M.stages by omega]
    rw [show (M.stage M.stages).time ω = ⊤ from finalStage_time hag]
    exact le_top
  have hex : ∃ k, (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω := ⟨_, hsK⟩
  have hk1 : (s : WithTop ℝ≥0) ≤ (M.stage (Nat.find hex + 1)).time ω := Nat.find_spec hex
  have hkK : Nat.find hex + 1 ≤ M.stages := by
    have := Nat.find_min' hex hsK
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
  have hb' : _ ∧ _ := ⟨hbR, hbU⟩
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
  -- the final coefficients read that stage's piece at `s`
  change (M.stage M.stages).coeff.drift (s, ω) _ = _
  rw [stage_coeff_eq hkK hk1, stage_coeff_piece k hk0]
  obtain ⟨hu, hq⟩ := hs1 k
  simp only [driftMap, pieceArgs]
  rw [hu, hq]
  simp only [pieceInput, piecePulse, ite_eq_left hk0]
  have hin : strictPastInput M.world s ((M.stage k).hist ω false).val ω =
      strictPastInput M.world s (M.finalStage.records ω false) ω := by
    simp only [strictPastInput, hpast]
  rw [hin, hpulse, clampBox_of_mem (mem_closedBall_zero_iff.mpr hb'.2),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hb'.2),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr (by exact_mod_cast norm_historyPulse_le _ _ _)),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hb'.1)]

/-- **02.12, the bridge, path by path**: at the activity floor, almost surely, up to every time
within the horizon at every positive time before which the state lies in the ball of the truncation
radius and its world input within the clamp, the state is physical and the run is the state. -/
theorem run_is_state_on (hM : M.ranges = floorRanges) : ∀ᵐ ω ∂M.μ, ∀ a ≤ M.horizon,
    (∀ s, 0 < s → s ≤ a → ‖M.finalStage.state s ω‖ ≤ M.radius ∧
      ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound) →
    ∀ t ≤ a, PhysicalMindState (M.finalStage.state t ω) ∧
      ((M.toNoiseData.globalData ω).path t).val = M.finalStage.state t ω :=
  run_eq_state_on M.toNoiseData (by
      change M.ranges.pathReflection = _
      rw [hM, floorRanges_pathReflection]) (fun _ ↦ rfl) _ (by
    filter_upwards [M.drift_own_at] with ω h
    filter_upwards [h] with s hs h0 hP
    exact hs h0 hP.1 hP.2)

end StateMindData

end
end MindFormal
