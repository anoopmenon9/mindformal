import MindFormal.Run.A771GlobalWellPosed.OwnCoefficients
set_option linter.style.header false

/-!
02.12, G01: **the stages of any process.** A process with continuous adapted paths has its own
native records on the bridge's horizon; reading them in time order gives its stages: stage `0` at
time `0` with no record accepted, and stage `k + 1` at the first record not yet accepted, never
before the current switch, accepting the records up to it (`candStage`, built with the bridge's
`stepTime` and `stepHist`, so every switch is a stopping time and its records are known there).
Every record before the next switch is accepted (`cand_accepted`); so, up to the next switch, the
strict past of the process's own action record is that of the accepted history, and before it so
is its focus pulse (`cand_actionPast`, `cand_pulse`). The mind's own coefficients along the process
therefore read, up to the next switch, the accepted history alone (`ownArgs_eq_stage`). Each stage
with a new record accepts one more, and the count caps bound the records, so after the bridge's
number of stages every switch is at infinity (`candStage_top`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- 02.12: a stage of a process: its switch, a stopping time, and the records accepted there,
known there. -/
structure CandStage where
  time : Ω → WithTop ℝ≥0
  stop : IsStoppingTime M.filtration time
  hist : Ω → ClockHistories N
  known : KnownAt M.filtration time (emptyClocks N) hist

variable {M} {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
  (hXa : StronglyAdapted M.filtration X)

/-- 02.12: the next stage of a process: switched at its first record not yet accepted, accepting
its records up to that switch. -/
def candNext (st : CandStage M) : CandStage M where
  time := stepTime M.reads M.pause M.pause_pos hX M.horizon M.cap st.time st.hist
  stop := isStoppingTime_stepTime M.reads M.pause M.pause_pos hXa hX M.horizon M.cap st.stop
    st.known
  hist := stepHist M.reads M.pause M.pause_pos hX M.horizon M.cap st.time st.hist
  known := knownAt_stepHist M.reads M.pause M.pause_pos hXa hX M.horizon M.cap st.stop st.known

variable (M) in
/-- 02.12: the base stage: time `0`, no record accepted. -/
def candBase : CandStage M where
  time _ := 0
  stop := isStoppingTime_const _ 0
  hist _ := emptyClocks N
  known := knownAt_const _ _

/-- 02.12: **the stages of a process.** -/
def candStage : ℕ → CandStage M
  | 0 => candBase M
  | k + 1 => candNext hX hXa (candStage k)

theorem candStage_succ (k : ℕ) :
    candStage hX hXa (k + 1) = candNext hX hXa (candStage hX hXa k) := rfl

theorem candNext_time (st : CandStage M) (ω : Ω) :
    (candNext hX hXa st).time ω = max (st.time ω)
      (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) (st.hist ω)) :=
  rfl

theorem le_candNext (st : CandStage M) (ω : Ω) : st.time ω ≤ (candNext hX hXa st).time ω :=
  le_max_left _ _

theorem candStage_mono {k m : ℕ} (hkm : k ≤ m) (ω : Ω) :
    (candStage hX hXa k).time ω ≤ (candStage hX hXa m).time ω := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (le_candNext hX hXa _ ω)

theorem candNext_hist_val (st : CandStage M) (ω : Ω) (c : Bool) (j : ℕ) :
    ((candNext hX hXa st).hist ω c).val.val j =
      if slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) ≤
        (candNext hX hXa st).time ω
      then (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j
      else emptyActionSlot (Fin N) :=
  censorHistory_val _ _ j

/-- 02.12: **the invariant of a process's stage**: every accepted record is a record of the
process at or before the switch, and every record before the switch is accepted. -/
def CandInv (st : CandStage M) (ω : Ω) : Prop :=
  (∀ c j, SlotFull ((st.hist ω c).val.val j) →
    (st.hist ω c).val.val j = (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j ∧
      slotTime ((st.hist ω c).val.val j) ≤ st.time ω) ∧
  (∀ c j, SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) →
    slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) < st.time ω →
    SlotFull ((st.hist ω c).val.val j))

theorem candBase_inv (ω : Ω) : CandInv hX (candBase M) ω := by
  refine ⟨fun c j h ↦ ?_, fun c j _ h ↦ ?_⟩
  · exact absurd h (by simp [candBase, emptyClocks, emptyHistory, SlotFull, emptyActionSlot])
  · exact absurd h (not_lt.mpr zero_le)

theorem candNext_inv (st : CandStage M) (ω : Ω) : CandInv hX (candNext hX hXa st) ω := by
  refine ⟨fun c j hf ↦ ?_, fun c j hf hlt ↦ ?_⟩
  · rw [candNext_hist_val] at hf ⊢
    split_ifs at hf ⊢ with hle
    · exact ⟨rfl, hle⟩
    · exact absurd hf (by simp [SlotFull, emptyActionSlot])
  · rw [candNext_hist_val, ite_eq_left hlt.le]
    exact hf

theorem candStage_inv (k : ℕ) (ω : Ω) : CandInv hX (candStage hX hXa k) ω := by
  cases k with
  | zero => exact candBase_inv hX ω
  | succ k => exact candNext_inv hX hXa _ ω

/-- **Every record of a process before its next switch is accepted.** -/
theorem cand_accepted (st : CandStage M) {ω : Ω} (hinv : CandInv hX st ω) (c : Bool) (j : ℕ)
    (hf : SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j))
    (hlt : slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) <
      (candNext hX hXa st).time ω) :
    SlotFull ((st.hist ω c).val.val j) := by
  classical
  by_cases h1 : slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) <
      st.time ω
  · exact hinv.2 c j hf h1
  · by_contra hn
    have hj : j < M.cap := (pathRecord_full_index M.reads M.pause M.pause_pos M.horizon.property
      _ c j hf).trans_lt (M.lt_cap c)
    have hfirst : firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω)
        (st.hist ω) ≤
          slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) := by
      unfold firstNew
      refine (Finset.inf_le (b := (c, j)) (by simp [hj])).trans (le_of_eq ?_)
      exact ite_eq_left ⟨hf, hn⟩
    have : (candNext hX hXa st).time ω ≤
        slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) :=
      max_le (not_lt.mp h1) hfirst
    exact absurd hlt (not_lt.mpr this)

/-- **Up to the next switch, the process's own action record has the accepted history's strict
past.** -/
theorem cand_actionPast (st : CandStage M) {ω : Ω} (hinv : CandInv hX st ω) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ (candNext hX hXa st).time ω) :
    actionPast s (st.hist ω false).val =
      actionPast s (procRecord M.reads M.pause M.pause_pos hX M.horizon ω false) :=
  actionPast_eq_of_accept (st.hist ω false).property (pathRecord_chronological _ _ _ _ _ _)
    (fun j hf ↦ (hinv.1 false j hf).1) (cand_accepted hX hXa st hinv false) hs

/-- **Before the next switch, the process's own focus record has the accepted history's pulse.** -/
theorem cand_pulse (st : CandStage M) {ω : Ω} (hinv : CandInv hX st ω) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < (candNext hX hXa st).time ω) :
    historyPulse (M.pause true) (st.hist ω true).val s =
      historyPulse (M.pause true) (procRecord M.reads M.pause M.pause_pos hX M.horizon ω true) s :=
  historyPulse_eq_of_accept (pathRecord_chronological _ _ _ _ _ _)
    (fun j hf ↦ (hinv.1 true j hf).1) (cand_accepted hX hXa st hinv true) _ hs

variable (M) in
/-- 02.12: the arguments the mind's coefficients read at a fixed history, after time `0`. -/
def histArgs (h : ClockHistories N) (z : ℝ≥0 × Ω) (x : MindState (Fin N) n T Λ) :
    MindArguments (Fin N) n T Λ :=
  M.pieceArgs (fun _ ↦ 0) (fun _ ↦ h) z x

/-- **Up to the next switch, the mind's own coefficients along a process read the accepted
history.** -/
theorem ownArgs_eq_stage (st : CandStage M) {ω : Ω} (hinv : CandInv hX st ω) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ (candNext hX hXa st).time ω) (x : MindState (Fin N) n T Λ) :
    M.pieceArgs (fun _ ↦ 0) (ownRecs M hX) (s, ω) x = histArgs M (st.hist ω) (s, ω) x := by
  have hu : ∀ s' ≤ s, pieceInput M.world M.inputBound (fun _ ↦ 0) (ownRecs M hX) s' ω =
      pieceInput M.world M.inputBound (fun _ ↦ 0) (fun _ ↦ st.hist ω) s' ω := by
    intro s' hs'
    simp only [pieceInput]
    split_ifs
    · congr 1
      simp only [strictPastInput, ownRecs_val]
      rw [cand_actionPast hX hXa st hinv ((WithTop.coe_le_coe.mpr hs').trans hs)]
    · rfl
  have hq : ∀ᵐ s' ∂timeMeasure, s' ∈ Ioc 0 s →
      piecePulse (M.pause true) (fun _ ↦ 0) (ownRecs M hX) s' ω =
        piecePulse (M.pause true) (fun _ ↦ 0) (fun _ ↦ st.hist ω) s' ω := by
    have hpt : ∀ᵐ s' : ℝ≥0 ∂timeMeasure, (s' : WithTop ℝ≥0) ≠ (candNext hX hXa st).time ω := by
      by_cases htop : (candNext hX hXa st).time ω = ⊤
      · exact Eventually.of_forall fun s' ↦ by rw [htop]; exact WithTop.coe_ne_top
      · obtain ⟨θ0, hθ0⟩ := WithTop.ne_top_iff_exists.mp htop
        have hz : ∀ᵐ s' : ℝ≥0 ∂timeMeasure, s' ≠ θ0 := by
          refine ae_iff.mpr ?_
          simpa using MathFin.ItoIntegralL2.timeMeasure_singleton θ0
        filter_upwards [hz] with s' hs'
        rw [← hθ0]
        exact fun h ↦ hs' (WithTop.coe_injective h)
    filter_upwards [hpt] with s' hne hs'
    simp only [piecePulse]
    split_ifs
    · rw [ownRecs_val]
      exact (cand_pulse hX hXa st hinv
        (lt_of_le_of_ne ((WithTop.coe_le_coe.mpr hs'.2).trans hs) hne)).symm
    · rfl
  simp only [histArgs, pieceArgs, predVersion_congr hu le_rfl, predVersion_congr_ae hq le_rfl]

open Classical in
/-- The number of records a stage has accepted, within the cap. -/
def candCount (st : CandStage M) (ω : Ω) : ℕ :=
  ((Finset.univ ×ˢ Finset.range M.cap).filter fun cj : Bool × ℕ ↦
    SlotFull ((st.hist ω cj.1).val.val cj.2)).card

theorem candCount_le (st : CandStage M) (ω : Ω) : candCount st ω ≤ 2 * M.cap := by
  classical
  unfold candCount
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  simp [Finset.card_product]

/-- **A stage with a new record accepts one more.** -/
theorem candCount_lt (st : CandStage M) {ω : Ω} (hinv : CandInv hX st ω)
    (hne : firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω)
      (st.hist ω) ≠ ⊤) :
    candCount st ω < candCount (candNext hX hXa st) ω := by
  classical
  unfold candCount
  refine Finset.card_lt_card ⟨fun cj hcj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hcj ⊢
    refine ⟨hcj.1, ?_⟩
    obtain ⟨h1, h2⟩ := hinv.1 cj.1 cj.2 hcj.2
    rw [candNext_hist_val, ite_eq_left ((h1 ▸ h2).trans (le_candNext hX hXa st ω))]
    exact h1 ▸ hcj.2
  · have hs : (Finset.univ ×ˢ Finset.range M.cap).Nonempty :=
      ⟨(false, 0), by simp [cap]⟩
    obtain ⟨⟨c, j⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf _ hs fun cj : Bool × ℕ ↦
      if SlotFull (((procRecords M.reads M.pause M.pause_pos hX M.horizon ω) cj.1).val.val
          cj.2) ∧ ¬ SlotFull ((st.hist ω cj.1).val.val cj.2)
      then slotTime (((procRecords M.reads M.pause M.pause_pos hX M.horizon ω) cj.1).val.val
        cj.2) else ⊤
    have hfn : firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω)
        (st.hist ω) = _ := heq
    simp only at hfn
    split_ifs at hfn with hcond
    · have hle : slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) ≤
          (candNext hX hXa st).time ω := by
        rw [candNext_time, hfn]
        exact le_max_right _ _
      have hin : (c, j) ∈ (Finset.univ ×ˢ Finset.range M.cap).filter fun cj : Bool × ℕ ↦
          SlotFull (((candNext hX hXa st).hist ω cj.1).val.val cj.2) := by
        simp only [Finset.mem_filter]
        refine ⟨hmem, ?_⟩
        rw [candNext_hist_val, ite_eq_left hle]
        exact hcond.1
      have := hsub hin
      simp only [Finset.mem_filter] at this
      exact hcond.2 this.2
    · exact hne hfn

/-- **The switching of a process ends**: after the bridge's number of stages its switch is at
infinity, on every path. -/
theorem candStage_top (ω : Ω) : (candStage hX hXa M.stages).time ω = ⊤ := by
  by_contra hne
  have hall : ∀ k < M.stages, firstNew M.cap
      (procRecords M.reads M.pause M.pause_pos hX M.horizon ω)
      ((candStage hX hXa k).hist ω) ≠ ⊤ := by
    intro k hk htop
    have h1 : (candStage hX hXa (k + 1)).time ω = ⊤ := by
      rw [candStage_succ, candNext_time, htop]
      exact max_eq_right le_top
    have h2 := candStage_mono hX hXa (show k + 1 ≤ M.stages by omega) ω
    rw [h1] at h2
    exact hne (top_le_iff.mp h2)
  have hcount : ∀ k ≤ M.stages, k ≤ candCount (candStage hX hXa k) ω := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (by omega)).trans_lt
        (candCount_lt hX hXa _ (candStage_inv hX hXa k ω) (hall k (by omega)))
  have := (hcount M.stages le_rfl).trans (candCount_le (candStage hX hXa M.stages) ω)
  simp [stages] at this

end
end MindFormal.A771GlobalWellPosed
