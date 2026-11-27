import MindFormal.Run.LearningCoordinates
import MindFormal.Run.ReferenceConvolution
import MindFormal.Run.ChapterBundles
import MindFormal.Tools.Moments
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
03.15 (S2)–(S3) on a continuing-learning reference: each item's native report window from its
target and start bounds, its read levels and its remaining pause at the item's onset; the
sequential chain of item windows across the sheet, each onset a bounded acquisition time after
the actual preceding report, with any acquisition acts between; the reports read as the spoken
acts in time order; and the means of the two sheets' lab-scored times, read from each session's
complete record with corrections and error penalties left to the lab's coding.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.15 S3: the uncensored global time of native slot k on draw z, zero when the slot never
acts. -/
def LearningRun.latency (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) : ℝ :=
  (C.data.toPhysicalNoiseData.globalData z).event false k |>.elim 0 Prod.fst

/-- 03.15 S3: the uncensored latency is nonnegative, its absence default included. -/
theorem learningRun_latency_nonneg (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) :
    0 ≤ C.latency k z := by
  unfold LearningRun.latency
  cases he : (C.data.toPhysicalNoiseData.globalData z).event false k with
  | none => exact le_rfl
  | some p => exact physicalGlobal_event_nonneg _ _ _ _ he

/-- 03.15 S2: an act of the finite native schedule is the same uncensored global event. -/
theorem learningRun_search_global (C : LearningRun Ω N n T Λ J 𝒩) {k : ℕ} {z : Ω} {t : ℝ}
    {i : Fin N} (he : ((C.schedule z).search k).event = some (t, i)) :
    (C.data.toPhysicalNoiseData.globalData z).event false k = some (t, i) := by
  rw [show ((C.schedule z).search k).event =
    (C.data.toPhysicalNoiseData.globalData z).finiteEvent C.horizon false k from
      physicalGlobal_native_event _ _ _ _, physicalGlobal_event_eq] at he
  cases hg : (C.data.toPhysicalNoiseData.globalData z).event false k with
  | none => simp [hg, censorNativeEvent] at he
  | some p =>
    simp only [hg, censorNativeEvent] at he
    split_ifs at he
    exact congrArg some (Option.some.inj he)

/-- 03.15 (S2): one sheet item's constants: its correct report `answer`; the bounds d∓ on the
acquisition time from the preceding report (or the sheet start) to the item's report onset; the
bounds r∓≥0 on the remaining action pause at that onset; the bounds z∓ on the answer's activity at
onset and a∓ on its complete target through the report phase; and the activity levels `below`,
under which its read is below the action bar minus the score error, and `above`, at which it is at
least the bar plus the error (h∓ε of (S2) when O=x), with z⁺<below≤above<a⁻. -/
structure SheetItem (N : ℕ) where
  answer : Fin N
  acquireLow : ℝ
  acquireHigh : ℝ
  pauseLow : ℝ
  pauseHigh : ℝ
  startLow : ℝ
  startHigh : ℝ
  targetLow : ℝ
  targetHigh : ℝ
  below : ℝ
  above : ℝ
  pause_nonneg : 0 ≤ pauseLow
  starts : startLow ≤ startHigh
  targets : targetLow ≤ targetHigh
  headroom : startHigh < below ∧ below ≤ above ∧ above < targetLow

/-- 03.15 (S2): the earliest report time after onset, L=max{r⁻, ν⁻¹log((a⁺−z⁺)/(a⁺−below))}. -/
def SheetItem.early (q : SheetItem N) (ν : ℝ) : ℝ :=
  max q.pauseLow (passageTime ν q.targetHigh q.startHigh q.below)

/-- 03.15 (S2): the latest report time after onset, U=max{r⁺, ν⁻¹log((a⁻−z⁻)/(a⁻−above))}. -/
def SheetItem.late (q : SheetItem N) (ν : ℝ) : ℝ :=
  max q.pauseHigh (passageTime ν q.targetLow q.startLow q.above)

/-- 03.15 (S2): the item's conditions on draw z for native slot k from onset s, on the draw's
continuing reference: the window lies in [0,H]; the answer is an output; its activity at s lies
in [z⁻,z⁺] and its complete target in [a⁻,a⁺] through s+U; its read is below the bar minus the
error while its activity is under `below` before s+L, and at least the bar plus the error at s+U
once its activity is at `above`; every other output's reference score is below the bar minus the
error through s+U; every output's is from the slot's release to s when the release comes first;
and the remaining pause at s, max{release−s,0}, lies in [r⁻,r⁺]. -/
structure SheetItemWindow (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (k : ℕ) (q : SheetItem N)
    (s : ℝ) : Prop where
  onset_nonneg : 0 ≤ s
  within : s + q.late C.data.toPhysicalNoiseData.data.activity.ν ≤ C.horizon
  output : C.data.reads.outputs q.answer = true
  start : C.refCoordinate z (.inr (.inl q.answer)) s ∈ Icc q.startLow q.startHigh
  target : ∀ u ∈ Ioc s (s + q.late C.data.toPhysicalNoiseData.data.activity.ν),
    (C.reference z).target q.answer u ∈ Icc q.targetLow q.targetHigh
  read_below : ∀ t ∈ Ico s (s + q.early C.data.toPhysicalNoiseData.data.activity.ν),
    C.refCoordinate z (.inr (.inl q.answer)) t < q.below →
      C.score z q.answer t < C.data.reads.actionBar - C.error
  read_above : q.above ≤ C.refCoordinate z (.inr (.inl q.answer))
      (s + q.late C.data.toPhysicalNoiseData.data.activity.ν) →
    C.data.reads.actionBar + C.error ≤
      C.score z q.answer (s + q.late C.data.toPhysicalNoiseData.data.activity.ν)
  rivals : ∀ j, j ≠ q.answer → C.data.reads.outputs j = true →
    ∀ t ∈ Icc s (s + q.late C.data.toPhysicalNoiseData.data.activity.ν),
      C.score z j t < C.data.reads.actionBar - C.error
  quiet : ∀ j, C.data.reads.outputs j = true → ∀ t ∈ Ico ((C.schedule z).release k) s,
    C.score z j t < C.data.reads.actionBar - C.error
  remaining : q.pauseLow ≤ max ((C.schedule z).release k - s) 0 ∧
    max ((C.schedule z).release k - s) 0 ≤ q.pauseHigh

/-- 03.15 (S2): the upper curve's crossing of `below` comes no later than the lower curve's
crossing of `above`, since the upper curve lies above the lower one. -/
theorem sheet_passage_order {ν zl zh al ah b a : ℝ} (hν : 0 < ν) (hz : zl ≤ zh) (ha : al ≤ ah)
    (h1 : zh < b) (h2 : b ≤ a) (h3 : a < al) :
    passageTime ν ah zh b ≤ passageTime ν al zl a := by
  have hzl : zl < a := (hz.trans_lt h1).trans_le h2
  have hP := passageTime_pos hν hzl h3
  have hat := referenceActivity_at_passage hν hzl h3
  have he0 := Real.exp_pos (-ν * passageTime ν al zl a)
  have he1 : Real.exp (-ν * passageTime ν al zl a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hup : referenceActivity ν al zl (passageTime ν al zl a) ≤
      referenceActivity ν ah zh (passageTime ν al zl a) := by
    unfold referenceActivity
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr he1),
      mul_nonneg (sub_nonneg.mpr hz) he0.le]
  exact (qualification_iff hν h1 (h2.trans_lt (h3.trans_le ha))).mp (by linarith)

/-- 03.15 (S2): on the corridor event, an item's window conditions from onset s, with a
nonnegative release, put the next native act of slot k at the answer in [s+L, s+U]. -/
theorem sheetItem_act (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good) {k : ℕ}
    {q : SheetItem N} {s : ℝ} (W : SheetItemWindow C z k q s)
    (hrel : 0 ≤ (C.schedule z).release k) :
    z ∈ C.act k q.answer (s + q.early C.data.toPhysicalNoiseData.data.activity.ν)
      (s + q.late C.data.toPhysicalNoiseData.data.activity.ν) := by
  set ν := C.data.toPhysicalNoiseData.data.activity.ν with hνdef
  have hν : 0 < ν := C.data.toPhysicalNoiseData.data.activity.ν_pos
  set r := (C.schedule z).release k with hr
  set L := s + q.early ν with hL
  set U := s + q.late ν with hU
  obtain ⟨hzb, hba, hat⟩ := q.headroom
  have hP1 := passageTime_pos hν hzb (hba.trans_lt (hat.trans_le q.targets))
  have hP2 := passageTime_pos hν ((q.starts.trans_lt hzb).trans_le hba) hat
  have hord := sheet_passage_order hν q.starts q.targets hzb hba hat
  have hrL := W.remaining.1
  have hrH := W.remaining.2
  have hpl := q.pause_nonneg
  have hs := W.onset_nonneg
  have hEarly1 : q.pauseLow ≤ q.early ν := le_max_left _ _
  have hEarly2 : passageTime ν q.targetHigh q.startHigh q.below ≤ q.early ν := le_max_right _ _
  have hLate1 : q.pauseHigh ≤ q.late ν := le_max_left _ _
  have hLate2 : passageTime ν q.targetLow q.startLow q.above ≤ q.late ν := le_max_right _ _
  have hEL : q.early ν ≤ q.late ν :=
    max_le_max (hrL.trans hrH) hord
  have hrU : r ≤ U := by
    have : r - s ≤ q.pauseHigh := (le_max_left _ _).trans hrH
    linarith
  -- an act time below the onset lies after the release
  have hpre : ∀ t, min r (s + q.pauseLow) ≤ t → t < s → r ≤ t := by
    intro t ht hts
    by_contra hn
    have hmin : min r (s + q.pauseLow) = s + q.pauseLow :=
      min_eq_right (by
        rcases min_cases r (s + q.pauseLow) with h | h
        · linarith [h.1]
        · exact h.2.le)
    linarith
  -- the answer's activity is under `below` before its earliest time
  have hwin_below : ∀ t, min r (s + q.pauseLow) ≤ t → s ≤ t → t < L →
      C.refCoordinate z (.inr (.inl q.answer)) t < q.below := by
    intro t hpt hst htL
    have htP : t - s < passageTime ν q.targetHigh q.startHigh q.below := by
      by_contra hn
      push Not at hn
      have hlt : t - s < q.pauseLow := by
        have : t - s < q.early ν := by linarith
        rcases max_cases q.pauseLow (passageTime ν q.targetHigh q.startHigh q.below) with h | h
        · unfold SheetItem.early at this; linarith [h.1]
        · unfold SheetItem.early at this; linarith [h.1]
      have hpos : 0 < q.pauseLow := by linarith
      have hrs : s + q.pauseLow ≤ r := by
        have hm : q.pauseLow ≤ max (r - s) 0 := hrL
        rcases max_cases (r - s) 0 with h | h
        · linarith [h.1]
        · linarith [h.1]
      have : min r (s + q.pauseLow) = s + q.pauseLow := min_eq_right hrs
      linarith
    have htH : t ≤ C.horizon := by linarith [W.within]
    have hup := (learningReference_activity_bounds (C.reference z) q.answer hs hst htH).2
      (fun u hu ↦ (W.target u ⟨hu.1, hu.2.trans (by linarith)⟩).2)
    have hcurve : referenceActivity ν q.targetHigh
        (C.refCoordinate z (.inr (.inl q.answer)) s) (t - s) ≤
        referenceActivity ν q.targetHigh q.startHigh (t - s) :=
      referenceActivity_start_mono (W.start).2
    have hq : referenceActivity ν q.targetHigh q.startHigh (t - s) < q.below := by
      by_contra hn
      push Not at hn
      have := (qualification_iff hν hzb (hba.trans_lt (hat.trans_le q.targets))).mp hn
      linarith
    change (C.reference z).path.IccExtend C.horizon.coe_nonneg t (.inr (.inl q.answer)) < _
    exact hup.trans_lt (hcurve.trans_lt hq)
  let m : LearningWindowMargins C z q.answer L U :=
    { phase := min r (s + q.pauseLow)
      phase_nonneg := le_min hrel (by linarith)
      phase_lower := (min_le_right _ _).trans (by linarith)
      lower_nonneg := by linarith
      ordered := by linarith
      within := W.within
      output := W.output
      winner := by
        apply W.read_above
        have hUH : U ≤ C.horizon := W.within
        have hlow := (learningReference_activity_bounds (C.reference z) q.answer hs
          (by linarith) hUH).1 (fun u hu ↦ (W.target u hu).1)
        have hcurve : referenceActivity ν q.targetLow q.startLow (U - s) ≤
            referenceActivity ν q.targetLow
              (C.refCoordinate z (.inr (.inl q.answer)) s) (U - s) :=
          referenceActivity_start_mono (W.start).1
        have hmono : q.above ≤ referenceActivity ν q.targetLow q.startLow (U - s) :=
          (qualification_iff hν ((q.starts.trans_lt hzb).trans_le hba) hat).mpr
            (by rw [hU]; simp only [add_sub_cancel_left]; exact hLate2)
        change q.above ≤ (C.reference z).path.IccExtend C.horizon.coe_nonneg U
          (.inr (.inl q.answer))
        exact hmono.trans (hcurve.trans hlow)
      before := by
        intro j hj t ht
        by_cases hts : t < s
        · exact W.quiet j hj t ⟨hpre t ht.1 hts, hts⟩
        · push Not at hts
          by_cases hja : j = q.answer
          · subst hja
            exact W.read_below t ⟨hts, ht.2⟩ (hwin_below t ht.1 hts ht.2)
          · exact W.rivals j hja hj t ⟨hts, ht.2.le.trans (by linarith)⟩
      rivals := by
        intro j hja hj t ht
        by_cases hts : t < s
        · exact W.quiet j hj t ⟨hpre t ht.1 hts, hts⟩
        · push Not at hts
          exact W.rivals j hja hj t ⟨hts, ht.2⟩ }
  exact learningRun_window_at C z hz k q.answer m ⟨min_le_left _ _, hrU⟩


/-- 03.15 (S3): native slot k's act on draw z is a spoken report: its uncensored event is at an
output among the spoken-report outputs. Every other act is an acquisition act. -/
def LearningRun.isReport (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) (z : Ω)
    (k : ℕ) : Prop :=
  ∃ p, (C.data.toPhysicalNoiseData.globalData z).event false k = some p ∧ p.2 ∈ spoken

/-- 03.15 (S3): the native slot of report j (from 0) on draw z, the j-th spoken report in time
order, whatever acquisition acts come between. -/
def LearningRun.reportSlot (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) (z : Ω)
    (j : ℕ) : ℕ :=
  Nat.nth (C.isReport spoken z) j

/-- 03.15 (S3): the uncensored time of report j on draw z. -/
def LearningRun.reportTime (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) (z : Ω)
    (j : ℕ) : ℝ :=
  C.latency (C.reportSlot spoken z j) z

open scoped Classical in
/-- 03.15 (S3): a sheet of m+1 items completes on draw z: its (m+1)-th spoken report occurs, at
some finite time. -/
def LearningRun.sheetCompleted (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) (m : ℕ)
    (z : Ω) : Prop :=
  ∃ k, C.isReport spoken z k ∧ Nat.count (C.isReport spoken z) k = m

/-- 03.15 (S3): the actual time of the preceding report, or the sheet start 0 for the first. -/
def LearningRun.sheetPrev (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) (j : ℕ)
    (z : Ω) : ℝ :=
  if j = 0 then 0 else C.reportTime spoken z (j - 1)

/-- 03.15 (S3): the first native slot after the preceding report, or 0 for the first item. -/
def LearningRun.reportNext (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) (j : ℕ)
    (z : Ω) : ℕ :=
  if j = 0 then 0 else C.reportSlot spoken z (j - 1) + 1

/-- 03.15 (S3): the sheet's lower elapsed bound Σ(d⁻+L). -/
def sheetLower {m : ℕ} (items : Fin (m + 1) → SheetItem N) (ν : ℝ) : ℝ :=
  ∑ j, ((items j).acquireLow + (items j).early ν)

/-- 03.15 (S3): the sheet's upper elapsed bound Σ(d⁺+U). -/
def sheetUpper {m : ℕ} (items : Fin (m + 1) → SheetItem N) (ν : ℝ) : ℝ :=
  ∑ j, ((items j).acquireHigh + (items j).late ν)

/-- 03.15 (S2)–(S3): the sheet's own conditions on draw z, item by item in reading order. Item j's
report phase starts at an onset s within its acquisition bounds after the actual preceding report
(or the sheet start), and its window holds from s for a native slot k after the preceding report's
slot; every slot between them is an acquisition act, at an output outside the spoken reports and
no later than s. -/
def SheetWindows (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) {m : ℕ}
    (items : Fin (m + 1) → SheetItem N) (z : Ω) : Prop :=
  ∀ j : Fin (m + 1), ∃ k s, C.reportNext spoken j z ≤ k ∧
    (∀ k', C.reportNext spoken j z ≤ k' → k' < k → ∃ t i,
      (C.data.toPhysicalNoiseData.globalData z).event false k' = some (t, i) ∧ t ≤ s ∧
        i ∉ spoken) ∧
    C.sheetPrev spoken j z + (items j).acquireLow ≤ s ∧
    s ≤ C.sheetPrev spoken j z + (items j).acquireHigh ∧ SheetItemWindow C z k (items j) s

/-- 03.15 (S3): a clean record for the sheet on draw z: its (m+1)-th spoken report occurs, and its
j-th spoken report is item j's answer for every j≤m, so nothing is corrected and no error is left.
The lab's scored time of such a record is the time of its last spoken report. -/
def LearningRun.sheetClean (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) {m : ℕ}
    (items : Fin (m + 1) → SheetItem N) (z : Ω) : Prop :=
  C.sheetCompleted spoken m z ∧ ∀ j : Fin (m + 1),
    ((C.data.toPhysicalNoiseData.globalData z).event false (C.reportSlot spoken z j)).map
      Prod.snd = some (items j).answer

/-- 03.15 (S3): the report-to-report increments add to the last report's time. -/
theorem sheetPrev_telescope (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) (m : ℕ)
    (z : Ω) :
    ∑ j : Fin (m + 1), (C.reportTime spoken z j - C.sheetPrev spoken j z) =
      C.reportTime spoken z m := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ C.reportTime spoken z k - C.sheetPrev spoken k z)]
  induction m with
  | zero => simp [LearningRun.sheetPrev]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [LearningRun.sheetPrev]

/-- 03.15 (S3): slots none of which satisfies p leave the count of those that do unchanged. -/
theorem count_eq_of_not {p : ℕ → Prop} [DecidablePred p] {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → ¬ p k) : Nat.count p b = Nat.count p a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [Nat.count_succ, ite_eq_right (h b hab (Nat.lt_succ_self b)), add_zero,
      ih (fun k h1 h2 ↦ h k h1 (Nat.lt_succ_of_lt h2))]

open scoped Classical in
/-- 03.15 (S2)–(S3): on the corridor event, item j's window, with report j-1 (when j>0) already
found as the (j-1)-th spoken report and acted in the native schedule, puts report j at item j's
answer in its window's slot, the j-th spoken report, a time in [d⁻+L, d⁺+U] after the preceding
report. -/
theorem sheet_step (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) {m : ℕ}
    (items : Fin (m + 1) → SheetItem N) (hans : ∀ j, (items j).answer ∈ spoken) {z : Ω}
    (hz : z ∈ C.good) (windows : SheetWindows C spoken items z) (j : Fin (m + 1))
    (prev : (j : ℕ) ≠ 0 →
      Nat.count (C.isReport spoken z) (C.reportSlot spoken z ((j : ℕ) - 1)) = (j : ℕ) - 1 ∧
      C.isReport spoken z (C.reportSlot spoken z ((j : ℕ) - 1)) ∧
      ∃ i, ((C.schedule z).search (C.reportSlot spoken z ((j : ℕ) - 1))).event =
        some (C.reportTime spoken z ((j : ℕ) - 1), i)) :
    Nat.count (C.isReport spoken z) (C.reportSlot spoken z j) = j ∧
      C.isReport spoken z (C.reportSlot spoken z j) ∧
      ((C.schedule z).search (C.reportSlot spoken z j)).event =
        some (C.reportTime spoken z j, (items j).answer) ∧
      (C.data.toPhysicalNoiseData.globalData z).event false (C.reportSlot spoken z j) =
        some (C.reportTime spoken z j, (items j).answer) ∧
      C.reportTime spoken z j - C.sheetPrev spoken j z ∈
        Icc ((items j).acquireLow + (items j).early C.data.toPhysicalNoiseData.data.activity.ν)
          ((items j).acquireHigh + (items j).late C.data.toPhysicalNoiseData.data.activity.ν) := by
  set G := C.data.toPhysicalNoiseData.globalData z with hG
  set ν := C.data.toPhysicalNoiseData.data.activity.ν with hν
  obtain ⟨k, s, hk, hacq, hs1, hs2, W⟩ := windows j
  -- the onset lies inside the horizon
  have hsH : s ≤ C.horizon := by
    have hw := W.within
    have h1 := le_max_left (items j).pauseHigh
      (passageTime ν (items j).targetLow (items j).startLow (items j).above)
    have h2 := W.remaining.1.trans W.remaining.2
    have h3 := (items j).pause_nonneg
    change s + max (items j).pauseHigh _ ≤ _ at hw
    linarith
  -- a recorded act no later than the horizon is the schedule's act
  have hsched (k' : ℕ) (t : ℝ) (i : Fin N) (he : G.event false k' = some (t, i))
      (ht : t ≤ C.horizon) : ((C.schedule z).search k').event = some (t, i) := by
    rw [show ((C.schedule z).search k').event = G.finiteEvent C.horizon false k' from
      physicalGlobal_native_event _ _ _ _, physicalGlobal_event_eq, he]
    simp [censorNativeEvent, ht]
  -- the release of slot k is nonnegative
  have hrel : 0 ≤ (C.schedule z).release k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, (C.schedule z).initial_release]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      by_cases hk' : C.reportNext spoken j z ≤ k'
      · obtain ⟨t, i, he, hts, -⟩ := hacq k' hk' (Nat.lt_succ_self k')
        rw [(C.schedule z).next_release k' t i (hsched k' t i he (hts.trans hsH))]
        have := physicalGlobal_event_nonneg G false k' (t, i) he
        linarith [(C.schedule z).positive_pause]
      · have hj0 : (j : ℕ) ≠ 0 := by
          intro h
          exact hk' (by simp [LearningRun.reportNext, h])
        have hnext : C.reportNext spoken j z = C.reportSlot spoken z ((j : ℕ) - 1) + 1 := by
          simp [LearningRun.reportNext, hj0]
        have hk'eq : k' = C.reportSlot spoken z ((j : ℕ) - 1) := by omega
        obtain ⟨-, -, i, he⟩ := prev hj0
        rw [hk'eq, (C.schedule z).next_release _ _ i he]
        have := learningRun_latency_nonneg C (C.reportSlot spoken z ((j : ℕ) - 1)) z
        unfold LearningRun.reportTime
        linarith [(C.schedule z).positive_pause]
  have hact := sheetItem_act C hz W hrel
  obtain ⟨t, he, ht⟩ := (learningRun_act_iff C _ _ _ _ z).mp hact
  have hg := learningRun_search_global C he
  have hpk : C.isReport spoken z k := ⟨(t, (items j).answer), hg, hans j⟩
  -- the spoken reports before slot k are exactly the j preceding ones
  have hcount_next : Nat.count (C.isReport spoken z) (C.reportNext spoken j z) = j := by
    by_cases hj0 : (j : ℕ) = 0
    · simp [LearningRun.reportNext, hj0]
    · obtain ⟨hc, hpr, -⟩ := prev hj0
      simp only [LearningRun.reportNext, hj0, ite_false]
      rw [Nat.count_succ, ite_eq_left hpr, hc]
      omega
  have hcount : Nat.count (C.isReport spoken z) k = j := by
    rw [count_eq_of_not hk (fun k' h1 h2 ↦ ?_), hcount_next]
    rintro ⟨q, hq, hqs⟩
    obtain ⟨t', i', he', -, hi'⟩ := hacq k' h1 h2
    rw [he'] at hq
    cases hq
    exact hi' hqs
  have hslot : C.reportSlot spoken z j = k := by
    unfold LearningRun.reportSlot
    rw [← hcount]
    exact Nat.nth_count hpk
  have htime : C.reportTime spoken z j = t := by
    unfold LearningRun.reportTime LearningRun.latency
    rw [hslot, hg]
    rfl
  refine ⟨by rw [hslot, hcount], by rw [hslot]; exact hpk, by rw [hslot, htime]; exact he,
    by rw [hslot, htime]; exact hg, ?_⟩
  rw [htime]
  constructor <;> linarith [ht.1, ht.2]

open scoped Classical in
/-- 03.15 (S2)–(S3): on the corridor event the sheet's windows place every report in order:
report j is the j-th spoken report, at item j's answer, a time in [d⁻+L, d⁺+U] after the
preceding report, whatever acquisition acts come between. -/
theorem sheet_chain (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) {m : ℕ}
    (items : Fin (m + 1) → SheetItem N) (hans : ∀ j, (items j).answer ∈ spoken) {z : Ω}
    (hz : z ∈ C.good) (windows : SheetWindows C spoken items z) (j : Fin (m + 1)) :
    Nat.count (C.isReport spoken z) (C.reportSlot spoken z j) = j ∧
      C.isReport spoken z (C.reportSlot spoken z j) ∧
      ((C.schedule z).search (C.reportSlot spoken z j)).event =
        some (C.reportTime spoken z j, (items j).answer) ∧
      (C.data.toPhysicalNoiseData.globalData z).event false (C.reportSlot spoken z j) =
        some (C.reportTime spoken z j, (items j).answer) ∧
      C.reportTime spoken z j - C.sheetPrev spoken j z ∈
        Icc ((items j).acquireLow + (items j).early C.data.toPhysicalNoiseData.data.activity.ν)
          ((items j).acquireHigh + (items j).late C.data.toPhysicalNoiseData.data.activity.ν) := by
  obtain ⟨k, hk⟩ := j
  induction k with
  | zero => exact sheet_step C spoken items hans hz windows ⟨0, hk⟩ (fun h ↦ absurd rfl h)
  | succ k ih =>
    obtain ⟨hc, hp, hs, -, -⟩ := ih (by omega)
    exact sheet_step C spoken items hans hz windows ⟨k + 1, hk⟩
      (fun _ ↦ ⟨by simpa using hc, by simpa using hp, _, by simpa using hs⟩)

/-- 03.15 (S3): on the corridor event the sheet's windows give a clean record, every spoken report
item j's answer in order, and put the time of the last report in [Σ(d⁻+L), Σ(d⁺+U)]. -/
theorem sheet_on_good (C : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) {m : ℕ}
    (items : Fin (m + 1) → SheetItem N) (hans : ∀ j, (items j).answer ∈ spoken) {z : Ω}
    (hz : z ∈ C.good) (windows : SheetWindows C spoken items z) :
    C.sheetClean spoken items z ∧
      C.reportTime spoken z m ∈
        Icc (sheetLower items C.data.toPhysicalNoiseData.data.activity.ν)
          (sheetUpper items C.data.toPhysicalNoiseData.data.activity.ν) := by
  have hch := sheet_chain C spoken items hans hz windows
  have hlast := hch (Fin.last m)
  simp only [Fin.val_last] at hlast
  refine ⟨⟨⟨_, hlast.2.1, hlast.1⟩, fun j ↦ by rw [(hch j).2.2.2.1]; rfl⟩, ?_⟩
  rw [← sheetPrev_telescope C spoken m z]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (hch j).2.2.2.2.1,
    Finset.sum_le_sum fun j _ ↦ (hch j).2.2.2.2.2⟩

/-- 03.15 (S3): two sheets on one measure, with the lab's scored times S_I and S_N read from each
session's complete record: almost surely nonnegative (T(1+2e/n) with T≥0 and e≥0, on sheets that
complete almost surely), and on a clean record the time of the last spoken report (nothing
corrected, no error to charge); each sheet's item windows on its corridor event, a nonnegative
separation Δ, an integrable S_I and E S_N² ≤ M², M ≥ 0, give E(S_I−S_N) ≥ (1−p)Δ−M√p with p the
sum of the two failure bounds. -/
theorem sheet_mean_gap (CI CN : LearningRun Ω N n T Λ J 𝒩) (spoken : Finset (Fin N)) {m : ℕ}
    (itemsI itemsN : Fin (m + 1) → SheetItem N)
    (spokenI : ∀ j, (itemsI j).answer ∈ spoken) (spokenN : ∀ j, (itemsN j).answer ∈ spoken)
    (windowsI : ∀ z ∈ CI.good, SheetWindows CI spoken itemsI z)
    (windowsN : ∀ z ∈ CN.good, SheetWindows CN spoken itemsN z)
    (sameMeasure : CN.data.μ = CI.data.μ) (SI SN : Ω → ℝ)
    (labI : ∀ᵐ z ∂CI.data.μ, 0 ≤ SI z) (labN : ∀ᵐ z ∂CN.data.μ, 0 ≤ SN z)
    (cleanI : ∀ z, CI.sheetClean spoken itemsI z → SI z = CI.reportTime spoken z m)
    (cleanN : ∀ z, CN.sheetClean spoken itemsN z → SN z = CN.reportTime spoken z m)
    (sourceGap : 0 ≤ sheetLower itemsI CI.data.toPhysicalNoiseData.data.activity.ν -
      sheetUpper itemsN CN.data.toPhysicalNoiseData.data.activity.ν)
    (slowIntegrable : Integrable SI CI.data.μ)
    (fastL2 : MemLp SN 2 CI.data.μ) {M : ℝ} (hM : 0 ≤ M)
    (secondMoment : (∫ z, SN z ^ 2 ∂CI.data.μ) ≤ M ^ 2) :
    (1 - (CI.control.failure + CN.control.failure)) *
        (sheetLower itemsI CI.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.data.toPhysicalNoiseData.data.activity.ν) -
        M * Real.sqrt (CI.control.failure + CN.control.failure) ≤
      (∫ z, SI z ∂CI.data.μ) - (∫ z, SN z ∂CN.data.μ) := by
  have labN' : ∀ᵐ z ∂CI.data.μ, 0 ≤ SN z := by rw [← sameMeasure]; exact labN
  have hI : SI =ᵐ[CI.data.μ] fun z ↦ max (SI z) 0 :=
    labI.mono fun z hz ↦ (max_eq_left hz).symm
  have hN : SN =ᵐ[CI.data.μ] fun z ↦ max (SN z) 0 :=
    labN'.mono fun z hz ↦ (max_eq_left hz).symm
  have hbI := (learningRun_good_spec CI).2.2
  have hbN := (learningRun_good_spec CN).2.2
  rw [sameMeasure] at hbN
  have hb : CI.data.μ.real (CI.good ∩ CN.good)ᶜ ≤ CI.control.failure + CN.control.failure := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hbI hbN)
  have hsq : (∫ z, (max (SN z) 0) ^ 2 ∂CI.data.μ) = ∫ z, SN z ^ 2 ∂CI.data.μ :=
    integral_congr_ae (labN'.mono fun z h ↦ by dsimp only; rw [max_eq_left h])
  have hm := live_mean_gap CI.data.μ (CI.good ∩ CN.good)
    ((learningRun_good_spec CI).1.inter (learningRun_good_spec CN).1)
    (fun z ↦ max (SI z) 0) (fun z ↦ max (SN z) 0) (fun z ↦ le_max_right _ _)
    (fun z ↦ le_max_right _ _) (slowIntegrable.congr hI) (fastL2.ae_eq hN) sourceGap hM
    (hsq ▸ secondMoment) hb
    (fun z hz ↦ by
      have hi := sheet_on_good CI spoken itemsI spokenI hz.1 (windowsI z hz.1)
      have hn := sheet_on_good CN spoken itemsN spokenN hz.2 (windowsN z hz.2)
      have h0I := learningRun_latency_nonneg CI (CI.reportSlot spoken z m) z
      have h0N := learningRun_latency_nonneg CN (CN.reportSlot spoken z m) z
      rw [cleanI z hi.1, cleanN z hn.1]
      unfold LearningRun.reportTime at hi hn ⊢
      rw [max_eq_left h0I, max_eq_left h0N]
      linarith [hi.2.1, hn.2.2])
  have hN' : SN =ᵐ[CN.data.μ] fun z ↦ max (SN z) 0 := by rw [sameMeasure]; exact hN
  rw [integral_congr_ae hI, integral_congr_ae hN', sameMeasure]
  exact hm

/-- For any case of noise. At the constant case this theorem is `result_03_15_clause_2`. -/
theorem result_03_15_clause_2_general (CI CN : NoiseLearning Ω N n T Λ J 𝒩)
    (spoken : Finset (Fin N)) {m : ℕ} (itemsI itemsN : Fin (m + 1) → SheetItem N)
    (spokenI : ∀ j, (itemsI j).answer ∈ spoken) (spokenN : ∀ j, (itemsN j).answer ∈ spoken)
    (windowsI : ∀ z ∈ CI.run.good, SheetWindows CI.run spoken itemsI z)
    (windowsN : ∀ z ∈ CN.run.good, SheetWindows CN.run spoken itemsN z)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ) (SI SN : Ω → ℝ)
    (labI : ∀ᵐ z ∂CI.run.data.μ, 0 ≤ SI z) (labN : ∀ᵐ z ∂CN.run.data.μ, 0 ≤ SN z)
    (cleanI : ∀ z, CI.run.sheetClean spoken itemsI z → SI z = CI.run.reportTime spoken z m)
    (cleanN : ∀ z, CN.run.sheetClean spoken itemsN z → SN z = CN.run.reportTime spoken z m)
    (sourceGap : 0 < sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
      sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)
    (slowIntegrable : Integrable SI CI.run.data.μ)
    (fastL2 : MemLp SN 2 CI.run.data.μ) {M : ℝ} (hM : 0 ≤ M)
    (secondMoment : (∫ z, SN z ^ 2 ∂CI.run.data.μ) ≤ M ^ 2)
    (tailMargin : M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) <
      (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)) :
    (∫ z, SN z ∂CN.run.data.μ) < ∫ z, SI z ∂CI.run.data.μ := by
  have h := sheet_mean_gap CI.run CN.run spoken itemsI itemsN spokenI spokenN windowsI windowsN
    sameMeasure SI SN labI labN cleanI cleanN sourceGap.le slowIntegrable fastL2 hM secondMoment
  linarith

/-- For any case of noise. At the constant case this theorem is `result_03_15_clause_3`. -/
theorem result_03_15_clause_3_general (CI CN : NoiseLearning Ω N n T Λ J 𝒩)
    (spoken : Finset (Fin N)) {m : ℕ} (itemsI itemsN : Fin (m + 1) → SheetItem N)
    (spokenI : ∀ j, (itemsI j).answer ∈ spoken) (spokenN : ∀ j, (itemsN j).answer ∈ spoken)
    (windowsI : ∀ z ∈ CI.run.good, SheetWindows CI.run spoken itemsI z)
    (windowsN : ∀ z ∈ CN.run.good, SheetWindows CN.run spoken itemsN z)
    (sameMeasure : CN.run.data.μ = CI.run.data.μ) (SI SN : Ω → ℝ)
    (labI : ∀ᵐ z ∂CI.run.data.μ, 0 ≤ SI z) (labN : ∀ᵐ z ∂CN.run.data.μ, 0 ≤ SN z)
    (cleanI : ∀ z, CI.run.sheetClean spoken itemsI z → SI z = CI.run.reportTime spoken z m)
    (cleanN : ∀ z, CN.run.sheetClean spoken itemsN z → SN z = CN.run.reportTime spoken z m)
    (sourceGap : 0 < sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
      sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)
    (slowIntegrable : Integrable SI CI.run.data.μ)
    (fastL2 : MemLp SN 2 CI.run.data.μ) {M : ℝ} (hM : 0 ≤ M)
    (secondMoment : (∫ z, SN z ^ 2 ∂CI.run.data.μ) ≤ M ^ 2)
    (tailMargin : M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) <
      (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν)) :
    (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν) -
        M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) ≤
      (∫ z, SI z ∂CI.run.data.μ) - (∫ z, SN z ∂CN.run.data.μ) ∧
    0 < (1 - (CI.run.control.failure + CN.run.control.failure)) *
        (sheetLower itemsI CI.run.data.toPhysicalNoiseData.data.activity.ν -
          sheetUpper itemsN CN.run.data.toPhysicalNoiseData.data.activity.ν) -
        M * Real.sqrt (CI.run.control.failure + CN.run.control.failure) :=
  ⟨sheet_mean_gap CI.run CN.run spoken itemsI itemsN spokenI spokenN windowsI windowsN
    sameMeasure SI SN labI labN cleanI cleanN sourceGap.le slowIntegrable fastL2 hM
    secondMoment, by linarith⟩

end
end MindFormal
