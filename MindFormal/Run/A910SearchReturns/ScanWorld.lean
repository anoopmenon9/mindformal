import MindFormal.Run.A910SearchReturns.ScanTarget
import MindFormal.Run.A910SearchReturns.ScanCalendar
set_option linter.style.header false
set_option linter.style.longLine false

/-! The scan family's one-pass calendar. With action bar 0 an act always
qualifies, so the k-th act falls at 30k for k ≤ 26 and none later; the
record's slot k is that act. While every act from 450 has been a next act the
world shows the distractor feature, so by strong induction on the acts the
next act wins every act through the target's appearance; the target item then
makes the accept act win the following one. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory MindFormal.CompanionNoisePilot
open scoped NNReal

variable {G : PhysicalGlobalData 4 1 Unit Unit} {n K : ℕ} {b : ℝ}

/-- The run's action record on [0,780]. -/
abbrev scanHist (G : PhysicalGlobalData 4 1 Unit Unit) : FiniteActionHistory (Fin 4) :=
  nativeActionHistory (G.native 780 false)

theorem ScanSetup.act_guard (S : ScanSetup G n K) (t : ℝ) (i : Fin 4) :
    G.reads.guards false (G.realPath t) i = if 2 ≤ i.val then mindActivity (G.state t) i else -1 := by
  rw [S.reads]
  simp [PhysicalNativeReads.guards, scanReads, physicalReadState]
  rfl

theorem ScanSetup.act_score (S : ScanSetup G n K) (t : ℝ) (i : Fin 4) :
    G.reads.scores false (G.realPath t) i = mindActivity (G.state t) i := by
  rw [S.reads]
  simp [PhysicalNativeReads.scores, scanReads, physicalReadState]
  rfl

theorem scan_slot_some {k : ℕ} {t : ℝ} {i : Fin 4}
    (he : ((G.native 780 false).search k).event = some (t, i)) : (scanHist G).val k = (t, Sum.inl i) := by
  simp [scanHist, nativeActionHistory, he]

theorem scan_slot_none {k : ℕ} (he : ((G.native 780 false).search k).event = none) :
    (scanHist G).val k = emptyActionSlot (Fin 4) := by
  simp [scanHist, nativeActionHistory, he]

/-- A window of the act calendar from 420. -/
theorem exists_window {s : ℝ} (h : 420 < s) :
    ∃ m : ℕ, ((14 + m : ℕ) : ℝ) * 30 < s ∧ s ≤ ((15 + m : ℕ) : ℝ) * 30 := by
  have h14 : 14 < ⌈s / 30⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
  obtain ⟨c, hc⟩ : ∃ c, ⌈s / 30⌉₊ = 15 + c := ⟨⌈s / 30⌉₊ - 15, by omega⟩
  have h1 := Nat.le_ceil (s / 30)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ s / 30 by linarith)
  rw [hc] at h1 h2
  push_cast at h1 h2
  exact ⟨c, by push_cast; linarith, by push_cast; linarith⟩

theorem ScanSetup.act_none (S : ScanSetup G n K) {k : ℕ} (hk : 26 < k) :
    ((G.native 780 false).search k).event = none :=
  calendar_none (G.native 780 false) k (by
    rw [S.action_pause]
    have : (27 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)

variable (S : ScanSetup G n K)
include S

/-- The strict-past record at s: the act at 30k once 30k < s. -/
theorem ScanSetup.past_slot {lab : ℕ → Fin 4}
    (hlab : ∀ k ≤ 26, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k))
    {s : ℝ} (hs : s ≤ 780) (k : ℕ) :
    (actionPast s (scanHist G)).val k =
      if (k : ℝ) * 30 < s then ((k : ℝ) * 30, Sum.inl (lab k)) else emptyActionSlot (Fin 4) := by
  simp only [actionPast]
  by_cases hk : k ≤ 26
  · rw [scan_slot_some (hlab k hk)]
  · rw [scan_slot_none (S.act_none (by omega))]
    have : ¬ (k : ℝ) * 30 < s := by
      have : (27 : ℝ) ≤ k := by exact_mod_cast (by omega : 27 ≤ k)
      linarith
    simp only [this, ite_false]
    split_ifs <;> rfl

/-- The world's count of acts from 450 in the m-th window. -/
theorem ScanSetup.count_eq {lab : ℕ → Fin 4}
    (hlab : ∀ k ≤ 26, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k))
    {m : ℕ} {s : ℝ} (h1 : ((14 + m : ℕ) : ℝ) * 30 < s) (h2 : s ≤ ((15 + m : ℕ) : ℝ) * 30)
    (hs : s ≤ 780) : scanCount (actionPast s (scanHist G)) = m := by
  push_cast at h1 h2
  have hm : m < 12 := by
    have : (m : ℝ) < 12 := by linarith
    exact_mod_cast this
  unfold scanCount
  calc _ = ∑ k ∈ Finset.range 64, (if k ∈ Finset.Ico 15 (15 + m) then 1 else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [S.past_slot hlab hs k]
          by_cases hks : (k : ℝ) * 30 < s
          · simp only [hks, ite_true]
            by_cases hB : k ∈ Finset.Ico 15 (15 + m)
            · rw [ite_eq_left hB, ite_eq_left]
              rw [Finset.mem_Ico] at hB
              have h15 : (15 : ℝ) ≤ k := by exact_mod_cast hB.1
              exact ⟨Sum.inl_ne_inr, by linarith⟩
            · rw [ite_eq_right hB, ite_eq_right]
              rintro ⟨-, hA⟩
              apply hB; rw [Finset.mem_Ico]
              have h15 : (15 : ℝ) ≤ k := by linarith
              have hlt : (k : ℝ) < 15 + m := by linarith
              exact ⟨by exact_mod_cast h15, by exact_mod_cast hlt⟩
          · simp only [hks, ite_false]
            have hk : k ∉ Finset.Ico 15 (15 + m) := by
              rw [Finset.mem_Ico]; rintro ⟨-, hb⟩
              have : (k : ℝ) ≤ 14 + m := by exact_mod_cast (by omega : k ≤ 14 + m)
              exact hks (by linarith)
            simp [hk, emptyActionSlot]
    _ = m := by
      rw [Finset.sum_boole]
      have : (Finset.range 64).filter (fun k ↦ k ∈ Finset.Ico 15 (15 + m)) = Finset.Ico 15 (15 + m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this]; simp

/-- The world's accept test reads an accept act from 450 strictly before s. -/
theorem ScanSetup.accepted_iff {lab : ℕ → Fin 4}
    (hlab : ∀ k ≤ 26, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k))
    {s : ℝ} (hs : s ≤ 780) :
    scanAccepted (actionPast s (scanHist G)) ↔
      ∃ k : ℕ, k < 64 ∧ (k : ℝ) * 30 < s ∧ 450 ≤ (k : ℝ) * 30 ∧ lab k = 2 := by
  unfold scanAccepted
  constructor
  · rintro ⟨k, hk1, hk2⟩
    rw [S.past_slot hlab hs k] at hk1 hk2
    by_cases hks : ((k : ℕ) : ℝ) * 30 < s
    · simp only [hks, ite_true] at hk1 hk2
      exact ⟨k, k.2, hks, hk2, Sum.inl_injective hk1⟩
    · simp [hks, emptyActionSlot] at hk1
  · rintro ⟨k, hk, hks, h450, hl⟩
    refine ⟨⟨k, hk⟩, ?_, ?_⟩ <;> rw [S.past_slot hlab hs k] <;> simp [hks, hl, h450]

/-- After an accept act from 450, or once the count passes n, the world is blank. -/
theorem ScanSetup.input_zero_of {s : ℝ} (h440 : 440 ≤ s) (hs : s ≤ 780)
    (h : scanAccepted (actionPast s (scanHist G)) ∨ n < scanCount (actionPast s (scanHist G))) :
    G.input s = 0 := by
  rw [S.input s ⟨by linarith, hs⟩]
  funext i
  simp only [scanRead, show ¬ s < 200 by linarith, show ¬ s < 240 by linarith,
    show ¬ s < 440 by linarith, ite_false]
  rw [ite_eq_left h]; rfl

/-- In the m-th window with no accept act yet and m ≤ n, the world shows the target if m = K
and the distractor otherwise. -/
theorem ScanSetup.input_window {lab : ℕ → Fin 4}
    (hlab : ∀ k ≤ 26, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k))
    {m : ℕ} {s : ℝ} (h440 : 440 ≤ s) (h1 : ((14 + m : ℕ) : ℝ) * 30 < s)
    (h2 : s ≤ ((15 + m : ℕ) : ℝ) * 30) (hs : s ≤ 780)
    (hacc : ∀ k, 15 ≤ k → k < 15 + m → lab k ≠ 2) (hmn : m ≤ n) :
    G.input s = if m = K then fOnly else dOnly := by
  rw [S.input s ⟨by linarith, hs⟩]
  have hc := S.count_eq hlab h1 h2 hs
  have ha : ¬ scanAccepted (actionPast s (scanHist G)) := by
    rw [S.accepted_iff hlab hs]
    rintro ⟨k, -, hks, h450, hl⟩
    push_cast at h2
    have h15 : 15 ≤ k := by
      have : (15 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have hlt : k < 15 + m := by
      have : (k : ℝ) < 15 + m := by linarith
      exact_mod_cast this
    exact hacc k h15 hlt hl
  funext i
  simp only [scanRead, show ¬ s < 200 by linarith, show ¬ s < 240 by linarith,
    show ¬ s < 440 by linarith, ite_false]
  rw [ite_eq_right (show ¬ (scanAccepted (actionPast s (scanHist G)) ∨
    n < scanCount (actionPast s (scanHist G))) by
      rw [hc]; rintro (h | h)
      · exact ha h
      · omega)]
  rw [hc]
  by_cases hmK : m = K <;> simp [hmK, fOnly, dOnly]

variable (hn : ScanNoise G b) (hb : b ≤ 1 / 10 ^ 8)
include hn hb

/-- Some act always qualifies on [0,780]: the accept act's activity is nonnegative. -/
theorem ScanSetup.act_qualifies :
    ∀ t ∈ Icc (0 : ℝ) 780, ∃ w, 0 ≤ G.reads.guards false (G.realPath t) w := by
  intro t ht
  refine ⟨2, ?_⟩
  rw [S.act_guard, ite_eq_left (by decide : 2 ≤ (2 : Fin 4).val)]
  exact (S.activity_box hn hb t ht 2).1

/-- The k-th act falls at 30k for every k ≤ 26. -/
theorem ScanSetup.act_times : ∃ lab : ℕ → Fin 4, ∀ k ≤ 26,
    ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k) := by
  have h := always_calendar (G.native 780 false) (S.act_qualifies hn hb)
  have h' : ∀ k : ℕ, ∃ i : Fin 4, k ≤ 26 →
      ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i) := by
    intro k
    by_cases hk : k ≤ 26
    · have hk' : (k : ℝ) * G.pause false ≤ 780 := by
        rw [S.action_pause]
        have : (k : ℝ) ≤ 26 := by exact_mod_cast hk
        linarith
      obtain ⟨i, hi⟩ := h k hk'
      exact ⟨i, fun _ ↦ by rw [hi, S.action_pause]⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose lab hlab using h'
  exact ⟨lab, hlab⟩

/-- A strictly dominant act content wins the act at 30k. -/
theorem ScanSetup.act_label {k : ℕ} (hk : k ≤ 26) (w : Fin 4) (hw : 2 ≤ w.val)
    (hd : ∀ j : Fin 4, j ≠ w → 2 ≤ j.val →
      mindActivity (G.state ((k : ℝ) * 30)) j < mindActivity (G.state ((k : ℝ) * 30)) w) :
    ((G.native 780 false).search k).event = some ((k : ℝ) * 30, w) := by
  have hp := S.action_pause
  have hk26 : (k : ℝ) ≤ 26 := by exact_mod_cast hk
  have hk' : (k : ℝ) * G.pause false ≤ 780 := by rw [hp]; linarith
  have h := always_calendar_label (G.native 780 false) (S.act_qualifies hn hb) k hk' w
    (by
      rw [S.act_guard, ite_eq_left hw, hp]
      exact (S.activity_box hn hb _ ⟨by positivity, by linarith⟩ w).1)
    (fun j hj hq ↦ by
      rw [S.act_guard] at hq
      rw [S.act_score, S.act_score, hp]
      by_cases h2 : 2 ≤ j.val
      · exact hd j hj h2
      · rw [ite_eq_right h2] at hq; norm_num at hq)
  have e : (k : ℝ) * G.pause false = (k : ℝ) * 30 := by rw [hp]
  rwa [e] at h

omit hn hb in
/-- Before the j-th act, with every earlier act from 450 a non-accept and every window count
at most n and not K, the world shows the distractor feature from 440. -/
theorem ScanSetup.distractor_input {lab : ℕ → Fin 4}
    (hlab : ∀ k ≤ 26, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k))
    {j : ℕ} (hj : j ≤ 26) (hm : ∀ m : ℕ, 14 + m < j → m ≤ n ∧ m ≠ K)
    (hl : ∀ k, 15 ≤ k → k < j → lab k ≠ 2) :
    ∀ s ∈ Icc (440 : ℝ) ((j : ℝ) * 30), G.input s = dOnly := by
  intro s hs
  have hj26 : (j : ℝ) ≤ 26 := by exact_mod_cast hj
  obtain ⟨m, h1, h2⟩ := exists_window (show (420 : ℝ) < s by linarith [hs.1])
  have hmj : 14 + m < j := by
    have : ((14 + m : ℕ) : ℝ) < j := by linarith [hs.2]
    exact_mod_cast this
  obtain ⟨hmn, hmK⟩ := hm m hmj
  rw [S.input_window hlab hs.1 h1 h2 (by linarith [hs.2]) (fun k hk1 hk2 ↦ hl k hk1 (by omega)) hmn,
    ite_eq_right hmK]

/-- While the window counts stay at most n and differ from K, the acts 15..J are next acts. -/
theorem ScanSetup.next_acts {lab : ℕ → Fin 4}
    (hlab : ∀ k ≤ 26, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k))
    {J : ℕ} (hJ : J ≤ 25) (hm : ∀ m : ℕ, 14 + m < J → m ≤ n ∧ m ≠ K) :
    ∀ j, 15 ≤ j → j ≤ J → lab j = 3 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj1 hjJ
  have hj15 : (15 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj25 : (j : ℝ) ≤ 25 := by exact_mod_cast (hjJ.trans hJ)
  have hT : (j : ℝ) * 30 ∈ Icc (450 : ℝ) 750 := ⟨by linarith, by linarith⟩
  have hd := S.distractor_input hlab (j := j) (by omega) (fun m hmj ↦ hm m (by omega))
    (fun k hk1 hk2 ↦ by rw [ih k hk2 hk1 (by omega)]; decide)
  have hx3 := S.next_lower hn hb hT hd (t := (j : ℝ) * 30) ⟨hT.1, le_rfl⟩
  have hx2 := S.accept_quiet hn hb hT hd (t := (j : ℝ) * 30) ⟨by linarith [hT.1], le_rfl⟩
  have he := S.act_label hn hb (k := j) (by omega) 3 (by decide) (fun i hi h2 ↦ by
    have : i = 2 := by
      fin_cases i <;> simp_all
    subst this; linarith)
  have := (hlab j (by omega)).symm.trans he
  simpa using this

/-- The present run: with the target at K the act at 450+30K is the accept act. -/
theorem ScanSetup.accept_act {lab : ℕ → Fin 4}
    (hlab : ∀ k ≤ 26, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, lab k))
    (hK1 : 1 ≤ K) (hKn : K ≤ n) (hK : K ≤ 11) : lab (15 + K) = 2 := by
  have hnext := S.next_acts hn hb hlab (J := 14 + K) (by omega) (fun m hm ↦ ⟨by omega, by omega⟩)
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK11 : (K : ℝ) ≤ 11 := by exact_mod_cast hK
  have hT : ((14 + K : ℕ) : ℝ) * 30 ∈ Icc (450 : ℝ) 750 := ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hd := S.distractor_input hlab (j := 14 + K) (by omega) (fun m hm ↦ ⟨by omega, by omega⟩)
    (fun k hk1 hk2 ↦ by rw [hnext k hk1 (by omega)]; decide)
  have hf : ∀ s ∈ Ioc (((14 + K : ℕ) : ℝ) * 30) (((14 + K : ℕ) : ℝ) * 30 + 30), G.input s = fOnly := by
    intro s hs
    rw [S.input_window hlab (m := K) (by linarith [hs.1, hT.1]) hs.1
      (by push_cast at hs ⊢; linarith [hs.2]) (by linarith [hs.2, hT.2])
      (fun k hk1 hk2 ↦ by rw [hnext k hk1 (by omega)]; decide) hKn, ite_eq_left rfl]
  have hx2 := S.item_accept_end hn hb hT hd hf
  have hx3 := S.item_next_end hn hb hT hd hf
  have e : ((15 + K : ℕ) : ℝ) * 30 = ((14 + K : ℕ) : ℝ) * 30 + 30 := by push_cast; ring
  have he := S.act_label hn hb (k := 15 + K) (by omega) 2 (by decide) (fun i hi h2 ↦ by
    have : i = 3 := by
      fin_cases i <;> simp_all
    subst this
    rw [e]; linarith)
  have := (hlab (15 + K) (by omega)).symm.trans he
  simpa using this

/-- The focus clock never fires: attention bar 1 is above every activity in the box. -/
theorem ScanSetup.no_focus (k : ℕ) : ((G.native 780 true).search k).event = none := by
  cases he : ((G.native 780 true).search k).event with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨-, hH, hq⟩ := ((G.native 780 true).search k).attained p.1 p.2 he
    have h0 := native_event_time_lower (G.native 780 true) k p.1 p.2 he
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * G.pause true := by rw [S.focus_pause]; positivity
    have hq' : 0 ≤ min (mindActivity (G.state p.1) p.2 - 1 / 500000)
        (mindActivity (G.state p.1) p.2 - 1) := by
      rw [S.reads] at hq; exact hq
    have hx := (S.activity_box hn hb p.1 ⟨by linarith, hH⟩ p.2).2
    linarith [(le_min_iff.mp hq').2]

/-- The present run on one admitted instance: acts exactly every 30 through 780; with the
target at K (1 ≤ K ≤ n ≤ 11) the acts at 450,…,420+30K are next acts and the act at 450+30K is
the accept act; the world shows the distractor feature on [440,420+30K], the target on
(420+30K,450+30K] and nothing after the accept. -/
theorem ScanSetup.present_run (hK1 : 1 ≤ K) (hKn : K ≤ n) (hK : K ≤ 11) :
    (∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i)) ∧
    (∀ k : ℕ, 26 < k → ((G.native 780 false).search k).event = none) ∧
    (∀ k : ℕ, ((G.native 780 true).search k).event = none) ∧
    (∀ j : ℕ, j < K → ((G.native 780 false).search (15 + j)).event = some (450 + 30 * (j : ℝ), 3)) ∧
    ((G.native 780 false).search (15 + K)).event = some (450 + 30 * (K : ℝ), 2) ∧
    (∀ s ∈ Icc (440 : ℝ) (420 + 30 * K), G.input s = dOnly) ∧
    (∀ s ∈ Ioc (420 + 30 * (K : ℝ)) (450 + 30 * K), G.input s = fOnly) ∧
    (∀ s ∈ Ioc (450 + 30 * (K : ℝ)) 780, G.input s = 0) := by
  obtain ⟨lab, hlab⟩ := S.act_times hn hb
  have hnext := S.next_acts hn hb hlab (J := 14 + K) (by omega) (fun m hm ↦ ⟨by omega, by omega⟩)
  have hacc := S.accept_act hn hb hlab hK1 hKn hK
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK11 : (K : ℝ) ≤ 11 := by exact_mod_cast hK
  have hd := S.distractor_input hlab (j := 14 + K) (by omega) (fun m hm ↦ ⟨by omega, by omega⟩)
    (fun k hk1 hk2 ↦ by rw [hnext k hk1 (by omega)]; decide)
  refine ⟨fun k hk ↦ ⟨lab k, hlab k hk⟩, fun k hk ↦ S.act_none hk, S.no_focus hn hb,
    fun j hj ↦ ?_, ?_, fun s hs ↦ hd s ⟨hs.1, by push_cast; linarith [hs.2]⟩, fun s hs ↦ ?_,
    fun s hs ↦ ?_⟩
  · rw [hlab (15 + j) (by omega), hnext (15 + j) (by omega) (by omega)]; push_cast; ring_nf
  · rw [hlab (15 + K) (by omega), hacc]; push_cast; ring_nf
  · rw [S.input_window hlab (m := K) (by linarith [hs.1]) (by push_cast; linarith [hs.1])
      (by push_cast; linarith [hs.2]) (by linarith [hs.2])
      (fun k hk1 hk2 ↦ by rw [hnext k hk1 (by omega)]; decide) hKn, ite_eq_left rfl]
  · refine S.input_zero_of (by linarith [hs.1]) hs.2 (Or.inl ?_)
    rw [S.accepted_iff hlab hs.2]
    exact ⟨15 + K, by omega, by push_cast; linarith [hs.1], by push_cast; linarith, hacc⟩

/-- The absent run (n < K, n ≤ 10): the acts at 450,…,450+30n are next acts, the world shows
the distractor feature on [440,450+30n] and the list is closed after the n-th next act. -/
theorem ScanSetup.absent_run (hnK : n < K) (hn10 : n ≤ 10) :
    (∀ k : ℕ, k ≤ 26 → ∃ i, ((G.native 780 false).search k).event = some ((k : ℝ) * 30, i)) ∧
    (∀ k : ℕ, 26 < k → ((G.native 780 false).search k).event = none) ∧
    (∀ k : ℕ, ((G.native 780 true).search k).event = none) ∧
    (∀ j : ℕ, j ≤ n → ((G.native 780 false).search (15 + j)).event = some (450 + 30 * (j : ℝ), 3)) ∧
    (∀ s ∈ Icc (440 : ℝ) (450 + 30 * n), G.input s = dOnly) ∧
    (∀ s ∈ Ioc (450 + 30 * (n : ℝ)) 780, G.input s = 0) := by
  obtain ⟨lab, hlab⟩ := S.act_times hn hb
  have hnext := S.next_acts hn hb hlab (J := 15 + n) (by omega) (fun m hm ↦ ⟨by omega, by omega⟩)
  have hn10' : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
  have hd := S.distractor_input hlab (j := 15 + n) (by omega) (fun m hm ↦ ⟨by omega, by omega⟩)
    (fun k hk1 hk2 ↦ by rw [hnext k hk1 (by omega)]; decide)
  refine ⟨fun k hk ↦ ⟨lab k, hlab k hk⟩, fun k hk ↦ S.act_none hk, S.no_focus hn hb,
    fun j hj ↦ ?_, fun s hs ↦ hd s ⟨hs.1, by push_cast; linarith [hs.2]⟩, fun s hs ↦ ?_⟩
  · rw [hlab (15 + j) (by omega), hnext (15 + j) (by omega) (by omega)]; push_cast; ring_nf
  · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨m, h1, h2⟩ := exists_window (show (420 : ℝ) < s by linarith [hs.1])
    have hnm : n < m := by
      have : (n : ℝ) < m := by push_cast at h2; linarith [hs.1]
      exact_mod_cast this
    exact S.input_zero_of (by linarith [hs.1]) hs.2
      (Or.inr (by rw [S.count_eq hlab h1 h2 hs.2]; exact hnm))

end
end MindFormal.A910SearchReturns
