/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.NativeSched
import MindFormal.Run.A1067NativeFlowKernel.Search
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The functional reads the native records off the flow** (P3-61 C.3–C.4). For one stimulus,
on the ground of a native run, the flow data `Ψ_R` hold the run's start and, for each word, the
localized flow's continuous version at radius `R`. Once `R` exceeds the run's size on `[0, H]`,
the deterministic functional applied to `Ψ_R` reproduces, step by step, the native focus record
(each step's path is the flow along the schedule truncated after the foci so far, which is the run
up to the next focus), and then the native first-action record: the action indicator and the
first-action label indicators of the functional are those of the run, almost surely. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology

variable {N n p q m k : ℕ} [NeZero N] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ}

/-! ### Truncated schedules -/

open Classical in
/-- **A random schedule truncated after its first `j` foci**: later foci at `H` with label `0`. -/
def RSched.trunc {H : ℝ≥0} (S : RSched ℱ H k N) (j : ℕ) : RSched ℱ H k N where
  time i ω := if (i : ℕ) < j then S.time i ω else H
  time_le i ω := by
    split_ifs
    exacts [S.time_le i ω, le_rfl]
  label ω i := if (i : ℕ) < j then S.label ω i else 0
  stopping i := by
    by_cases h : (i : ℕ) < j
    · simpa [h] using S.stopping i
    · simpa [h] using isStoppingTime_const ℱ H
  known i l t := by
    by_cases h : (i : ℕ) < j
    · simpa [h] using S.known i l t
    · simp only [h, ↓reduceIte]
      exact (MeasurableSet.const _).inter (MeasurableSet.const _)

theorem RSched.trunc_times {H : ℝ≥0} (S : RSched ℱ H k N) (j : ℕ) (ω : Ω) :
    (S.trunc j).times ω = fun i : Fin k ↦ if (i : ℕ) < j then (S.time i ω : ℝ) else H := by
  funext i
  simp only [RSched.times, RSched.trunc]
  split_ifs <;> rfl

/-- Before the `j`-th focus of a schedule with ordered times, the truncation attends as the
schedule. -/
theorem RSched.trunc_mode_eq {H ρ : ℝ≥0} (S : RSched ℱ H k N)
    (hmono : ∀ ω (i i' : Fin k), i ≤ i' → S.time i ω ≤ S.time i' ω) (j : Fin k) {u : ℝ≥0}
    {ω : Ω} (hu : u ≤ S.time j ω) : (S.trunc j).mode ρ (u, ω) = S.mode ρ (u, ω) := by
  classical
  funext l
  have hiff : (S.trunc j).mode ρ (u, ω) l = 1 ↔ S.mode ρ (u, ω) l = 1 := by
    rw [RSched.mode_eq_one_iff, RSched.mode_eq_one_iff]
    constructor
    · rintro ⟨i, hl, h1, h2⟩
      by_cases hij : (i : ℕ) < j
      · have e1 : (S.trunc j).label ω i = S.label ω i := by
          unfold RSched.trunc; simp only [hij, ↓reduceIte]
        have e2 : (S.trunc j).time i ω = S.time i ω := by
          unfold RSched.trunc; simp only [hij, ↓reduceIte]
        refine ⟨i, e1.symm.trans hl, ?_, ?_⟩
        · rw [← e2]; exact h1
        · rw [← e2]; exact h2
      · have e2 : (S.trunc j).time i ω = H := by
          unfold RSched.trunc; simp only [hij, ↓reduceIte]
        rw [e2] at h1
        exact absurd (hu.trans (S.time_le j ω)) (not_le.mpr h1)
    · rintro ⟨i, hl, h1, h2⟩
      by_cases hij : (i : ℕ) < j
      · have e1 : (S.trunc j).label ω i = S.label ω i := by
          unfold RSched.trunc; simp only [hij, ↓reduceIte]
        have e2 : (S.trunc j).time i ω = S.time i ω := by
          unfold RSched.trunc; simp only [hij, ↓reduceIte]
        refine ⟨i, e1.trans hl, ?_, ?_⟩
        · rw [e2]; exact h1
        · rw [e2]; exact h2
      · have hji : j ≤ i := Fin.le_def.mpr (not_lt.mp hij)
        have := (hu.trans (hmono ω j i hji))
        exact absurd h1 (not_lt.mpr this)
  rcases schedMode_binary H ρ ((S.trunc j).label ω) ((S.trunc j).times ω) u l with h | h
  · have h' : (S.trunc j).mode ρ (u, ω) l = 0 := h
    rcases schedMode_binary H ρ (S.label ω) (S.times ω) u l with g | g
    · exact h'.trans g.symm
    · have g' : S.mode ρ (u, ω) l = 1 := g
      have := hiff.mpr g'
      rw [h'] at this
      norm_num at this
  · have h' : (S.trunc j).mode ρ (u, ω) l = 1 := h
    rw [h', hiff.mp h']

/-- The full truncation attends as the schedule. -/
theorem RSched.trunc_k_mode {H ρ : ℝ≥0} (S : RSched ℱ H k N) (z : ℝ≥0 × Ω) :
    (S.trunc k).mode ρ z = S.mode ρ z := by
  have ht : (S.trunc k).times z.2 = S.times z.2 := by
    rw [RSched.trunc_times]
    funext i
    simp [RSched.times, i.2]
  have hl : (S.trunc k).label z.2 = S.label z.2 := by
    funext i
    simp [RSched.trunc]
  simp only [RSched.mode, ht, hl]

/-! ### The flow data of a version -/

variable {H : ℝ≥0}

/-- The continuous flow map of a version at a stimulus, radius and word. -/
def flowMapOf (R : ℝ≥0)
    {Y : (Fin k → Fin N) → Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q)}
    (hYc : ∀ w ω, Continuous fun θ ↦ Y w θ ω) (z : ℝ) (ω : Ω) (w : Fin k → Fin N) :
    C(St N n p q × (Fin k → ℝ), C(HorizonTime (H : ℝ), St N n p q)) :=
  ⟨fun x ↦ Y w (mkPar (clampBox R x.1) z x.2) ω,
    (hYc w ω).comp (continuous_mkPar.comp (((clampBox_lipschitz R).continuous.comp
      continuous_fst).prodMk (continuous_const.prodMk continuous_snd)))⟩

/-- **The flow data** `Ψ_R(z, ω)`: the start and the flow maps. -/
def flowData (R : ℝ≥0)
    {Y : (Fin k → Fin N) → Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q)}
    (hYc : ∀ w ω, Continuous fun θ ↦ Y w θ ω) (z : ℝ) (s : Ω → St N n p q) (ω : Ω) :
    FData (St N n p q) k N H :=
  (s ω, flowMapOf R hYc z ω)

open Classical in
/-- The path of one-hot step data is the flow at that word. -/
theorem stepPath_oneHot (e : FData (St N n p q) k N H) (t : Fin k → ℝ) (w₀ : Fin k → Fin N)
    (r : ℝ) :
    stepPath e (t, fun w ↦ if w = w₀ then 1 else 0, r) = e.2 w₀ (e.1, t) := by
  simp only [stepPath]
  rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ by simp [hw]) (by simp)]
  simp

theorem RSched.trunc_succ_times {H : ℝ≥0} (S : RSched ℱ H k N) {j : ℕ} (hj : j < k) (ω : Ω) :
    (S.trunc (j + 1)).times ω =
      Function.update ((S.trunc j).times ω) ⟨j, hj⟩ (S.time ⟨j, hj⟩ ω) := by
  rw [RSched.trunc_times, RSched.trunc_times]
  funext i
  by_cases hij : i = ⟨j, hj⟩
  · subst hij; simp
  · have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    rw [Function.update_of_ne hij]
    by_cases h : (i : ℕ) < j
    · simp [h, Nat.lt_succ_of_lt h]
    · have h' : ¬ (i : ℕ) < j + 1 := by omega
      simp [h, h']

theorem RSched.trunc_succ_label {H : ℝ≥0} (S : RSched ℱ H k N) {j : ℕ} (hj : j < k) (ω : Ω) :
    (S.trunc (j + 1)).label ω = Function.update ((S.trunc j).label ω) ⟨j, hj⟩ (S.label ω ⟨j, hj⟩)
        := by
  funext i
  by_cases hij : i = ⟨j, hj⟩
  · subst hij; simp [RSched.trunc]
  · have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    rw [Function.update_of_ne hij]
    by_cases h : (i : ℕ) < j
    · have h' : (i : ℕ) < j + 1 := by omega
      have e1 : (S.trunc (j + 1)).label ω i = S.label ω i := by
        unfold RSched.trunc; simp only [h', ↓reduceIte]
      have e2 : (S.trunc j).label ω i = S.label ω i := by
        unfold RSched.trunc; simp only [h, ↓reduceIte]
      rw [e1, e2]
    · have h' : ¬ (i : ℕ) < j + 1 := by omega
      have e1 : (S.trunc (j + 1)).label ω i = 0 := by
        unfold RSched.trunc; simp only [h', ↓reduceIte]
      have e2 : (S.trunc j).label ω i = 0 := by
        unfold RSched.trunc; simp only [h, ↓reduceIte]
      rw [e1, e2]

theorem RSched.trunc_label_self {H : ℝ≥0} (S : RSched ℱ H k N) {j : ℕ} (hj : j < k) (ω : Ω) :
    (S.trunc j).label ω ⟨j, hj⟩ = 0 := by
  simp [RSched.trunc]

open Classical in
theorem oneHot_update_mul {w₀ : Fin k → Fin N} (j : Fin k) (hj : w₀ j = 0) (l : Fin N)
    (w : Fin k → Fin N) :
    (if Function.update w j 0 = w₀ then (1 : ℝ) else 0) * (if w j = l then 1 else 0) =
      if w = Function.update w₀ j l then 1 else 0 := by
  by_cases h : w = Function.update w₀ j l
  · subst h
    have h1 : Function.update (Function.update w₀ j l) j 0 = w₀ := by
      rw [Function.update_idem, ← hj, Function.update_eq_self]
    simp [h1]
  · rw [ite_eq_right h]
    by_cases h1 : Function.update w j 0 = w₀
    · have h2 : w j ≠ l := by
        intro h2
        apply h
        rw [← h1, Function.update_idem, ← h2, Function.update_eq_self]
      simp [h2]
    · simp [h1]

/-! ### The native step data -/

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Fin m → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

/-- The native focus schedule of a run at a sample, as a native schedule. -/
def fSched (E : NExp hB N n p q) (ω : Ω) :=
  carriedPathSchedule (E.observed.member ()).reads (E.observed.member ()).pause
    (E.observed.pause_positive ()) (E.observed.release () ω) H.property
    (processPath (E.observed.continuous ()) H ω) true

/-- The native action schedule of a run at a sample. -/
def aSched (E : NExp hB N n p q) (ω : Ω) :=
  carriedPathSchedule (E.observed.member ()).reads (E.observed.member ()).pause
    (E.observed.pause_positive ()) (E.observed.release () ω) H.property
    (processPath (E.observed.continuous ()) H ω) false

theorem fslot_eq_event (E : NExp hB N n p q) (j : ℕ) (ω : Ω) :
    fslot E H j ω = match ((fSched (H := H) E ω).search j).event with
      | none => emptyActionSlot (Fin N)
      | some p => (p.1, Sum.inl p.2) :=
  carriedPathRecord_val _ _ _ _ _ _ _ j

theorem aslot_eq_event (E : NExp hB N n p q) (ω : Ω) :
    (E.observed.records H ω () false).val.val 0 =
      match ((aSched (H := H) E ω).search 0).event with
      | none => emptyActionSlot (Fin N)
      | some p => (p.1, Sum.inl p.2) :=
  carriedPathRecord_val _ _ _ _ _ _ _ 0

/-- The focus guards and scores, and the action guards and scores, of a member's reads. -/
def readG (Rd : PhysicalNativeReads N n (Fin p)) (c : Bool) (v : St N n p q) : Fin N → ℝ :=
  Rd.guards c (physicalRetract v)

def readS (Rd : PhysicalNativeReads N n (Fin p)) (c : Bool) (v : St N n p q) : Fin N → ℝ :=
  Rd.scores c (physicalRetract v)

theorem continuous_readG (Rd : PhysicalNativeReads N n (Fin p)) (c : Bool) :
    Continuous (readG (q := q) Rd c) :=
  (Rd.guards c).continuous.comp continuous_physicalRetract

theorem continuous_readS (Rd : PhysicalNativeReads N n (Fin p)) (c : Bool) :
    Continuous (readS (q := q) Rd c) :=
  (Rd.scores c).continuous.comp continuous_physicalRetract

open Classical in
/-- The native next releases. -/
def nRel (E : NExp hB N n p q) (ρ : ℝ≥0) (ω : Ω) : ℕ → ℝ
  | 0 => 0
  | j + 1 => if SlotFull (fslot E H j ω) then (fslot E H j ω).1 + ρ else H + 1 + ρ

open Classical in
/-- **The native step data** after `j` foci. -/
def nData (E : NExp hB N n p q) (ρ : ℝ≥0) (j : ℕ) (ω : Ω) : SData k N :=
  (((nSched H k E).trunc j).times ω,
    fun w ↦ if w = ((nSched H k E).trunc j).label ω then 1 else 0, nRel (H := H) E ρ ω j)

theorem slotFull_iff_event (E : NExp hB N n p q) (j : ℕ) (ω : Ω) :
    SlotFull (fslot E H j ω) ↔ ((fSched (H := H) E ω).search j).event ≠ none := by
  rw [fslot_eq_event]
  cases ((fSched (H := H) E ω).search j).event with
  | none => simp [SlotFull, emptyActionSlot]
  | some p => simp [SlotFull]

theorem slotFull_down (E : NExp hB N n p q) {i j : ℕ} (hij : i < j) (ω : Ω)
    (hj : SlotFull (fslot E H j ω)) : SlotFull (fslot E H i ω) := by
  obtain ⟨l, hl, -⟩ := fslot_full E H j ω hj
  obtain ⟨c, hc⟩ := (fslot_chrono E H ω).2.2.1 i j l hij (congrArg Prod.snd hl)
  change (fslot E H i ω).2 ≠ Sum.inr ()
  rw [show (fslot E H i ω).2 = Sum.inl c from hc]
  exact Sum.inl_ne_inr

theorem nTime_mono (E : NExp hB N n p q) (ω : Ω) (i i' : Fin k) (hii : i ≤ i') :
    nTime H k E i ω ≤ nTime H k E i' ω := by
  rcases eq_or_lt_of_le hii with h | h
  · rw [h]
  by_cases hf : SlotFull (fslot E H i' ω)
  · have hfi := slotFull_down E h ω hf
    obtain ⟨l, hl, -⟩ := fslot_full E H i' ω hf
    obtain ⟨c, hc, -⟩ := fslot_full E H i ω hfi
    have hlt := (fslot_chrono E H ω).2.1 i i' c l h (congrArg Prod.snd hc)
      (congrArg Prod.snd hl)
    simp only [nTime, hf, hfi, ↓reduceIte]
    exact min_le_min le_rfl (Real.toNNReal_le_toNNReal hlt.le)
  · have : nTime H k E i' ω = H := by simp [nTime, hf]
    rw [this]
    exact (nSched H k E).time_le i ω

/-- **The native releases**: while every earlier focus happened, the `j`-th search opens at the
native release. -/
theorem fSched_release (E : NExp hB N n p q) {ρ : ℝ≥0}
    (hρ : (E.observed.member ()).pause true = ρ) (ω : Ω) :
    ∀ j, (∀ i < j, SlotFull (fslot E H i ω)) →
      (fSched (H := H) E ω).release j = nRel (H := H) E ρ ω j := by
  intro j
  induction j with
  | zero => intro _; exact (fSched (H := H) E ω).initial_release
  | succ j ih =>
    intro hall
    have hj := hall j (Nat.lt_succ_self j)
    have hne := (slotFull_iff_event E j ω).mp hj
    obtain ⟨⟨a, l⟩, he⟩ := Option.ne_none_iff_exists'.mp hne
    have hnext := (fSched (H := H) E ω).next_release j a l he
    have hslot : fslot E H j ω = (a, Sum.inl l) := by rw [fslot_eq_event, he]
    rw [hnext]
    simp only [nRel]
    rw [ite_eq_left hj, hslot, hρ]

/-- The time up to which the path of step `j` must be the run. -/
def stepHorizon (E : NExp hB N n p q) (j : ℕ) (ω : Ω) : ℝ :=
  if h : j < k then (nTime H k E ⟨j, h⟩ ω : ℝ) else H

theorem nLabel_of_slot (E : NExp hB N n p q) {j : Fin k} {ω : Ω} {a : ℝ} {l : Fin N}
    (h : fslot E H j ω = (a, Sum.inl l)) : nLabel H k E ω j = l := by
  simp only [nLabel, h]

theorem nLabel_of_empty (E : NExp hB N n p q) {j : Fin k} {ω : Ω}
    (h : ¬ SlotFull (fslot E H j ω)) : nLabel H k E ω j = 0 := by
  have h' : (fslot E H j ω).2 = Sum.inr () := by
    by_contra hc
    exact h hc
  simp only [nLabel, h']

set_option maxHeartbeats 800000 in
-- The step unfolds the hit, the selection and the three components of the data.
/-- **Pathwise, the functional's step data are the native ones**, given that the path of each
step is the run up to that step's focus. -/
theorem iterData_eq_nData (E : NExp hB N n p q) (ω : Ω)
    (hrel : ∀ c, E.observed.release () ω c = 0) {ρ : ℝ≥0}
    (hρ : (E.observed.member ()).pause true = ρ)
    (e : FData (St N n p q) k N H)
    (hag : ∀ j ≤ k, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ≤ stepHorizon (H := H) (k := k) E j ω →
      stepPath e (nData (H := H) (k := k) E ρ j ω) t = processPath (E.observed.continuous ()) H ω
          t) :
    ∀ j ≤ k, iterData H (readG (E.observed.member ()).reads true)
      (readS (E.observed.member ()).reads true) ρ j e = nData (H := H) E ρ j ω := by
  classical
  set mR := (E.observed.member ()).reads
  set zX := processPath (E.observed.continuous ()) H ω
  intro j
  induction j with
  | zero =>
    intro _
    simp only [iterData, nData, nRel]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · rw [RSched.trunc_times]; funext i; simp
    · funext w
      have hl : ((nSched H k E).trunc 0).label ω = 0 := by funext i; simp [RSched.trunc]
      simp [hl]
  | succ j ih =>
    intro hjk
    have hj : j < k := Nat.lt_of_succ_le hjk
    have IH := ih hj.le
    set d := nData (H := H) (k := k) E ρ j ω
    set P := stepPath e d
    set b := nRel (H := H) E ρ ω j
    set T := hitTime (gmax (readG mR true)) H (P, b)
    have hiter : iterData H (readG mR true) (readS mR true) ρ (j + 1) e =
        stepFn H (readG mR true) (readS mR true) ρ ⟨j, hj⟩ e d := by
      simp only [iterData, hj, ↓reduceDIte, IH]
    have hagj : ∀ t : HorizonTime (H : ℝ), (t : ℝ) ≤ (nTime H k E ⟨j, hj⟩ ω : ℝ) → P t = zX t :=
      fun t ht ↦ hag j hj.le t (by simpa [stepHorizon, hj] using ht)
    -- the hit and the selection
    have key : (T = if SlotFull (fslot E H j ω) then (fslot E H j ω).1 else H + 1) ∧
        ∀ l, selW H (readG mR true) (readS mR true) P T l =
          if l = nLabel H k E ω ⟨j, hj⟩ then 1 else 0 := by
      by_cases hA : ∀ i < j, SlotFull (fslot E H i ω)
      · have hrj := fSched_release E hρ ω j hA
        by_cases hf : SlotFull (fslot E H j ω)
        · obtain ⟨⟨a, l0⟩, he⟩ := Option.ne_none_iff_exists'.mp ((slotFull_iff_event E j ω).mp hf)
          have hslot : fslot E H j ω = (a, Sum.inl l0) := by rw [fslot_eq_event, he]
          obtain ⟨hhit, hsel⟩ := search_event_some (G := readG mR true) (S := readS mR true) zX
            (hrel true) ((fSched (H := H) E ω).search j) he
          rw [hrj] at hhit
          have hjt : (nTime H k E ⟨j, hj⟩ ω : ℝ) = a := by
            rw [nTime_of_full H k E (j := ⟨j, hj⟩) hf]
            exact congrArg Prod.fst hslot
          have hT : T = a := by
            rw [← hhit]
            exact hitTime_congr (continuous_gmax (continuous_readG mR true))
              fun t ht ↦ hagj t (by rw [hjt, ← hhit]; exact ht)
          obtain ⟨_, _, ha0, haH, _⟩ := fslot_full E H j ω hf
          rw [hslot] at ha0 haH
          have haI : a ∈ Icc (0 : ℝ) H := ⟨ha0, haH⟩
          refine ⟨by rw [hT, ite_eq_left hf, hslot], fun l ↦ ?_⟩
          have hev : evalAt H.2 P T = evalAt H.2 zX a := by
            rw [hT, evalAt_eq P haI, evalAt_eq zX haI]
            exact hagj ⟨a, haI⟩ (by rw [hjt])
          have hind : hitInd H T = 1 := by simp [hitInd, hT, haH]
          rw [selW, hind, hev, priorityWeight_eq, nLabel_of_slot E (j := ⟨j, hj⟩) hslot]
          by_cases hl : l = l0
          · subst hl
            rw [ite_eq_left hsel]
            simp
          · have hns : ¬ PrioritySelected (readG mR true) (readS mR true) (evalAt H.2 zX a) l :=
              fun h ↦ hl (prioritySelected_unique h hsel)
            rw [ite_eq_right hns]
            simp [hl]
        · have he : ((fSched (H := H) E ω).search j).event = none := by
            by_contra hc
            exact hf ((slotFull_iff_event E j ω).mpr hc)
          have hnone := search_event_none (G := readG mR true) (S := readS mR true) zX (hrel true)
            ((fSched (H := H) E ω).search j) he
          rw [hrj] at hnone
          have hjt : (nTime H k E ⟨j, hj⟩ ω : ℝ) = H := by simp [nTime, hf]
          have hT : T = H + 1 := by
            rw [← hnone]
            exact hitTime_congr (continuous_gmax (continuous_readG mR true))
              fun t _ ↦ hagj t (by rw [hjt]; exact t.2.2)
          refine ⟨by rw [hT, ite_eq_right hf], fun l ↦ ?_⟩
          have hind : hitInd H T = 0 := by simp [hitInd, hT]
          rw [selW, hind, nLabel_of_empty E (j := ⟨j, hj⟩) hf]
          simp
      · push Not at hA
        obtain ⟨i, hij, hi⟩ := hA
        have hnf : ¬ SlotFull (fslot E H j ω) := fun hf ↦ hi (slotFull_down E hij ω hf)
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hnf' : ¬ SlotFull (fslot E H j' ω) := by
          intro hf'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
          · exact hi (slotFull_down E h ω hf')
          · exact hi (h ▸ hf')
        have hb : b = H + 1 + ρ := by
          simp only [b, nRel, hnf', ↓reduceIte]
        have hT : T = H + 1 := hitTime_of_lt P (by rw [hb]; linarith [ρ.2])
        refine ⟨by rw [hT, ite_eq_right hnf], fun l ↦ ?_⟩
        have hind : hitInd H T = 0 := by simp [hitInd, hT]
        rw [selW, hind, nLabel_of_empty E (j := ⟨j' + 1, hj⟩) hnf]
        simp
    obtain ⟨hT, hsel⟩ := key
    rw [hiter]
    simp only [stepFn, nData]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [RSched.trunc_succ_times _ hj]
      congr 1
      change min T H = (nTime H k E ⟨j, hj⟩ ω : ℝ)
      by_cases hf : SlotFull (fslot E H j ω)
      · rw [hT, ite_eq_left hf, nTime_of_full H k E (j := ⟨j, hj⟩) hf]
        obtain ⟨_, _, _, haH, _⟩ := fslot_full E H j ω hf
        exact min_eq_left haH
      · rw [hT, ite_eq_right hf]
        simp [nTime, hf]
    · funext w
      change (if Function.update w ⟨j, hj⟩ 0 = ((nSched H k E).trunc j).label ω then (1 : ℝ)
        else 0) * selW H (readG mR true) (readS mR true) P T (w ⟨j, hj⟩) = _
      rw [hsel, oneHot_update_mul ⟨j, hj⟩ (RSched.trunc_label_self _ hj ω),
        RSched.trunc_succ_label _ hj ω]
      rfl
    · change T + ρ = nRel (H := H) E ρ ω (j + 1)
      simp only [nRel]
      by_cases hf : SlotFull (fslot E H j ω)
      · rw [hT, ite_eq_left hf, ite_eq_left hf]
      · rw [hT, ite_eq_right hf, ite_eq_right hf]

/-! ### The identification -/

variable (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (U : ℝ≥0)

set_option maxHeartbeats 1600000 in
-- The identification assembles the localization, the version, the truncations and the records.
open Classical in
/-- **The functional reads the native first-action record off the flow data**, almost surely,
at every large radius. -/
theorem flow_identifies (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (E : NExp hB N n p q) (hmem : E.observed.member () = I)
    (floor : A674GeneralNoise.FloorOnly E) (hrel : ∀ ω c, E.observed.release () ω c = 0)
    (hpulse : ∀ ω i, E.observed.pulseRemaining () ω i = 0) (hU : inp.bound ≤ U) (z : ℝ)
    (hin : ∀ t ω, E.observed.input t ω () = inp.u z t) {ρ : ℝ≥0}
    (hρ : (E.observed.member ()).pause true = ρ) (hk : ⌊(H : ℝ) / ρ⌋₊ < k)
    (Y : ℕ → (Fin k → Fin N) → Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q))
    (hY : ∀ (R : ℕ) w θ, Y R w θ =ᵐ[μ] pathOn H (flowSol I hI inp H ρ U R hB hnull w θ)
      (flowSol_spec I hI inp H ρ U R hB hnull w θ).1)
    (hYc : ∀ R w ω, Continuous fun θ ↦ Y R w θ ω) :
    ∀ᵐ ω ∂μ, ∀ᶠ R : ℕ in atTop,
      actFn H (readG (E.observed.member ()).reads true) (readS (E.observed.member ()).reads true)
          ρ (readG (E.observed.member ()).reads false)
          (flowData (R : ℝ≥0) (hYc R) z (fun ω ↦ E.observed.path () 0 ω) ω) =
        (if SlotFull ((E.observed.records H ω () false).val.val 0) then 1 else 0) ∧
      ∀ l, markFn H (readG (E.observed.member ()).reads true)
          (readS (E.observed.member ()).reads true) ρ (readG (E.observed.member ()).reads false)
          (readS (E.observed.member ()).reads false) l
          (flowData (R : ℝ≥0) (hYc R) z (fun ω ↦ E.observed.path () 0 ω) ω) =
        (if ((E.observed.records H ω () false).val.val 0).2 = Sum.inl l then 1 else 0) := by
  classical
  set X := E.observed.path ()
  set s₀ : Ω → St N n p q := fun ω ↦ X 0 ω
  have hs₀ : StronglyMeasurable[ℱ 0] s₀ := E.observed.adapted () 0
  set S := nSched (ℱ := ℱ) H k E
  set mR := (E.observed.member ()).reads
  have hx0 : ∀ R : ℕ, StronglyMeasurable[ℱ 0] (fun ω ↦ clampBox (R : ℝ≥0) (s₀ ω)) := fun R ↦
    (clampBox_lipschitz _).continuous.comp_stronglyMeasurable hs₀
  have hex : ∀ (R j : ℕ), ∃ W : ℝ≥0 → Ω → St N n p q,
      (rCoeff I hI inp H ρ U R z (S.trunc j)).IsSolution (μ := μ) (T := H) B
        (PathReflection.floor mindFloor) (fun ω ↦ clampBox (R : ℝ≥0) (s₀ ω)) W := fun R j ↦
    ((rCoeff (ℱ := ℱ) I hI inp H ρ U R z (S.trunc j)).exists_unique_solution hB _ hnull (hx0 R)
      (MemLp.of_bound ((hx0 R).mono (ℱ.le 0)).aestronglyMeasurable R
        (.of_forall fun ω ↦ mem_closedBall_zero_iff.mp (clampBox_mem _ _)))).imp fun _ h ↦ h.1
  choose W hW using hex
  -- the run is the full truncation's solution until it leaves the box
  have hS : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H)),
      E.observed.rawMode t ω () = (S.trunc k).mode ρ (t, ω) := by
    refine .of_forall fun ω ↦ ?_
    filter_upwards [rawMode_eq_nSched_mode H k E (hpulse) hρ hk ω] with t ht
    rw [ht, RSched.trunc_k_mode]
  have hA := ae_all_iff.mpr fun R : ℕ ↦ native_eq_rsol I hI inp H ρ U R hnull E hmem floor hU z hin
    (S.trunc k) hS (hW R k)
  -- each truncation's solution is the flow's version
  have hBv := ae_all_iff.mpr fun R : ℕ ↦ ae_all_iff.mpr fun j : ℕ ↦
    rsol_eq_version I hI inp H ρ U R hB hnull (hY R) (hYc R) z (S.trunc j) hs₀ (hW R j)
  -- each truncation's solution is the full one until its own focus
  have hC : ∀ (R : ℕ) (j : ℕ) (hj : j < k), ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (S.time ⟨j, hj⟩ ω : WithTop ℝ≥0) → W R j t ω = W R k t ω := by
    intro R j hj
    refine LipschitzCoeff.eq_of_agree_until hB (S.stopping ⟨j, hj⟩) hnull _ _ _ (hW R j) (hW R k)
      (.of_forall fun ω u _ hu ↦ ?_)
    have hm : (S.trunc j).mode ρ (u, ω) = (S.trunc k).mode ρ (u, ω) := by
      rw [RSched.trunc_k_mode, RSched.trunc_mode_eq S (fun ω i i' h ↦ nTime_mono E ω i i' h)
        ⟨j, hj⟩ (WithTop.coe_le_coe.mp hu)]
    have hp : rpar inp H ρ z (S.trunc j) (u, ω) = rpar inp H ρ z (S.trunc k) (u, ω) := by
      simp only [rpar, hm]
    simp only [rCoeff, locCoeff, hp]
    exact ⟨trivial, trivial⟩
  have hCall := ae_all_iff.mpr fun R : ℕ ↦ ae_all_iff.mpr fun j : ℕ ↦
    (show ∀ᵐ ω ∂μ, ∀ hj : j < k, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (S.time ⟨j, hj⟩ ω : WithTop ℝ≥0) → W R j t ω = W R k t ω from by
        by_cases hj : j < k
        · filter_upwards [hC R j hj] with ω h _ using h
        · exact .of_forall fun _ h ↦ absurd h hj)
  filter_upwards [hA, hBv, hCall] with ω hAω hBω hCω
  set zX := processPath (E.observed.continuous ()) H ω
  -- the large radii
  have hev : ∀ᶠ R : ℕ in atTop, ‖X 0 ω‖ ≤ R ∧ ((H : ℝ≥0) : WithTop ℝ≥0) < exitTime X R ω := by
    filter_upwards [eventually_ge_atTop ⌈‖X 0 ω‖⌉₊,
      eventually_lt_exitTime (E.observed.continuous () ω) H] with R h1 h2
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast h1), h2⟩
  filter_upwards [hev] with R hR
  have hXW : ∀ t : ℝ≥0, t ≤ H → X t ω = W R k t ω := fun t ht ↦
    hAω R hR.1 t ht ((WithTop.coe_le_coe.mpr ht).trans hR.2.le)
  -- the step paths are the run up to their foci
  have hpath : ∀ j, stepPath (flowData (R : ℝ≥0) (hYc R) z s₀ ω) (nData (H := H) (k := k) E ρ j ω) =
      pathOn H (W R j) (hW R j).1 ω := by
    intro j
    simp only [nData]
    rw [stepPath_oneHot]
    exact (hBω R j).symm
  have hag : ∀ j ≤ k, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ≤ stepHorizon (H := H) (k := k) E j ω →
      stepPath (flowData (R : ℝ≥0) (hYc R) z s₀ ω) (nData (H := H) (k := k) E ρ j ω) t = zX t := by
    intro j hjk t ht
    rw [hpath j]
    have htH : (t : ℝ).toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr t.2.2
    change W R j (t : ℝ).toNNReal ω = X (t : ℝ).toNNReal ω
    rw [hXW _ htH]
    rcases lt_or_eq_of_le hjk with hj | hj
    · refine hCω R j hj _ ?_
      have ht' : (t : ℝ) ≤ (nTime H k E ⟨j, hj⟩ ω : ℝ) := by simpa [stepHorizon, hj] using ht
      exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht')
    · subst hj; rfl
  have hiter := iterData_eq_nData E ω (hrel ω) hρ (flowData (R : ℝ≥0) (hYc R) z s₀ ω) hag k le_rfl
  have hfn : pathFn H (readG mR true) (readS mR true) ρ (flowData (R : ℝ≥0) (hYc R) z s₀ ω) = zX
      := by
    ext t : 1
    simp only [pathFn]
    rw [hiter]
    exact hag k le_rfl t (by simp only [stepHorizon, lt_irrefl, ↓reduceDIte]; exact t.2.2)
  have haslot := aslot_eq_event (H := H) E ω
  have hgA := continuous_gmax (continuous_readG (q := q) mR false)
  rcases hev0 : ((aSched (H := H) E ω).search 0).event with _ | ⟨a, l⟩
  · have hnone := search_event_none (G := readG mR false) (S := readS mR false) zX (hrel ω false)
      ((aSched (H := H) E ω).search 0) hev0
    rw [(aSched (H := H) E ω).initial_release] at hnone
    have hnr : zX ∉ reachedSet (gmax (readG mR false)) H := fun h ↦ by
      have h' := (hitTime_le_H_iff hgA zX).mpr h
      rw [hnone] at h'
      linarith
    have hslot : (E.observed.records H ω () false).val.val 0 = emptyActionSlot (Fin N) := by
      rw [haslot, hev0]
    refine ⟨?_, fun l ↦ ?_⟩
    · simp only [actFn, hfn, indicator_of_notMem hnr, hslot, SlotFull, emptyActionSlot]
      simp
    · simp only [markFn, actFn, hfn, indicator_of_notMem hnr, zero_mul, hslot, emptyActionSlot]
      simp
  · obtain ⟨hhit, hsel⟩ := search_event_some (G := readG mR false) (S := readS mR false) zX
      (hrel ω false) ((aSched (H := H) E ω).search 0) hev0
    rw [(aSched (H := H) E ω).initial_release] at hhit
    have haH : a ≤ H := ((aSched (H := H) E ω).search 0).attained a l hev0 |>.2.1
    have hr : zX ∈ reachedSet (gmax (readG mR false)) H :=
      (hitTime_le_H_iff hgA zX).mp (by rw [hhit]; exact haH)
    have hslot : (E.observed.records H ω () false).val.val 0 = (a, Sum.inl l) := by
      rw [haslot, hev0]
    refine ⟨?_, fun l' ↦ ?_⟩
    · simp only [actFn, hfn, indicator_of_mem hr, hslot, SlotFull]
      simp
    · simp only [markFn, actFn, hfn, indicator_of_mem hr, one_mul, hhit, hslot, priorityWeight_eq]
      by_cases hl : l' = l
      · subst hl
        rw [ite_eq_left hsel]
        simp
      · have hns : ¬ PrioritySelected (readG mR false) (readS mR false) (evalAt H.2 zX a) l' :=
          fun h ↦ hl (prioritySelected_unique h hsel)
        rw [ite_eq_right hns]
        simp [Ne.symm hl]

end
end MindFormal.A1067NativeFlowKernel
