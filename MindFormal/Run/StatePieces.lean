import MindFormal.Run.StateRun
import MindFormal.Tools.IntervalReflection
set_option linter.style.header false

/-!
02.12: the pieces of the state-dependent run's coefficients. A path's native records are its native
schedules read through the physical retraction with the run's guards, scores and pauses; on a
shorter horizon they are the longer horizon's records censored there, so for an adapted continuous
state the records of `[0, t]` are known at `t`. A piece of coefficient reads, after a stopping time
`θ`, a history known at `θ`: the world input of that history (clamped at a bound) and its focus
pulse, each through its predictable version (`Tools/PredictableVersion`), and the mind's drift and
amplitude at those inputs and at the state clamped to a ball. Before `θ` it reads nothing.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-! ### Slots and censoring -/

section Slots

variable {C : Type*}

/-- 02.12: the time of a slot, in nonnegative time. -/
def slotTime (p : ActionSlot C) : WithTop ℝ≥0 := ((p.1.toNNReal : ℝ≥0) : WithTop ℝ≥0)

/-- 02.12: a slot holds an action. -/
def SlotFull (p : ActionSlot C) : Prop := p.2 ≠ Sum.inr ()

open Classical in
/-- 02.12: a history's slots at or before `θ`; later slots are emptied. -/
def censorHistory (θ : WithTop ℝ≥0) (h : FiniteActionHistory C) : FiniteActionHistory C :=
  ⟨fun j ↦ if slotTime (h.val j) ≤ θ then h.val j else emptyActionSlot C, by
    obtain ⟨m, hm⟩ := h.property
    exact ⟨m, fun k hk ↦ by simp [hm k hk]⟩⟩

theorem censorHistory_val (θ : WithTop ℝ≥0) (h : FiniteActionHistory C) (j : ℕ) :
    (censorHistory θ h).val j = if slotTime (h.val j) ≤ θ then h.val j else emptyActionSlot C := by
  classical
  simp only [censorHistory]

theorem slotTime_mono {p q : ActionSlot C} (h : p.1 ≤ q.1) : slotTime p ≤ slotTime q :=
  WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal h)

/-- Censoring keeps a history chronological. -/
theorem censorHistory_chronological (θ : WithTop ℝ≥0) {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h) : ChronologicalHistory (censorHistory θ h) := by
  classical
  have hv := censorHistory_val θ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k c hk
    rw [hv k] at hk ⊢
    split_ifs at hk ⊢ with h1
    · exact hh.1 k c hk
    · simp [emptyActionSlot] at hk
  · intro k m c d hkm hk hm
    rw [hv k] at hk ⊢
    rw [hv m] at hm ⊢
    split_ifs at hk hm ⊢ with h1 h2
    · exact hh.2.1 k m c d hkm hk hm
    · exact absurd hm (by simp [emptyActionSlot])
    · exact absurd hk (by simp [emptyActionSlot])
    · exact absurd hk (by simp [emptyActionSlot])
  · intro k m d hkm hm
    rw [hv m] at hm
    rw [hv k]
    split_ifs at hm with h2
    · obtain ⟨c, hc⟩ := hh.2.2.1 k m d hkm hm
      have hlt := hh.2.1 k m c d hkm hc hm
      have h1 : slotTime (h.val k) ≤ θ := (slotTime_mono hlt.le).trans h2
      exact ⟨c, by simp [h1, hc]⟩
    · simp [emptyActionSlot] at hm
  · intro k hk
    rw [hv k] at hk ⊢
    split_ifs at hk ⊢
    · exact hh.2.2.2 k hk
    · rfl

end Slots

/-! ### Native records of a path -/

section Records

variable {N n : ℕ} {T Λ : Type*}
  (R : PhysicalNativeReads N n T) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)

/-- 02.12: the native schedule of a state path, read through the physical retraction with the
run's guards, scores and pauses. -/
def pathSchedule {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    NativeSchedule (fun t ↦ R.guards c ((retractPath z).IccExtend hH t))
      (fun t ↦ R.scores c ((retractPath z).IccExtend hH t)) H (pause c) :=
  nativeScheduleOfPaths _ _ H (pause c) (hp c) (fun _ ↦ by fun_prop)

/-- 02.12: the native record of a state path, as a finite history. -/
def pathRecord {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    FiniteActionHistory (Fin N) :=
  nativeActionHistory (pathSchedule R pause hp hH z c)

theorem pathRecord_chronological {H : ℝ} (hH : 0 ≤ H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    ChronologicalHistory (pathRecord R pause hp hH z c) :=
  nativeActionHistory_chronological _

/-- 02.12: the two native records of a state path. -/
def pathRecords {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    ClockHistories N :=
  fun c ↦ ⟨pathRecord R pause hp hH z c, pathRecord_chronological R pause hp hH z c⟩

theorem pathRecord_val {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ))
    (c : Bool) (j : ℕ) :
    (pathRecord R pause hp hH z c).val j =
      match ((pathSchedule R pause hp hH z c).search j).event with
      | none => emptyActionSlot (Fin N)
      | some p => (p.1, Sum.inl p.2) := rfl

/-- A full slot of a path's record is an event of its schedule, within the horizon. -/
theorem pathRecord_full {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ))
    (c : Bool) (j : ℕ) (hj : SlotFull ((pathRecord R pause hp hH z c).val j)) :
    ∃ p : ℝ × Fin N, ((pathSchedule R pause hp hH z c).search j).event = some p ∧
      (pathRecord R pause hp hH z c).val j = (p.1, Sum.inl p.2) ∧ 0 ≤ p.1 ∧ p.1 ≤ H := by
  rw [pathRecord_val] at hj ⊢
  cases he : ((pathSchedule R pause hp hH z c).search j).event with
  | none => simp [he, SlotFull, emptyActionSlot] at hj
  | some p =>
    have ha := ((pathSchedule R pause hp hH z c).search j).attained p.1 p.2 he
    have h0 : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg j) (hp c).le).trans
      (native_event_time_lower (pathSchedule R pause hp hH z c) j p.1 p.2 he)
    exact ⟨p, rfl, rfl, h0, ha.2.1⟩

/-- A full slot's index is within the count cap. -/
theorem pathRecord_full_index {H : ℝ} (hH : 0 ≤ H) (z : C(HorizonTime H, MindState (Fin N) n T Λ))
    (c : Bool) (j : ℕ) (hj : SlotFull ((pathRecord R pause hp hH z c).val j)) :
    j ≤ ⌊H / pause c⌋₊ := by
  obtain ⟨p, he, -⟩ := pathRecord_full R pause hp hH z c j hj
  exact native_event_index_cap _ he

/-- **Records on a shorter horizon are the censored records**: on `[0, a]`, a path's record is
its record on `[0, H]` censored at `a`. -/
theorem pathRecord_prefix {H : ℝ} (hH : 0 ≤ H) (a : HorizonTime H)
    (z : C(HorizonTime H, MindState (Fin N) n T Λ)) (c : Bool) :
    pathRecord R pause hp a.property.1 (prefixPath a z) c
      = censorHistory ((a : ℝ).toNNReal : WithTop ℝ≥0) (pathRecord R pause hp hH z c) := by
  have hev := native_schedule_local_censor (pathSchedule R pause hp a.property.1 (prefixPath a z) c)
    (pathSchedule R pause hp hH z c) a.property.2
    (fun t ht ↦ congrArg (R.guards c) (prefixPath_extend hH a (retractPath z) t ht))
    (fun t ht ↦ congrArg (R.scores c) (prefixPath_extend hH a (retractPath z) t ht))
  apply Subtype.ext
  funext j
  rw [censorHistory_val, pathRecord_val, pathRecord_val, hev j]
  cases he : ((pathSchedule R pause hp hH z c).search j).event with
  | none =>
    change emptyActionSlot (Fin N) = if slotTime (emptyActionSlot (Fin N)) ≤ _ then _ else _
    split_ifs <;> rfl
  | some p =>
    change (match (if p.1 ≤ (a : ℝ) then some p else none) with
      | none => emptyActionSlot (Fin N)
      | some p => (p.1, Sum.inl p.2)) =
      if slotTime ((p.1, Sum.inl p.2) : ActionSlot (Fin N)) ≤ ((a : ℝ).toNNReal : WithTop ℝ≥0)
      then (p.1, Sum.inl p.2) else emptyActionSlot (Fin N)
    have hiff : slotTime ((p.1, Sum.inl p.2) : ActionSlot (Fin N))
        ≤ ((a : ℝ).toNNReal : WithTop ℝ≥0) ↔ p.1 ≤ a := by
      rw [slotTime, WithTop.coe_le_coe]
      exact Real.toNNReal_le_toNNReal_iff a.property.1
    by_cases hpa : p.1 ≤ a
    · rw [ite_eq_left hpa, ite_eq_left (hiff.mpr hpa)]
    · rw [ite_eq_right hpa, ite_eq_right (fun h ↦ hpa (hiff.mp h))]

/-- **Records are local in the path**: two paths that agree up to `a` have the same full slots at
or before `a`. -/
theorem pathRecord_transfer {H : ℝ} (hH : 0 ≤ H) (z z' : C(HorizonTime H, MindState (Fin N) n T Λ))
    {a : ℝ} (hzz : ∀ t : HorizonTime H, (t : ℝ) ≤ a → z t = z' t) (c : Bool) (j : ℕ)
    (hj : SlotFull ((pathRecord R pause hp hH z c).val j))
    (ha : ((pathRecord R pause hp hH z c).val j).1 ≤ a) :
    (pathRecord R pause hp hH z' c).val j = (pathRecord R pause hp hH z c).val j := by
  obtain ⟨p, he, hv, hp0, hpH⟩ := pathRecord_full R pause hp hH z c j hj
  rw [hv] at ha
  have hext : ∀ u ∈ Icc 0 (min a H),
      (retractPath z).IccExtend hH u = (retractPath z').IccExtend hH u := by
    intro u hu
    have hu' : u ∈ Icc 0 H := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
    rw [show (retractPath z).IccExtend hH u = retractPath z ⟨u, hu'⟩ from
      Set.IccExtend_val hH (retractPath z) ⟨u, hu'⟩,
      show (retractPath z').IccExtend hH u = retractPath z' ⟨u, hu'⟩ from
      Set.IccExtend_val hH (retractPath z') ⟨u, hu'⟩]
    change physicalRetract (z ⟨u, hu'⟩) = physicalRetract (z' ⟨u, hu'⟩)
    rw [hzz ⟨u, hu'⟩ (hu.2.trans (min_le_left _ _))]
  have he' := native_schedule_local_transfer (pathSchedule R pause hp hH z c)
    (pathSchedule R pause hp hH z' c) (min_le_right a H)
    (fun u hu ↦ congrArg (R.guards c) (hext u hu)) (fun u hu ↦ congrArg (R.scores c) (hext u hu))
    j p.1 p.2 he (le_min ha hpH)
  rw [pathRecord_val, pathRecord_val, he', he]

end Records

/-! ### Measurability of records -/

section Measurability

variable {Ω : Type*}
variable {N n : ℕ} {T Λ : Type*}
  (R : PhysicalNativeReads N n T) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)

theorem measurableSet_slotFull {C : Type*} [MeasurableSpace C] {m : MeasurableSpace Ω}
    {f : Ω → ActionSlot C} (hf : Measurable f) : MeasurableSet {ω | SlotFull (f ω)} := by
  have h : {ω | SlotFull (f ω)} = (fun ω ↦ (f ω).2) ⁻¹' Set.range Sum.inl := by
    ext ω
    simp only [Set.mem_ofPred_eq, SlotFull, Set.mem_preimage, Set.mem_range]
    rcases (f ω).2 with c | u
    · simp
    · simp
  rw [h]
  exact measurable_snd.comp hf measurableSet_range_inl

theorem measurable_slotTime {C : Type*} [MeasurableSpace C] :
    Measurable (slotTime (C := C)) :=
  (measurable_real_toNNReal.comp measurable_fst).withTop_coe

/-- Censoring is measurable jointly in the time and the history. -/
theorem measurable_censorHistory {C : Type*} [MeasurableSpace C] :
    Measurable fun p : WithTop ℝ≥0 × FiniteActionHistory C ↦ censorHistory p.1 p.2 := by
  classical
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro j
  have hj : Measurable fun p : WithTop ℝ≥0 × FiniteActionHistory C ↦ p.2.val j :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)
  exact Measurable.ite (measurableSet_le (measurable_slotTime.comp hj) measurable_fst) hj
    measurable_const

/-- The native record of a measurable family of paths is measurable. -/
theorem measurable_pathRecord {m : MeasurableSpace Ω} {H : ℝ} (hH : 0 ≤ H)
    {z : Ω → C(HorizonTime H, MindState (Fin N) n T Λ)} (hz : Measurable z) (c : Bool) :
    Measurable fun ω ↦ pathRecord R pause hp hH (z ω) c := by
  have hr : Measurable fun ω ↦ retractPath (z ω) :=
    (ContinuousMap.continuous_postcomp (⟨physicalRetract, continuous_physicalRetract⟩ :
      C(MindState (Fin N) n T Λ, PhysicalState N n T Λ))).measurable.comp hz
  exact native_history_measurable_of_schedule hH (hp c)
    (fun ω ↦ (R.guards c).comp (retractPath (z ω)))
    (fun ω t ↦ R.scores c ((retractPath (z ω)).IccExtend hH t))
    ((ContinuousMap.continuous_postcomp (R.guards c)).measurable.comp hr)
    ((native_read_extend_continuous hH (R.scores c)).measurable.comp
      ((hr.comp measurable_fst).prodMk measurable_snd))
    (fun ω ↦ pathSchedule R pause hp hH (z ω) c)

/-- The path of an adapted continuous process on `[0, t]` is known at `t`. -/
theorem measurable_processPath [Finite T] [Finite Λ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hXa : StronglyAdapted ℱ X) (hX : ∀ ω, Continuous fun t ↦ X t ω) (t : ℝ≥0) :
    Measurable[ℱ t] (processPath hX t) := by
  have := Fintype.ofFinite T
  have := Fintype.ofFinite Λ
  let : MeasurableSpace Ω := ℱ t
  refine ContinuousMap.measurable_iff_eval.mpr fun s ↦ ?_
  have hs : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr s.property.2
  exact ((hXa (Real.toNNReal s)).mono (ℱ.mono hs)).measurable

/-- 02.12: the native record of a process with continuous paths on the horizon `[0, t]`. -/
def procRecord {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (t : ℝ≥0) (ω : Ω) (c : Bool) : FiniteActionHistory (Fin N) :=
  pathRecord R pause hp t.property (processPath hX t ω) c

/-- The record of an adapted continuous process on `[0, t]` is known at `t`. -/
theorem measurable_procRecord [Finite T] [Finite Λ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hXa : StronglyAdapted ℱ X) (hX : ∀ ω, Continuous fun t ↦ X t ω) (t : ℝ≥0) (c : Bool) :
    Measurable[ℱ t] fun ω ↦ procRecord R pause hp hX t ω c :=
  measurable_pathRecord (m := ℱ t) R pause hp t.property (measurable_processPath hXa hX t) c

/-- On a shorter horizon a process's record is its record censored there. -/
theorem procRecord_le {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) {t H : ℝ≥0} (ht : t ≤ H) (ω : Ω) (c : Bool) :
    procRecord R pause hp hX t ω c
      = censorHistory (t : WithTop ℝ≥0) (procRecord R pause hp hX H ω c) := by
  have h := pathRecord_prefix R pause hp H.property ⟨t, t.property, by exact_mod_cast ht⟩
    (processPath hX H ω) c
  rw [Real.toNNReal_coe] at h
  exact h

end Measurability

/-! ### Censoring twice -/

section Censor

variable {C : Type*}

theorem censorHistory_censorHistory (a b : WithTop ℝ≥0) (h : FiniteActionHistory C) :
    censorHistory a (censorHistory b h) = censorHistory (min a b) h := by
  apply Subtype.ext
  funext j
  rw [censorHistory_val, censorHistory_val, censorHistory_val]
  by_cases hb : slotTime (h.val j) ≤ b
  · by_cases ha : slotTime (h.val j) ≤ a
    · rw [ite_eq_left hb, ite_eq_left ha, ite_eq_left (le_min ha hb)]
    · rw [ite_eq_left hb, ite_eq_right ha, ite_eq_right fun h' ↦ ha (h'.trans (min_le_left _ _))]
  · have h0 : slotTime (emptyActionSlot C) ≤ a := by
      simp [slotTime, emptyActionSlot]
    rw [ite_eq_right hb, ite_eq_left h0, ite_eq_right fun h' ↦ hb (h'.trans (min_le_right _ _))]

/-- Censoring a chronological history at two times that no full slot separates gives the same
history. -/
theorem censorHistory_congr {a b : WithTop ℝ≥0} {h : FiniteActionHistory C}
    (hh : ChronologicalHistory h)
    (hab : ∀ j, SlotFull (h.val j) → (slotTime (h.val j) ≤ a ↔ slotTime (h.val j) ≤ b)) :
    censorHistory a h = censorHistory b h := by
  apply Subtype.ext
  funext j
  rw [censorHistory_val, censorHistory_val]
  by_cases hj : SlotFull (h.val j)
  · by_cases ha : slotTime (h.val j) ≤ a
    · rw [ite_eq_left ha, ite_eq_left ((hab j hj).mp ha)]
    · rw [ite_eq_right ha, ite_eq_right fun h' ↦ ha ((hab j hj).mpr h')]
  · have he : h.val j = emptyActionSlot C := hh.2.2.2 j (by
      simp only [SlotFull, ne_eq, not_not] at hj
      exact hj)
    rw [he]
    split_ifs <;> rfl

end Censor

/-! ### One step of the switching -/

section Steps

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
variable {N n : ℕ} {T Λ : Type*}
  (R : PhysicalNativeReads N n T) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)

/-- 02.12: two empty histories. -/
def emptyClocks (N : ℕ) : ClockHistories N := fun _ ↦ ⟨emptyHistory (Fin N), emptyHistory_valid _⟩

/-- 02.12: a random value is known at a random time `θ`: on `{θ ≤ t}` it is known at `t`. -/
def KnownAt (ℱ : Filtration ℝ≥0 mΩ) (θ : Ω → WithTop ℝ≥0) {E : Type*} [MeasurableSpace E] (e : E)
    (h : Ω → E) : Prop :=
  ∀ t : ℝ≥0, Measurable[ℱ t] fun ω ↦ if θ ω ≤ t then h ω else e

open Classical in
/-- 02.12: the earliest full slot of the records `r` that is empty in the history `h`, among the
first `cap` slots of either clock; infinity if there is none. -/
def firstNew (cap : ℕ) (r h : ClockHistories N) : WithTop ℝ≥0 :=
  (Finset.univ ×ˢ Finset.range cap).inf fun cj : Bool × ℕ ↦
    if SlotFull ((r cj.1).val.val cj.2) ∧ ¬ SlotFull ((h cj.1).val.val cj.2)
    then slotTime ((r cj.1).val.val cj.2) else ⊤

open Classical in
theorem firstNew_le_iff (cap : ℕ) (r h : ClockHistories N) (t : ℝ≥0) :
    firstNew cap r h ≤ t ↔ ∃ c, ∃ j < cap, SlotFull ((r c).val.val j) ∧
      ¬ SlotFull ((h c).val.val j) ∧ slotTime ((r c).val.val j) ≤ t := by
  rw [firstNew, Finset.inf_le_iff (WithTop.coe_lt_top t)]
  constructor
  · rintro ⟨⟨c, j⟩, hcj, hle⟩
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hcj
    split_ifs at hle with hf
    · exact ⟨c, j, hcj, hf.1, hf.2, hle⟩
    · exact absurd hle (not_le.mpr (WithTop.coe_lt_top t))
  · rintro ⟨c, j, hj, hf, hn, hle⟩
    refine ⟨⟨c, j⟩, by simp [hj], ?_⟩
    simp only
    rw [ite_eq_left ⟨hf, hn⟩]
    exact hle

/-- 02.12: the two records of a process on the horizon `[0, H]`. -/
def procRecords {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (ω : Ω) : ClockHistories N :=
  pathRecords R pause hp H.property (processPath hX H ω)

/-- A continuous state map preserving native threshold tests and score orders
preserves both complete timed records on every path. The tests are those of
the actual reads through the physical retraction, at every real state. -/
theorem procRecords_map (R' : PhysicalNativeReads N n T)
    (F : C(MindState (Fin N) n T Λ, MindState (Fin N) n T Λ))
    (hg : ∀ c x i, 0 ≤ R.guards c (physicalRetract x) i ↔
      0 ≤ R'.guards c (physicalRetract (F x)) i)
    (hv : ∀ c x i j, R.scores c (physicalRetract x) i ≤ R.scores c (physicalRetract x) j ↔
      R'.scores c (physicalRetract (F x)) i ≤ R'.scores c (physicalRetract (F x)) j)
    {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (ω : Ω) :
    procRecords R' pause hp (fun ω ↦ F.continuous.comp (hX ω)) H ω =
      procRecords R pause hp hX H ω := by
  funext c
  apply Subtype.ext
  have he (Y : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)) (u : ℝ)
      (hu : u ∈ Icc 0 (H : ℝ)) :
      (retractPath Y).IccExtend H.property u = retractPath Y ⟨u, hu⟩ :=
    Set.IccExtend_val H.property (retractPath Y) ⟨u, hu⟩
  refine native_history_order_eq
    (pathSchedule R pause hp H.property (processPath hX H ω) c)
    (pathSchedule R' pause hp H.property
      (processPath (fun ω ↦ F.continuous.comp (hX ω)) H ω) c) ?_ ?_
  · intro u hu i
    erw [he _ u hu, he _ u hu]
    exact hg c _ i
  · intro u hu i j
    erw [he _ u hu, he _ u hu]
    exact hv c _ i j

/-- Equal pauses and horizons give the same process record, independently
of the proofs of positivity used to construct the schedules. -/
theorem procRecords_parameters (pause' : Bool → ℝ) (hp' : ∀ c, 0 < pause' c)
    (he : pause' = pause) {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H H' : ℝ≥0) (hH : H' = H) (ω : Ω) :
    procRecords R pause' hp' hX H' ω = procRecords R pause hp hX H ω := by
  subst pause'
  subst H'
  rfl

/-- Reading a process in the transported units equals reading its inverse
image in the original units, for a continuous linear change preserving native
tests and score order. This is the full two-clock, every-slot record. -/
theorem procRecords_equiv (R' : PhysicalNativeReads N n T)
    (F : MindState (Fin N) n T Λ ≃L[ℝ] MindState (Fin N) n T Λ)
    (hg : ∀ c x i, 0 ≤ R.guards c (physicalRetract x) i ↔
      0 ≤ R'.guards c (physicalRetract (F x)) i)
    (hv : ∀ c x i j, R.scores c (physicalRetract x) i ≤ R.scores c (physicalRetract x) j ↔
      R'.scores c (physicalRetract (F x)) i ≤ R'.scores c (physicalRetract (F x)) j)
    {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (ω : Ω) :
    procRecords R' pause hp hX H ω =
      procRecords R pause hp (fun ω ↦ F.symm.continuous.comp (hX ω)) H ω := by
  have h := procRecords_map R pause hp R' ⟨F, F.continuous⟩ hg hv
    (fun ω ↦ F.symm.continuous.comp (hX ω)) H ω
  have hcongr {Y Y' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
      (hY : ∀ ω, Continuous fun t ↦ Y t ω) (hY' : ∀ ω, Continuous fun t ↦ Y' t ω)
      (he : Y = Y') : procRecords R' pause hp hY H ω = procRecords R' pause hp hY' H ω := by
    subst Y'
    rfl
  have he : (fun t ω ↦ F (F.symm (X t ω))) = X := by
    funext t ω
    exact F.apply_symm_apply _
  exact (hcongr _ hX he).symm.trans h

/-- 02.12: the next switch: the first full slot of the process's records not yet accepted, and
never before the current switch. -/
def stepTime {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (cap : ℕ) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (ω : Ω) :
    WithTop ℝ≥0 :=
  max (θ ω) (firstNew cap (procRecords R pause hp hX H ω) (h ω))

/-- 02.12: the accepted records at the next switch: the process's records censored there. -/
def stepHist {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (cap : ℕ) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (ω : Ω) :
    ClockHistories N := fun c ↦
  ⟨censorHistory (stepTime R pause hp hX H cap θ h ω) (procRecord R pause hp hX H ω c),
    censorHistory_chronological _ (pathRecord_chronological R pause hp _ _ c)⟩

/-- A full slot of the record on `[0, min t H]` is a full slot of the record on `[0, H]` at or
before `t`. -/
theorem procRecord_min_full {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (t H : ℝ≥0) (ω : Ω) (c : Bool) (j : ℕ) :
    SlotFull ((procRecord R pause hp hX (min t H) ω c).val j) ↔
      SlotFull ((procRecord R pause hp hX H ω c).val j) ∧
        slotTime ((procRecord R pause hp hX H ω c).val j) ≤ t := by
  rw [procRecord_le R pause hp hX (min_le_right t H), censorHistory_val]
  by_cases hf : SlotFull ((procRecord R pause hp hX H ω c).val j)
  · obtain ⟨p, -, hv, -, hpH⟩ := pathRecord_full R pause hp H.property (processPath hX H ω) c j hf
    have hH : slotTime ((procRecord R pause hp hX H ω c).val j) ≤ (H : WithTop ℝ≥0) := by
      change slotTime ((pathRecord R pause hp H.property (processPath hX H ω) c).val j) ≤ _
      rw [hv, slotTime]
      exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hpH)
    by_cases ht : slotTime ((procRecord R pause hp hX H ω c).val j) ≤ t
    · rw [ite_eq_left (by rw [WithTop.coe_min]; exact le_min ht hH)]
      exact ⟨fun h ↦ ⟨h, ht⟩, fun h ↦ h.1⟩
    · rw [ite_eq_right (fun h' ↦ ht (h'.trans (by rw [WithTop.coe_min]; exact min_le_left _ _)))]
      constructor
      · intro h
        exact absurd h (by simp [SlotFull, emptyActionSlot])
      · intro h
        exact absurd h.2 ht
  · constructor
    · intro h
      split_ifs at h
      · exact absurd h hf
      · simp [SlotFull, emptyActionSlot] at h
    · exact fun h ↦ absurd h.1 hf

theorem measurable_slot {m : MeasurableSpace Ω} {h : Ω → ClockHistories N} (hh : Measurable h)
    (c : Bool) (j : ℕ) : Measurable fun ω ↦ (h ω c).val.val j :=
  (measurable_pi_apply j).comp (measurable_subtype_coe.comp (measurable_subtype_coe.comp
    ((measurable_pi_apply c).comp hh)))

theorem isStoppingTime_stepTime [Finite T] [Finite Λ] {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hXa : StronglyAdapted ℱ X) (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (cap : ℕ)
    {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ) {h : Ω → ClockHistories N}
    (hh : KnownAt ℱ θ (emptyClocks N) h) :
    IsStoppingTime ℱ (stepTime R pause hp hX H cap θ h) := by
  classical
  intro t
  set h' := fun ω ↦ if θ ω ≤ t then h ω else emptyClocks N
  set r := fun ω c ↦ procRecord R pause hp hX (min t H) ω c
  have hr : ∀ c j, Measurable[ℱ t] fun ω ↦ (r ω c).val j := fun c j ↦
    ((measurable_pi_apply j).comp measurable_subtype_coe).comp
      ((measurable_procRecord R pause hp hXa hX (min t H) c).mono (ℱ.mono (min_le_left t H)) le_rfl)
  have hset : {ω | stepTime R pause hp hX H cap θ h ω ≤ t} = {ω | θ ω ≤ t} ∩
      ⋃ c : Bool, ⋃ j ∈ Finset.range cap,
        ({ω | SlotFull ((r ω c).val j)} ∩ {ω | ¬ SlotFull ((h' ω c).val.val j)}) := by
    ext ω
    simp only [stepTime, max_le_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨hθt, hf⟩
      obtain ⟨c, j, hj, hfull, hnew, hle⟩ := (firstNew_le_iff cap _ _ t).mp hf
      refine ⟨hθt, c, j, hj, (procRecord_min_full R pause hp hX t H ω c j).mpr ⟨hfull, hle⟩, ?_⟩
      simp only [h', hθt, ite_true]
      exact hnew
    · rintro ⟨hθt, c, j, hj, hfull, hnew⟩
      refine ⟨hθt, (firstNew_le_iff cap _ _ t).mpr ⟨c, j, hj, ?_⟩⟩
      obtain ⟨h1, h2⟩ := (procRecord_min_full R pause hp hX t H ω c j).mp hfull
      simp only [h', hθt, ite_true] at hnew
      exact ⟨h1, hnew, h2⟩
  rw [hset]
  refine (hθ t).inter (MeasurableSet.iUnion fun c ↦ MeasurableSet.biUnion (Set.to_countable _)
    fun j _ ↦ ?_)
  exact (measurableSet_slotFull (m := ℱ t) (hr c j)).inter
    (measurableSet_slotFull (m := ℱ t) (measurable_slot (m := ℱ t) (hh t) c j)).compl

/-- A full slot of the record on `[0, H]` is at or before `H`. -/
theorem procRecord_slotTime_le {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (ω : Ω) (c : Bool) (j : ℕ)
    (hf : SlotFull ((procRecord R pause hp hX H ω c).val j)) :
    slotTime ((procRecord R pause hp hX H ω c).val j) ≤ (H : WithTop ℝ≥0) := by
  obtain ⟨p, -, hv, -, hpH⟩ := pathRecord_full R pause hp H.property (processPath hX H ω) c j hf
  change slotTime ((pathRecord R pause hp H.property (processPath hX H ω) c).val j) ≤ _
  rw [hv, slotTime]
  exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hpH)

/-- A constant is known at any time. -/
theorem knownAt_const {E : Type*} [MeasurableSpace E] (θ : Ω → WithTop ℝ≥0) (e : E) :
    KnownAt ℱ θ e fun _ ↦ e := fun t ↦ by
  simp only [ite_self]
  exact measurable_const

/-- **The accepted records are known at the switch.** -/
theorem knownAt_stepHist [Finite T] [Finite Λ] {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hXa : StronglyAdapted ℱ X) (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (cap : ℕ)
    {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ) {h : Ω → ClockHistories N}
    (hh : KnownAt ℱ θ (emptyClocks N) h) :
    KnownAt ℱ (stepTime R pause hp hX H cap θ h) (emptyClocks N)
      (stepHist R pause hp hX H cap θ h) := by
  intro t
  have hst := isStoppingTime_stepTime R pause hp hXa hX H cap hθ hh
  set θ' := stepTime R pause hp hX H cap θ h
  have hmin : Measurable[ℱ t] fun ω ↦ min (θ' ω) t :=
    (hst.min_const t).measurable_of_le fun ω ↦ min_le_right _ _
  have hr : ∀ c, Measurable[ℱ t] fun ω ↦ procRecord R pause hp hX (min t H) ω c := fun c ↦
    (measurable_procRecord R pause hp hXa hX (min t H) c).mono (ℱ.mono (min_le_left t H)) le_rfl
  have heq : (fun ω ↦ if θ' ω ≤ t then stepHist R pause hp hX H cap θ h ω else emptyClocks N) =
      fun ω ↦ if θ' ω ≤ t then (fun c ↦ (⟨censorHistory (min (θ' ω) t)
        (procRecord R pause hp hX (min t H) ω c), censorHistory_chronological _
          (pathRecord_chronological R pause hp _ _ c)⟩ :
            {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})) else emptyClocks N := by
    funext ω
    split_ifs with hle
    · funext c
      apply Subtype.ext
      change censorHistory (θ' ω) (procRecord R pause hp hX H ω c) =
        censorHistory (min (θ' ω) t) (procRecord R pause hp hX (min t H) ω c)
      rw [procRecord_le R pause hp hX (min_le_right t H), censorHistory_censorHistory,
        min_eq_left hle]
      refine censorHistory_congr (pathRecord_chronological R pause hp _ _ c) fun j hj ↦ ?_
      constructor
      · intro hs
        refine le_min hs ?_
        rw [WithTop.coe_min]
        exact le_min (hs.trans hle) (procRecord_slotTime_le R pause hp hX H ω c j hj)
      · exact fun hs ↦ hs.trans (min_le_left _ _)
    · rfl
  rw [heq]
  let : MeasurableSpace Ω := ℱ t
  refine Measurable.ite (hst t) ?_ measurable_const
  refine measurable_pi_iff.mpr fun c ↦ ?_
  exact (measurable_censorHistory.comp (hmin.prodMk (hr c))).subtype_mk

end Steps

/-! ### The pieces of the coefficients -/

section Pieces

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- 02.12: a piece's world input: after `θ`, the world's input at the strict past of the action
history `h`, clamped at `U`; nothing before. -/
def pieceInput (world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ) (U : ℝ≥0)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (s : ℝ≥0) (ω : Ω) : Fin N → ℝ :=
  if θ ω < s then clampBox U (strictPastInput world s (h ω false).val ω) else 0

/-- 02.12: a piece's focus pulse: after `θ`, the pulse of the focus history `h`; nothing
before. -/
def piecePulse (ρ : ℝ) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (s : ℝ≥0) (ω : Ω) :
    Fin N → ℝ :=
  if θ ω < s then historyPulse ρ (h ω true).val s else 0

theorem norm_pieceInput_le (world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ) (U : ℝ≥0)
    (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (s : ℝ≥0) (ω : Ω) :
    ‖pieceInput world U θ h s ω‖ ≤ U := by
  unfold pieceInput
  split_ifs
  · exact mem_closedBall_zero_iff.mp (clampBox_mem U _)
  · simp

theorem norm_historyPulse_le {C : Type*} [Fintype C] (ρ : ℝ) (h : FiniteActionHistory C)
    (s : ℝ) : ‖historyPulse ρ h s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  unfold historyPulse
  split_ifs <;> simp

theorem norm_piecePulse_le (ρ : ℝ) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (s : ℝ≥0)
    (ω : Ω) : ‖piecePulse ρ θ h s ω‖ ≤ 1 := by
  unfold piecePulse
  split_ifs
  · exact norm_historyPulse_le ρ _ _
  · simp

/-- The pulse is measurable jointly in time and history. -/
theorem measurable_historyPulse_joint (ρ : ℝ) :
    Measurable fun p : ℝ × FiniteActionHistory (Fin N) ↦ historyPulse ρ p.2 p.1 := by
  classical
  apply Measurable.of_eval
  intro i
  apply Measurable.ite _ measurable_const measurable_const
  have he : {p : ℝ × FiniteActionHistory (Fin N) | ∃ k, (p.2.val k).2 = Sum.inl i ∧
      (p.2.val k).1 ≤ p.1 ∧ p.1 < (p.2.val k).1 + ρ} = ⋃ k : ℕ,
      ((fun p : ℝ × FiniteActionHistory (Fin N) ↦ (p.2.val k).2) ⁻¹' (Sum.inl '' {i}) ∩
        {p | (p.2.val k).1 ≤ p.1} ∩ {p | p.1 < (p.2.val k).1 + ρ}) := by
    ext p
    simp [and_assoc]
  rw [he]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hk : Measurable fun p : ℝ × FiniteActionHistory (Fin N) ↦ p.2.val k :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)
  refine ((measurable_snd.comp hk (measurableSet_inl_image.mpr (measurableSet_singleton i))).inter
    (measurableSet_le (measurable_fst.comp hk) measurable_fst)).inter
    (measurableSet_lt measurable_fst ((measurable_fst.comp hk).add_const ρ))

theorem measurable_pieceInput_time {μ : Measure Ω}
    {world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ} (hw : CausalWorldHyp μ ℱ world)
    (U : ℝ≥0) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (ω : Ω) :
    Measurable fun s ↦ pieceInput world U θ h s ω := by
  have hs : Measurable fun s : ℝ≥0 ↦ strictPastInput world s (h ω false).val ω :=
    hw.joint.comp ((measurable_id.prodMk (measurable_const (a := h ω false))).prodMk
      (measurable_const (a := ω)))
  refine Measurable.ite ?_ ((clampBox_lipschitz U).continuous.measurable.comp hs) measurable_const
  exact measurableSet_lt measurable_const measurable_id.withTop_coe

theorem measurable_piecePulse_time (ρ : ℝ) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N)
    (ω : Ω) : Measurable fun s ↦ piecePulse ρ θ h s ω := by
  refine Measurable.ite ?_ ((historyPulse_measurable ρ _).comp measurable_coe_nnreal_real)
    measurable_const
  exact measurableSet_lt measurable_const measurable_id.withTop_coe

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Before a stopping time and up to `t`: the stochastic interval after `θ`, read on `[0, t]`, is
known at `t`. -/
theorem measurableSet_after {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ) (t : ℝ≥0) :
    MeasurableSet[(inferInstance : MeasurableSpace (Set.Iic t)).prod (ℱ t)]
      {p : Set.Iic t × Ω | θ p.2 < ((p.1 : ℝ≥0) : WithTop ℝ≥0)} := by
  let : MeasurableSpace Ω := ℱ t
  have hmin : Measurable fun ω ↦ min (θ ω) t :=
    (hθ.min_const t).measurable_of_le fun ω ↦ min_le_right _ _
  have he : {p : Set.Iic t × Ω | θ p.2 < ((p.1 : ℝ≥0) : WithTop ℝ≥0)} =
      {p | ¬ ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ min (θ p.2) t} := by
    ext p
    simp only [Set.mem_ofPred_eq, not_le, min_lt_iff]
    have hp : ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.mpr p.1.property
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd hp (not_le.mpr h)
  rw [he]
  exact (measurableSet_le (measurable_subtype_coe.comp measurable_fst).withTop_coe
    (hmin.comp measurable_snd)).compl

/-- **A piece's input is progressive.** -/
theorem progressive_pieceInput {μ : Measure Ω}
    {world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ} (hw : CausalWorldHyp μ ℱ world)
    (U : ℝ≥0) {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ) {h : Ω → ClockHistories N}
    (hh : KnownAt ℱ θ (emptyClocks N) h) : Progressive ℱ (pieceInput world U θ h) := by
  intro t
  have hset := measurableSet_after hθ t
  have hprog := hw.history_progressive t
  let : MeasurableSpace Ω := ℱ t
  set h' := fun ω ↦ if θ ω ≤ t then h ω else emptyClocks N
  have hh' : Measurable h' := hh t
  have hG : Measurable fun p : Set.Iic t × Ω ↦
      clampBox U (strictPastInput world ((p.1 : ℝ≥0) : ℝ) (h' p.2 false).val p.2) :=
    (clampBox_lipschitz U).continuous.measurable.comp (hprog.comp
      ((measurable_fst.prodMk (((measurable_pi_apply false).comp hh').comp measurable_snd)).prodMk
        measurable_snd))
  have heq : (fun p : Set.Iic t × Ω ↦ pieceInput world U θ h p.1 p.2) = fun p ↦
      if θ p.2 < ((p.1 : ℝ≥0) : WithTop ℝ≥0) then
        clampBox U (strictPastInput world ((p.1 : ℝ≥0) : ℝ) (h' p.2 false).val p.2) else 0 := by
    funext p
    simp only [pieceInput]
    split_ifs with hlt
    · have : θ p.2 ≤ t := hlt.le.trans (WithTop.coe_le_coe.mpr p.1.property)
      simp only [h', this, ite_true]
    · rfl
  rw [heq]
  exact (Measurable.ite hset hG measurable_const).stronglyMeasurable

/-- **A piece's pulse is progressive.** -/
theorem progressive_piecePulse (ρ : ℝ) {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime ℱ θ)
    {h : Ω → ClockHistories N} (hh : KnownAt ℱ θ (emptyClocks N) h) :
    Progressive ℱ (piecePulse ρ θ h) := by
  intro t
  have hset := measurableSet_after hθ t
  let : MeasurableSpace Ω := ℱ t
  set h' := fun ω ↦ if θ ω ≤ t then h ω else emptyClocks N
  have hh' : Measurable h' := hh t
  have hG : Measurable fun p : Set.Iic t × Ω ↦ historyPulse ρ (h' p.2 true).val ((p.1 : ℝ≥0) : ℝ) :=
    (measurable_historyPulse_joint ρ).comp
      ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp (((measurable_pi_apply true).comp hh').comp measurable_snd)))
  have heq : (fun p : Set.Iic t × Ω ↦ piecePulse ρ θ h p.1 p.2) = fun p ↦
      if θ p.2 < ((p.1 : ℝ≥0) : WithTop ℝ≥0) then
        historyPulse ρ (h' p.2 true).val ((p.1 : ℝ≥0) : ℝ) else 0 := by
    funext p
    simp only [piecePulse]
    split_ifs with hlt
    · have : θ p.2 ≤ t := hlt.le.trans (WithTop.coe_le_coe.mpr p.1.property)
      simp only [h', this, ite_true]
    · rfl
  rw [heq]
  exact (Measurable.ite hset hG measurable_const).stronglyMeasurable

end Pieces

/-! ### The admitted mind with state-dependent noise -/

/-- 02.12: **the activity floor as declared ranges**: the floor `0` on every activity, and no other
floor or cap. -/
def floorRanges {N n : ℕ} {T Λ : Type*} : Boundary (CoordinateIndex (Fin N) n T Λ) where
  lower v := if mindFloor v then some 0 else none
  upper _ := none
  lower_nonpos v a h := by
    split_ifs at h
    · cases h; exact le_rfl
  upper_nonneg _ _ h := by cases h

/-- 02.12: **the activity floor's ranges reflect as the floor does**: their reflection is the
zero-floor product reflection at the activities (`PathReflection.floor mindFloor`), constant two. -/
theorem floorRanges_pathReflection {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] :
    (floorRanges (N := N) (n := n) (T := T) (Λ := Λ)).pathReflection =
      PathReflection.floor mindFloor := by
  have hmap : ∀ {H : ℝ} (f : C(HorizonTime H, CoordinateIndex (Fin N) n T Λ → ℝ)),
      (floorRanges (N := N) (n := n) (T := T) (Λ := Λ)).reflection f =
        productReflection mindFloor f := by
    intro H f
    ext t v
    rcases v with ij | i | iba | il
    · simp [Boundary.reflection, floorRanges, mindFloor, intervalReflection, productReflection]
    all_goals
      simp [Boundary.reflection, floorRanges, mindFloor, intervalReflection, productReflection]
  unfold Boundary.pathReflection PathReflection.floor
  congr 1
  · funext H f
    exact hmap f
  · unfold Boundary.lip
    split_ifs with h
    · obtain ⟨v, -, hu⟩ := h
      simp [floorRanges] at hu
    · rfl

/-- **02.12: the admitted mind with noise that depends on the state**, as primitive data: the
Brownian sources on a filtration whose null sets are known at time `0`; the mind's coefficients
(C1, on the physical domain) and its noise amplitude, which reads the input, the pulse and the state
(C3), is Lipschitz on bounded sets (C1) and loads no trace row (D12); a physical start known at
time `0` and in `L²`; the strict-past world; the native reads and pauses; the horizon; the radius at
which the coefficients are truncated, which is the radius of the stray bound; the bound at which
the world input is clamped; the allowances of the stray bound; and the declared ranges at which the
state is reflected: the floor `0` on every activity and any further floors (at most `0`) and caps
(at least `0`), each floor at most its cap (`floorRanges`, the activity floor alone, is the ordinary
case). -/
structure StateMindData (Ω : Type*) [mΩ : MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  filtration : Filtration ℝ≥0 mΩ
  complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[filtration 0] s
  sources : J → ℝ≥0 → Ω → ℝ
  brownian : BrownianFiltration μ filtration sources
  data : MindDriftData (Fin N) n T Λ
  regular : PhysicalCoefficientRegularity data
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  amp : MindArguments (Fin N) n T Λ → CoordinateIndex (Fin N) n T Λ → J → ℝ
  amp_regular : LocallyLipschitz amp
  amp_trace : ∀ a i l, amp a (.inr (.inr (.inr (i, l)))) = 0
  start : Ω → PhysicalState N n T Λ
  start_measurable : Measurable[filtration 0] fun ω ↦ (start ω).val
  start_sq : MemLp (fun ω ↦ (start ω).val) 2 μ
  world : ℝ → FiniteActionHistory (Fin N) → Ω → Fin N → ℝ
  causal : CausalWorldHyp μ filtration world
  nonnegative : ∀ z h, ChronologicalHistory h → ∀ t, 0 ≤ t → 0 ≤ strictPastInput world t h z
  pause : Bool → ℝ
  pause_pos : ∀ c, 0 < pause c
  reads : PhysicalNativeReads N n T
  horizon : ℝ≥0
  radius : ℝ≥0
  radius_pos : 0 < radius
  inputBound : ℝ≥0
  allow : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ
  allow_pos : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i
  ranges : Boundary (CoordinateIndex (Fin N) n T Λ)
  ranges_floor : ∀ i, ranges.lower (.inr (.inl i)) = some 0
  ranges_order : ∀ v a b, ranges.lower v = some a → ranges.upper v = some b → a ≤ b

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- 02.12: the mind's drift on real coordinates, as a map of input, pulse and state. -/
def driftMap : MindArguments (Fin N) n T Λ → MindState (Fin N) n T Λ :=
  fun a ↦ assembledDrift (extendMindData M.data) a.1 a.2.1 a.2.2

theorem driftMap_regular : LocallyLipschitz M.driftMap :=
  assembledDrift_localLipschitz (extendMindData M.data) (extendMindData_regular M.data M.regular)

omit mΩ [Fintype J] in
theorem exists_ball_constants {E : Type*} [NormedAddCommGroup E]
    {F : MindArguments (Fin N) n T Λ → E} (hF : LocallyLipschitz F) (r : ℝ) :
    ∃ L K : ℝ≥0, LipschitzOnWith L F (Metric.closedBall 0 r) ∧
      ∀ a ∈ Metric.closedBall (0 : MindArguments (Fin N) n T Λ) r, ‖F a‖ ≤ K := by
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : MindArguments (Fin N) n T Λ) r) hF.locallyLipschitzOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : MindArguments (Fin N) n T Λ) r)
    |>.exists_bound_of_continuousOn hF.continuous.continuousOn
  exact ⟨L, ⟨max C 0, le_max_right _ _⟩, hL, fun a ha ↦ (hC a ha).trans (le_max_left _ _)⟩

/-- The radius of the ball the pieces' arguments lie in. -/
def argRadius : ℝ := M.inputBound + 1 + M.radius

/-- The Lipschitz constant of the pieces. -/
def pieceLip : ℝ≥0 :=
  max (exists_ball_constants M.driftMap_regular M.argRadius).choose
    (exists_ball_constants M.amp_regular M.argRadius).choose

/-- The bound of the pieces. -/
def pieceBound : ℝ≥0 :=
  max (exists_ball_constants M.driftMap_regular M.argRadius).choose_spec.choose
    (exists_ball_constants M.amp_regular M.argRadius).choose_spec.choose

theorem driftMap_lip : LipschitzOnWith M.pieceLip M.driftMap (Metric.closedBall 0 M.argRadius) :=
  (exists_ball_constants M.driftMap_regular M.argRadius).choose_spec.choose_spec.1.weaken
    (le_max_left _ _)

theorem amp_lip : LipschitzOnWith M.pieceLip M.amp (Metric.closedBall 0 M.argRadius) :=
  (exists_ball_constants M.amp_regular M.argRadius).choose_spec.choose_spec.1.weaken
    (le_max_right _ _)

theorem driftMap_bound {a : MindArguments (Fin N) n T Λ}
    (ha : a ∈ Metric.closedBall 0 M.argRadius) : ‖M.driftMap a‖ ≤ M.pieceBound :=
  ((exists_ball_constants M.driftMap_regular M.argRadius).choose_spec.choose_spec.2 a ha).trans
    (NNReal.coe_le_coe.mpr (le_max_left _ _))

theorem amp_bound {a : MindArguments (Fin N) n T Λ}
    (ha : a ∈ Metric.closedBall 0 M.argRadius) : ‖M.amp a‖ ≤ M.pieceBound :=
  ((exists_ball_constants M.amp_regular M.argRadius).choose_spec.choose_spec.2 a ha).trans
    (NNReal.coe_le_coe.mpr (le_max_right _ _))

/-- 02.12: the arguments a piece reads after `θ`: the predictable versions of the world input and
the focus pulse of the history `h`, clamped, and the state clamped to the ball of the radius. -/
def pieceArgs (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (z : ℝ≥0 × Ω)
    (x : MindState (Fin N) n T Λ) : MindArguments (Fin N) n T Λ :=
  (clampBox M.inputBound (predVersion (pieceInput M.world M.inputBound θ h) z),
    clampBox 1 (predVersion (piecePulse (M.pause true) θ h) z), clampBox M.radius x)

theorem pieceArgs_mem (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (z : ℝ≥0 × Ω)
    (x : MindState (Fin N) n T Λ) : M.pieceArgs θ h z x ∈ Metric.closedBall 0 M.argRadius := by
  rw [mem_closedBall_zero_iff]
  have h1 := mem_closedBall_zero_iff.mp (clampBox_mem M.inputBound
    (predVersion (pieceInput M.world M.inputBound θ h) z))
  have h2 := mem_closedBall_zero_iff.mp (clampBox_mem 1
    (predVersion (piecePulse (M.pause true) θ h) z))
  have h3 := mem_closedBall_zero_iff.mp (clampBox_mem M.radius x)
  have hU := M.inputBound.coe_nonneg
  have hR := M.radius.coe_nonneg
  simp only [pieceArgs, Prod.norm_def, max_le_iff, argRadius]
  push_cast at h2
  refine ⟨by linarith, by linarith, by linarith⟩

theorem pieceArgs_dist (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (z : ℝ≥0 × Ω)
    (x y : MindState (Fin N) n T Λ) :
    dist (M.pieceArgs θ h z x) (M.pieceArgs θ h z y) ≤ dist x y := by
  simp only [pieceArgs, Prod.dist_eq, dist_self, max_le_iff]
  exact ⟨dist_nonneg, dist_nonneg, by simpa using (clampBox_lipschitz M.radius).dist_le_mul x y⟩

theorem stronglyMeasurable_pieceArgs {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime M.filtration θ)
    {h : Ω → ClockHistories N} (hh : KnownAt M.filtration θ (emptyClocks N) h)
    (x : MindState (Fin N) n T Λ) :
    StronglyMeasurable[M.filtration.predictable] fun z ↦ M.pieceArgs θ h z x := by
  have hu := stronglyMeasurable_predVersion (progressive_pieceInput M.causal M.inputBound hθ hh)
    (norm_pieceInput_le M.world M.inputBound θ h) (measurable_pieceInput_time M.causal _ θ h)
  have hq := stronglyMeasurable_predVersion (progressive_piecePulse (M.pause true) hθ hh)
    (norm_piecePulse_le (M.pause true) θ h) (measurable_piecePulse_time (M.pause true) θ h)
  exact ((clampBox_lipschitz _).continuous.comp_stronglyMeasurable hu).prodMk
    (((clampBox_lipschitz _).continuous.comp_stronglyMeasurable hq).prodMk
      stronglyMeasurable_const)

/-- **02.12: a piece of the coefficients.** After the stopping time `θ`, the mind's drift (on real
coordinates) and its amplitude, read at the world input and focus pulse of the history `h` known at
`θ` and at the state clamped to the ball of the radius; Lipschitz and bounded, so Lipschitz on
bounded sets and of linear growth. -/
def piece {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime M.filtration θ) {h : Ω → ClockHistories N}
    (hh : KnownAt M.filtration θ (emptyClocks N) h) :
    ItoFiltration.LocalCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J where
  drift z x := M.driftMap (M.pieceArgs θ h z x)
  amp z x := M.amp (M.pieceArgs θ h z x)
  drift_meas x := M.driftMap_regular.continuous.comp_stronglyMeasurable
    (M.stronglyMeasurable_pieceArgs hθ hh x)
  amp_meas x := M.amp_regular.continuous.comp_stronglyMeasurable
    (M.stronglyMeasurable_pieceArgs hθ hh x)
  lip _ := M.pieceLip
  drift_lip _ z := LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦
    (M.driftMap_lip.dist_le_mul _ (M.pieceArgs_mem θ h z x) _ (M.pieceArgs_mem θ h z y)).trans
      (mul_le_mul_of_nonneg_left (M.pieceArgs_dist θ h z x y) M.pieceLip.coe_nonneg))
  amp_lip _ z := LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦
    (M.amp_lip.dist_le_mul _ (M.pieceArgs_mem θ h z x) _ (M.pieceArgs_mem θ h z y)).trans
      (mul_le_mul_of_nonneg_left (M.pieceArgs_dist θ h z x y) M.pieceLip.coe_nonneg))
  K := M.pieceBound
  drift_growth z x := (M.driftMap_bound (M.pieceArgs_mem θ h z x)).trans
    (le_mul_of_one_le_right M.pieceBound.coe_nonneg (le_add_of_nonneg_right (norm_nonneg x)))
  amp_growth z x := (M.amp_bound (M.pieceArgs_mem θ h z x)).trans
    (le_mul_of_one_le_right M.pieceBound.coe_nonneg (le_add_of_nonneg_right (norm_nonneg x)))

end StateMindData

end
end MindFormal
