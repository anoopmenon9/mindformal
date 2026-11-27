import MindFormal.Run.CoupledUniqueness
import MindFormal.Equations.NativeMeasurability
set_option linter.style.header false

namespace MindFormal.FiniteClocks
noncomputable section
open Set
attribute [local instance] Classical.propDecidable
variable {K : Type*} [Fintype K] [Nonempty K]

/-- Valid chronological records, one for each clock in a finite family. -/
abbrev Histories (K : Type*) (N : K → ℕ) :=
  (c : K) → {h : FiniteActionHistory (Fin (N c)) // ChronologicalHistory h}

/-- 02.12: the response to prescribed finite records, before native coupling.
The physical constructor below supplies this from the original equations.
Strict-past agreement implies agreement of continuous states through the read
time; this is a causal fixed-input property, not coupled existence. -/
structure Flow (K : Type*) (H : ℝ) (N : K → ℕ) (E : Type*) [TopologicalSpace E] where
  horizon_nonneg : 0 ≤ H
  pause : K → ℝ
  pause_pos : ∀ c, 0 < pause c
  guard : (c : K) → C(E, Fin (N c) → ℝ)
  score : (c : K) → E → Fin (N c) → ℝ
  path : Histories K N → C(HorizonTime H, E)
  causal : ∀ h k (a : HorizonTime H),
    (∀ c, actionPast a (h c).val = actionPast a (k c).val) →
    ∀ t : HorizonTime H, t ≤ a → path h t = path k t

/-- 02.12: native schedules observed on the given-record response path. -/
def Flow.schedule {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) (h : Histories K N) (c : K) :=
  nativeScheduleOfPaths (fun t ↦ F.guard c ((F.path h).IccExtend F.horizon_nonneg t))
    (fun t ↦ F.score c ((F.path h).IccExtend F.horizon_nonneg t)) H (F.pause c)
    (F.pause_pos c) (fun _ ↦ by fun_prop)

/-- 02.12: accepted record prefixes of one physical response, with a common
cursor. The first unaccepted hit is no earlier than the cursor. After the
initial resolution and every subsequent step it is strictly later. -/
structure Prefix {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) where
  history : Histories K N
  count : K → ℕ
  time : HorizonTime H
  records_eq : ∀ c, (history c).val = nativePrefixHistory (F.schedule history c) (count c)
  occupied : ∀ c k, k < count c → ∃ p, ((F.schedule history c).search k).event = some p
  accepted_le : ∀ c k, k < count c → ∀ t i,
    ((F.schedule history c).search k).event = some (t, i) → t ≤ time
  next_ge : ∀ c t i, ((F.schedule history c).search (count c)).event = some (t, i) →
    (time : ℝ) ≤ t

/-- Earliest native hit across all clocks, capped by the horizon. Expirations
are already part of the prescribed-history response and need no new record. -/
def Prefix.nextValue {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) : ℝ :=
  min H (Finset.univ.inf' Finset.univ_nonempty
    (fun c ↦ nativeHitTime ((F.schedule P.history c).search (P.count c))))

/-- The common next switch is within the horizon and cannot precede the
accepted cursor, including clocks whose first event occurs at zero. -/
theorem finite_next_bounds {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) :
    (P.time : ℝ) ≤ P.nextValue ∧ P.nextValue ≤ H := by
  refine ⟨le_min P.time.property.2 ?_, min_le_left _ _⟩
  apply (Finset.le_inf'_iff _ _).mpr
  intro c _
  cases he : ((F.schedule P.history c).search (P.count c)).event with
  | none => simp only [nativeHitTime, he, Option.elim_none]; linarith [P.time.property.2]
  | some p => simpa [nativeHitTime, he] using P.next_ge c p.1 p.2 he

/-- 02.12: the selected merged switch lies in the compact horizon. -/
def Prefix.nextTime {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) : HorizonTime H :=
  ⟨P.nextValue, P.time.property.1.trans (finite_next_bounds P).1,
    (finite_next_bounds P).2⟩

/-- 02.12: the merged switch precedes every clock's next hit.
The minimum includes the horizon, so a clock need not fire at that switch. This is deterministic. -/
theorem finite_next_le_hit {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) :
    P.nextValue ≤ nativeHitTime ((F.schedule P.history c).search (P.count c)) := by
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ c))

omit [Fintype K] [Nonempty K] in
/-- 02.12: agreement of two response paths through a transfers any native
event through a, with the same clock and positive pause. Finite labels, a in
the common horizon and continuous qualification observations are built into
Flow. Ranking observations are arbitrary; equality at the hit suffices. -/
theorem finite_schedule_transfer {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) (h k : Histories K N) (a : HorizonTime H)
    (he : ∀ t : HorizonTime H, t ≤ a → F.path h t = F.path k t) (c : K) :
    ∀ n t i, ((F.schedule h c).search n).event = some (t, i) → t ≤ a →
      ((F.schedule k c).search n).event = some (t, i) := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) :
      (F.path h).IccExtend F.horizon_nonneg t = (F.path k).IccExtend F.horizon_nonneg t := by
    let u : HorizonTime H := ⟨t, ht.1, ht.2.trans a.property.2⟩
    rw [show (F.path h).IccExtend F.horizon_nonneg t = F.path h u from
      Set.IccExtend_val F.horizon_nonneg (F.path h) u]
    rw [show (F.path k).IccExtend F.horizon_nonneg t = F.path k u from
      Set.IccExtend_val F.horizon_nonneg (F.path k) u]
    exact he u ht.2
  exact native_schedule_local_transfer (F.schedule h c) (F.schedule k c) a.property.2
    (fun t ht ↦ congrArg (F.guard c) (hp t ht))
    (fun t ht ↦ congrArg (F.score c) (hp t ht))



/-- 02.12: counts after resolving all clocks at the one merged switch. -/
def Prefix.stepCount {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) : ℕ :=
  nativeAdvance (F.schedule P.history c) (P.count c) P.nextValue

/-- 02.12: all updated histories come from the same already determined
continuous path at the switch. No recomputation between simultaneous labels occurs. -/
def Prefix.stepHistory {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) : Histories K N := fun c ↦
  ⟨nativePrefixHistory (F.schedule P.history c) (P.stepCount c), nativePrefixHistory_valid _ _⟩

/-- 02.12: every accepted slot of the update is an actual event of the old
response. The old prefix is occupied, and a count is increased only by its
actual next event at the switch. This is the finite-record step of coupling. -/
theorem finite_step_old_occupied {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) :
    ∀ k < P.stepCount c, ∃ p, ((F.schedule P.history c).search k).event = some p := by
  exact nativeAdvance_occupied _ _ _ (P.occupied c)

/-- 02.12: every accepted old-response event is at or before the chosen
switch. Earlier records are bounded by the old cursor and the newly accepted
ones occur at the switch itself; no advance-time inequality is a premise. -/
theorem finite_step_old_times {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) :
    ∀ k < P.stepCount c, ∀ t i,
      ((F.schedule P.history c).search k).event = some (t, i) → t ≤ P.nextValue := by
  exact nativeAdvance_times _ _ _ (fun k hk t i he ↦
    (P.accepted_le c k hk t i he).trans (finite_next_bounds P).1)

/-- 02.12: the new prescribed-record solution agrees with the old solution
through the switch. CoupledFlow supplies the independently proved strict-past
causality of the fixed-input solver. The simultaneous actual native insertions preserve
that past, so no path-matching or coupled compatibility conclusion is assumed. -/
theorem finite_step_paths {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) :
    ∀ t : HorizonTime H, t ≤ P.nextTime → F.path P.history t = F.path P.stepHistory t := by
  apply F.causal P.history P.stepHistory P.nextTime
  intro c
  rw [P.records_eq c]
  exact (nativeAdvance_past (F.schedule P.history c) (P.count c) P.nextValue).symm

/-- 02.12: each updated finite record is precisely a prefix of the NEW
solution's own native schedule. This follows from strict-past path agreement
and native event locality, not a premise that the recomputed solution preserves
records. All clocks and simultaneous fixed-priority selections are included. -/
theorem finite_step_prefix {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) :
    (P.stepHistory c).val = nativePrefixHistory (F.schedule P.stepHistory c) (P.stepCount c) := by
  apply nativePrefixHistory_congr
  intro k hk
  obtain ⟨⟨t, i⟩, he⟩ := finite_step_old_occupied P c k hk
  have ht := finite_step_old_times P c k hk t i he
  have he' := finite_schedule_transfer F P.history P.stepHistory P.nextTime
    (finite_step_paths P) c k t i he ht
  exact he.trans he'.symm

/-- 02.12: after resolving a merged switch, the next native hit of any
clock is strictly later. New physical paths agree through the switch, a clock
which fired is refractory, and a clock which did not fire had no hit there.
Thus simultaneous resolution creates no repeated zero-time event. -/
theorem finite_step_next_strict {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) :
    ∀ t i, ((F.schedule P.stepHistory c).search (P.stepCount c)).event = some (t, i) →
      P.nextValue < t := by
  intro t i he
  by_contra hn
  have hta : t ≤ P.nextValue := le_of_not_gt hn
  have he' := finite_schedule_transfer F P.stepHistory P.history P.nextTime
    (fun t ht ↦ (finite_step_paths P t ht).symm) c _ t i he hta
  change ((F.schedule P.history c).search
    (nativeAdvance (F.schedule P.history c) (P.count c) P.nextValue)).event = some (t, i) at he'
  unfold nativeAdvance at he'
  by_cases h : ∃ j, ((F.schedule P.history c).search (P.count c)).event =
      some (P.nextValue, j)
  · rw [ite_eq_left h] at he'
    obtain ⟨j, hj⟩ := h
    have hsep := native_event_separated (F.schedule P.history c)
      (Nat.lt_succ_self _) hj he'
    linarith [F.pause_pos c]
  · rw [ite_eq_right h] at he'
    have hnext := finite_next_le_hit P c
    have ht : P.nextValue ≤ t := by simpa [nativeHitTime, he'] using hnext
    have htime := le_antisymm ht hta
    exact h ⟨i, by simpa [htime] using he'⟩

/-- 02.12: one complete merged step. The old path supplies every search,
the native updates supply the histories, and the fixed-input solver supplies
the continuation. All accepted-prefix invariants are proved below. -/
def Prefix.step {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) : Prefix F where
  history := P.stepHistory
  count := P.stepCount
  time := P.nextTime
  records_eq := finite_step_prefix P
  occupied := by
    intro c k hk
    obtain ⟨⟨t, i⟩, he⟩ := finite_step_old_occupied P c k hk
    exact ⟨(t, i), finite_schedule_transfer F P.history P.stepHistory P.nextTime
      (finite_step_paths P) c k t i he (finite_step_old_times P c k hk t i he)⟩
  accepted_le := by
    intro c k hk t i he
    obtain ⟨⟨u, j⟩, hu⟩ := finite_step_old_occupied P c k hk
    have hle := finite_step_old_times P c k hk u j hu
    have hu' := finite_schedule_transfer F P.history P.stepHistory P.nextTime
      (finite_step_paths P) c k u j hu hle
    have ht := congrArg Prod.fst (Option.some.inj (he.symm.trans hu'))
    exact ht.le.trans hle
  next_ge := fun c t i he ↦ (finite_step_next_strict P c t i he).le


/-- Remaining record slots, summed over the finite clocks. Refractoriness
supplies the cap separately for every clock; there is no shared pause. -/
def Prefix.budget {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) : ℕ :=
  ∑ c, (⌊H / F.pause c⌋₊ + 1 - P.count c)

omit [Fintype K] [Nonempty K] in
/-- Every occupied prefix obeys its own refractory count bound. -/
theorem finite_count_bound {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (c : K) :
    P.count c ≤ ⌊H / F.pause c⌋₊ + 1 :=
  native_prefix_count_bound _ _ (P.occupied c)

/-- A nonterminal merged switch accepts at least one actual native hit. -/
theorem finite_step_hit {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (hH : P.nextValue < H) :
    ∃ c i, ((F.schedule P.history c).search (P.count c)).event = some (P.nextValue, i) := by
  have hm : P.nextValue = Finset.univ.inf' Finset.univ_nonempty
      (fun c ↦ nativeHitTime ((F.schedule P.history c).search (P.count c))) := by
    rcases min_choice H (Finset.univ.inf' Finset.univ_nonempty
      (fun c ↦ nativeHitTime ((F.schedule P.history c).search (P.count c)))) with h | h
    · exact (ne_of_lt hH h).elim
    · exact h
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun c ↦ nativeHitTime ((F.schedule P.history c).search (P.count c)))
  have heq := hm.trans hc
  cases he : ((F.schedule P.history c).search (P.count c)).event with
  | none => simp only [nativeHitTime, he, Option.elim_none] at heq; linarith
  | some p =>
    have ht : P.nextValue = p.1 := by simpa [nativeHitTime, he] using heq
    exact ⟨c, p.2, by simpa [ht] using he⟩

/-- The count budget strictly decreases at every nonterminal switch,
even if different minds' clocks have arbitrarily close release times. -/
theorem finite_budget_decreases {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) (hH : P.nextValue < H) :
    P.step.budget < P.budget := by
  have hmono (c : K) : P.count c ≤ P.step.count c := by
    change _ ≤ nativeAdvance _ _ _
    unfold nativeAdvance
    split_ifs <;> omega
  obtain ⟨c, i, hc⟩ := finite_step_hit P hH
  have hs : P.step.count c = P.count c + 1 := by
    change nativeAdvance _ _ _ = _
    rw [nativeAdvance, ite_eq_left ⟨i, hc⟩]
  have hcap := finite_count_bound P.step c
  unfold Prefix.budget
  apply Finset.sum_lt_sum
  · intro j _
    exact Nat.sub_le_sub_left (hmono j) _
  · exact ⟨c, Finset.mem_univ c, by omega⟩

/-- The finite-clock assembly terminates without a supplied joint history. -/
theorem finite_termination {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    {F : Flow K H N E} (P : Prefix F) :
    ∃ n : ℕ, 0 < n ∧ n ≤ P.budget + 1 ∧
      let Q := (Prefix.step^[n]) P
      (Q.time : ℝ) = H ∧ ∀ c, ((F.schedule Q.history c).search (Q.count c)).event = none := by
  suffices ∀ b, ∀ P : Prefix F, P.budget = b →
      ∃ n : ℕ, 0 < n ∧ n ≤ P.budget + 1 ∧
        let Q := (Prefix.step^[n]) P
        (Q.time : ℝ) = H ∧ ∀ c,
          ((F.schedule Q.history c).search (Q.count c)).event = none from this _ P rfl
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro P hb
    by_cases hH : P.nextValue = H
    · refine ⟨1, by omega, by omega, hH, ?_⟩
      intro c
      change ((F.schedule P.step.history c).search (P.step.count c)).event = none
      cases he : ((F.schedule P.step.history c).search (P.step.count c)).event with
      | none => rfl
      | some p =>
        have hs := finite_step_next_strict P c p.1 p.2 he
        have ha := ((F.schedule P.step.history c).search (P.step.count c)).attained p.1 p.2 he
        linarith
    · have hd : P.step.budget < b := by
        rw [← hb]
        exact finite_budget_decreases P (lt_of_le_of_ne (finite_next_bounds P).2 hH)
      obtain ⟨n, hn, hnb, hdone⟩ := ih P.step.budget hd P.step rfl
      refine ⟨n+1, by omega, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using hdone

/-- Empty histories supply a valid starting prefix even when native
guards already qualify at time zero. The first step resolves all ties. -/
def Flow.initial {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) : Prefix F where
  history := fun c ↦ ⟨emptyHistory (Fin (N c)), emptyHistory_valid _⟩
  count := fun _ ↦ 0
  time := ⟨0, le_rfl, F.horizon_nonneg⟩
  records_eq := by
    intro c
    apply Subtype.ext
    funext k
    simp [emptyHistory, nativePrefixHistory, historyTake]
  occupied := by intro c k hk; omega
  accepted_le := by intro c k hk; omega
  next_ge := by
    intro c t i he
    simpa using native_event_time_lower (F.schedule
      (fun c ↦ ⟨emptyHistory (Fin (N c)), emptyHistory_valid _⟩) c) 0 t i he

omit [Fintype K] in
/-- The full native histories of arbitrarily many refractory clocks are
constructed from the causal prescribed-history solver. Neither a fixed
point nor its terminating event list is an assumption. -/
theorem finite_assembly [Finite K] {H : ℝ} {N : K → ℕ} {E : Type*} [TopologicalSpace E]
    (F : Flow K H N E) :
    ∃ h : Histories K N, ∀ c, (h c).val = nativeActionHistory (F.schedule h c) := by
  let := Fintype.ofFinite K
  obtain ⟨n, _, _, _, he⟩ := finite_termination F.initial
  let Q := (Prefix.step^[n]) F.initial
  refine ⟨Q.history, fun c ↦ ?_⟩
  exact (Q.records_eq c).trans (nativePrefixHistory_complete _ _ (he c))

end
end MindFormal.FiniteClocks
