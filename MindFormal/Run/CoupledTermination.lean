import MindFormal.Run.CoupledStep
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
attribute [local instance] Classical.propDecidable

/-- 02.12: maximum native record count for each positive refractory period. -/
def CoupledFlow.cap {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : CoupledFlow H N E) (c : Bool) : ℕ := ⌊H / F.pause c⌋₊ + 1

/-- 02.12: twice the remaining possible hits plus the outstanding release.
This counts release/expiry-only switches as well as the two kinds of hits. -/
def CoupledPrefix.weight {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) : ℕ :=
  2 * (F.cap c - P.count c) + if (P.time : ℝ) < P.release c then 1 else 0

/-- 02.12: finite termination measure for the merged switch induction. -/
def CoupledPrefix.budget {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) : ℕ := P.weight false + P.weight true

/-- 02.12: for a CoupledFlow with nonnegative horizon, finite labels and
positive pauses, any accepted occupied native prefix obeys its refractory
count bound. The prescribed-response flow is used for constant additive noise. -/
theorem coupled_count_bound {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) : P.count c ≤ F.cap c := by
  exact native_prefix_count_bound (F.schedule P.history c) (P.count c) (P.occupied c)

/-- 02.12: if a clock does not fire at the merged switch, its next release
is unchanged. The old accepted native events are preserved by strict-past
causality; equality of releases is a conclusion, not a continuation premise.
All flow assumptions are those of the constant-additive-response construction. -/
theorem coupled_release_unchanged {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool)
    (hc : ¬ ∃ i, ((F.schedule P.history c).search (P.count c)).event =
      some (P.nextValue, i)) : P.step.release c = P.release c := by
  have hn : P.stepCount c = P.count c := by
    simp only [CoupledPrefix.stepCount, nativeAdvance, ite_eq_right hc]
  change (F.schedule P.stepHistory c).release (P.stepCount c) = _
  rw [hn]
  symm
  apply native_release_eq_of_prefix
  intro k hk
  obtain ⟨⟨t,i⟩,he⟩ := P.occupied c k hk
  exact ⟨(t,i),he,coupled_schedule_transfer F P.history P.stepHistory P.nextTime
    (coupled_step_paths P) c k t i he
    ((P.accepted_le c k hk t i he).trans (coupled_next_bounds P).1)⟩

/-- 02.12: one clock's finite termination weight never increases, and
strictly decreases when it fires. This uses only native count bounds, the
proved release preservation, nonnegative horizon and positive pauses of the
causal response flow, specialized later to constant-amplitude physical paths. -/
theorem coupled_weight_step {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    P.step.weight c ≤ P.weight c ∧
      ((∃ i, ((F.schedule P.history c).search (P.count c)).event =
        some (P.nextValue, i)) → P.step.weight c < P.weight c) := by
  by_cases hc : ∃ i, ((F.schedule P.history c).search (P.count c)).event =
      some (P.nextValue, i)
  · have hn : P.step.count c = P.count c + 1 := by
      simp only [CoupledPrefix.step, CoupledPrefix.stepCount, nativeAdvance, ite_eq_left hc]
    have hb := coupled_count_bound P.step c
    unfold CoupledPrefix.weight
    rw [hn] at hb ⊢
    split_ifs <;> omega
  · have hn : P.step.count c = P.count c := by
      simp only [CoupledPrefix.step, CoupledPrefix.stepCount, nativeAdvance, ite_eq_right hc]
    have hr := coupled_release_unchanged P c hc
    have ht : (P.time : ℝ) ≤ P.step.time := (coupled_next_bounds P).1
    refine ⟨?_, fun h ↦ (hc h).elim⟩
    unfold CoupledPrefix.weight
    rw [hn, hr]
    split_ifs with hnew hold hold
    · omega
    · exact (hold (lt_of_le_of_lt ht hnew)).elim
    · omega
    · omega

/-- 02.12: reaching an outstanding release without firing removes that
clock's pending-release unit. With positive pauses and the prefix invariants,
the histories/path need no change at this switch. This deterministic lemma
also counts focus expiry in the constant-amplitude construction. -/
theorem coupled_weight_release {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool)
    (hc : ¬ ∃ i, ((F.schedule P.history c).search (P.count c)).event =
      some (P.nextValue, i))
    (ha : P.nextValue = P.pending c) (hH : P.nextValue < H) :
    P.step.weight c < P.weight c := by
  have hp : (P.time : ℝ) < P.release c := by
    by_contra hn
    simp only [CoupledPrefix.pending, ite_eq_right hn] at ha
    linarith
  have he : P.nextValue = P.release c := by
    simpa only [CoupledPrefix.pending, ite_eq_left hp] using ha
  have hn : P.step.count c = P.count c := by
    simp only [CoupledPrefix.step, CoupledPrefix.stepCount, nativeAdvance, ite_eq_right hc]
  have hr := coupled_release_unchanged P c hc
  have ht : (P.step.time : ℝ) = P.release c := he
  simp only [CoupledPrefix.weight, hn, hr, ht, lt_self_iff_false, ite_false, ite_eq_left hp]
  omega

/-- 02.12: every merged switch before H strictly decreases the natural
budget. A hit consumes an available record; otherwise the selected minimum
must be a pending release/expiry. Thus positive elapsed time alone is not used
to infer termination. Assumptions are precisely a causal CoupledFlow and its
proved prefix invariants, for the constant-additive-response application. -/
theorem coupled_budget_decreases {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (hH : P.nextValue < H) :
    P.step.budget < P.budget := by
  have hf := coupled_weight_step P false
  have ht := coupled_weight_step P true
  suffices P.step.weight false < P.weight false ∨ P.step.weight true < P.weight true by
    unfold CoupledPrefix.budget
    rcases this with h | h <;> omega
  by_cases hcf : ∃ i, ((F.schedule P.history false).search (P.count false)).event =
      some (P.nextValue, i)
  · exact Or.inl (hf.2 hcf)
  by_cases hct : ∃ i, ((F.schedule P.history true).search (P.count true)).event =
      some (P.nextValue, i)
  · exact Or.inr (ht.2 hct)
  have hhit (c : Bool) (hc : ¬ ∃ i,
      ((F.schedule P.history c).search (P.count c)).event = some (P.nextValue,i)) :
      P.nextValue ≠ nativeHitTime ((F.schedule P.history c).search (P.count c)) := by
    intro heq
    cases he : ((F.schedule P.history c).search (P.count c)).event with
    | none => simp only [nativeHitTime, he, Option.elim_none] at heq; linarith
    | some p =>
      have heq' : P.nextValue = p.1 := by simpa [nativeHitTime, he] using heq
      exact hc ⟨p.2, by simpa [heq'] using he⟩
  have hm : P.nextValue = P.pending false ∨ P.nextValue = P.pending true := by
    have hmin : P.nextValue = H ∨
        P.nextValue = nativeHitTime ((F.schedule P.history false).search (P.count false)) ∨
        P.nextValue = nativeHitTime ((F.schedule P.history true).search (P.count true)) ∨
        P.nextValue = P.pending false ∨ P.nextValue = P.pending true := by
      rcases min_choice H (min
          (min (nativeHitTime ((F.schedule P.history false).search (P.count false)))
            (nativeHitTime ((F.schedule P.history true).search (P.count true))))
          (min (P.pending false) (P.pending true))) with h | h
      · exact Or.inl h
      · rcases min_choice
            (min (nativeHitTime ((F.schedule P.history false).search (P.count false)))
              (nativeHitTime ((F.schedule P.history true).search (P.count true))))
            (min (P.pending false) (P.pending true)) with h' | h'
        · rcases min_choice
              (nativeHitTime ((F.schedule P.history false).search (P.count false)))
              (nativeHitTime ((F.schedule P.history true).search (P.count true))) with h'' | h''
          · exact Or.inr (Or.inl (h.trans (h'.trans h'')))
          · exact Or.inr (Or.inr (Or.inl (h.trans (h'.trans h''))))
        · rcases min_choice (P.pending false) (P.pending true) with h'' | h''
          · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans (h'.trans h'')))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (h'.trans h'')))))
    rcases hmin with h | h | h | h | h
    · exact (ne_of_lt hH h).elim
    · exact (hhit false hcf h).elim
    · exact (hhit true hct h).elim
    · exact Or.inl h
    · exact Or.inr h
  exact hm.imp (fun h ↦ coupled_weight_release P false hcf h hH)
    (fun h ↦ coupled_weight_release P true hct h hH)

/-- 02.12: the actual merged step terminates in finitely many iterations,
with a settled horizon prefix and no unaccepted native events. Finite labels,
nonnegative H, positive pauses and strict-past causality are the full flow
assumptions; no terminating run or event sequence is supplied. The flow is
instantiated by the constant-amplitude physical solver below. -/
theorem coupled_termination {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) :
    ∃ n : ℕ, 0 < n ∧ n ≤ P.budget + 1 ∧
      let Q := (CoupledPrefix.step^[n]) P
      (Q.time : ℝ) = H ∧ ∀ c, ((F.schedule Q.history c).search (Q.count c)).event = none := by
  suffices ∀ b, ∀ P : CoupledPrefix F, P.budget = b →
      ∃ n : ℕ, 0 < n ∧ n ≤ P.budget + 1 ∧
        let Q := (CoupledPrefix.step^[n]) P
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
        have hs := coupled_step_next_strict P c p.1 p.2 he
        have ha := ((F.schedule P.step.history c).search (P.step.count c)).attained p.1 p.2 he
        linarith
    · have hd : P.step.budget < b := by
        rw [← hb]
        exact coupled_budget_decreases P (lt_of_le_of_ne (coupled_next_bounds P).2 hH)
      obtain ⟨n, hn, hnb, hdone⟩ := ih P.step.budget hd P.step rfl
      refine ⟨n+1, by omega, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using hdone

end
end MindFormal
