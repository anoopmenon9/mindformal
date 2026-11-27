import MindFormal.Run.A641Awareness.Population

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

theorem native_event_slot (H : ℝ≥0) (a : A) (ω : Ω) (k : ℕ) (t : ℝ) (i : Fin (N a)) :
    (GivenHistoryRecords.search E.observed H a ω k).event=some (t,i) ↔
      (E.observed.records H ω a false).val.val k=(t,Sum.inl i) := by
  rw [GivenHistoryRecords.record_slot]
  cases he : (GivenHistoryRecords.search E.observed H a ω k).event with
  | none => simp [emptyActionSlot]
  | some p => rcases p with ⟨s,j⟩;simp

theorem native_event_horizon {S T : ℝ≥0} (hST : S ≤ T) (a : A) (ω : Ω) (k : ℕ)
    (t : ℝ) (i : Fin (N a)) (ht : t ≤ S) :
    (GivenHistoryRecords.search E.observed S a ω k).event=some (t,i) ↔
      (GivenHistoryRecords.search E.observed T a ω k).event=some (t,i) := by
  classical
  rw [native_event_slot,native_event_slot]
  have hr := congrArg (fun h : ClockHistories (N a) ↦ (h false).val.val k)
    (E.observed.records_prefix hST ω a)
  change (E.observed.records S ω a false).val.val k=
    if slotTime ((E.observed.records T ω a false).val.val k) ≤ (S : WithTop ℝ≥0)
      then (E.observed.records T ω a false).val.val k else emptyActionSlot (Fin (N a)) at hr
  constructor
  · intro he
    rw [he] at hr
    split_ifs at hr
    · exact hr.symm
    · have hh := congrArg Prod.snd hr
      simp only [emptyActionSlot] at hh
      contradiction
  · intro he
    rw [he] at hr
    have hk : slotTime (t,Sum.inl i) ≤ (S : WithTop ℝ≥0) := by
      exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht)
    simpa only [ite_eq_left hk] using hr

theorem correct_time_below_horizon (H : ℝ≥0) (a : A) (ω : Ω) (i : Fin (N a))
    {t : ℝ} (ht : t ∈ correctTimes E a ω i) (hH : t ≤ H) :
    ∃ k,(GivenHistoryRecords.search E.observed H a ω k).event=some (t,i) := by
  obtain ⟨_,T,k,he⟩ := ht
  rcases le_total T H with hTH | hHT
  · exact ⟨k,(native_event_horizon E hTH a ω k t i
      ((GivenHistoryRecords.search E.observed T a ω k).attained t i he).2.1).mp he⟩
  · exact ⟨k,(native_event_horizon E hHT a ω k t i hH).mpr he⟩

theorem identification_bracket (H : ℝ≥0) (a : A) (ω : Ω) (i : Fin (N a))
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ H)
    (event : ∃ t ∈ Icc lo hi,∃ k,
      (GivenHistoryRecords.search E.observed H a ω k).event=some (t,i))
    (exclude : ∀ t ∈ Ico (0:ℝ) lo,
      GivenHistoryRecords.score E.observed H a ω t i < (E.observed.member a).reads.actionBar) :
    lo ≤ identification E a i ω ∧ identification E a i ω ≤ hi := by
  obtain ⟨t,ht,k,he⟩ := event
  have hmem : t ∈ correctTimes E a ω i := ⟨hlo.trans ht.1,H,k,he⟩
  have hn : (correctTimes E a ω i).Nonempty := ⟨t,hmem⟩
  have hb : BddBelow (correctTimes E a ω i) := ⟨0,fun _ h ↦ h.1⟩
  refine ⟨le_csInf hn ?_,(csInf_le hb hmem).trans ht.2⟩
  intro s hs
  by_contra hh
  have hsl : s<lo := lt_of_not_ge hh
  obtain ⟨q,hq⟩ := correct_time_below_horizon E H a ω i hs (hsl.le.trans (ht.1.trans (ht.2.trans hhi)))
  have hg := ((GivenHistoryRecords.search E.observed H a ω q).attained s i hq).2.2
  rw [GivenHistoryRecords.guard_eq] at hg
  split_ifs at hg
  · linarith [exclude s ⟨hs.1,hsl⟩]
  · norm_num at hg

end
end MindFormal.A641Awareness
