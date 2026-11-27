import MindFormal.Example.A678PracticeCounters.NativeBounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678PracticeCounters
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {k : Fin 3} {r : Native k hB} {L : r.Regulator} {ω : Ω}

/-- The first test slot after its declared onset, read from the actual V
search. Label 0 is correct, label 1 is an error, and none is timeout at 5/2. -/
def testRead (L : r.Regulator) (ω : Ω) (q : ℝ) (n : ℕ) : Option (ℝ × Fin 2) :=
  ((actual L).nativeSearch (5 / 2) ω () false n).event.map (fun p ↦ (p.1-q,p.2))

namespace Certified
variable (Q : Certified L ω)

theorem actual_release {n : ℕ} {d : ℝ} (hd : (schedule L ω).release n = d)
    (hd0 : 0 ≤ d) : (actual L).nativeRelease (5 / 2) ω () false n = d := by
  unfold ObservedContinuation.nativeRelease
  rw [hd]
  change max d 0 = d
  exact max_eq_left hd0

include Q

theorem early_quality (m : Fin 2) :
    0 ≤ (actual L).nativeGuard (5 / 2) ω () false (m : ℕ) 0 ∧
      ∀ j : Fin 2, j ≠ 0 →
        0 ≤ (actual L).nativeGuard (5 / 2) ω () false (m : ℕ) j →
        (actual L).nativeScore (5 / 2) ω () false (m : ℕ) j <
          (actual L).nativeScore (5 / 2) ω () false (m : ℕ) 0 := by
  have ht : ((m : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases m <;> norm_num
  have ht' : ((m : ℕ) : ℝ) ∈ Icc (0 : ℝ) (5 / 2) := ⟨ht.1,by linarith [ht.2]⟩
  fin_cases k
  · refine ⟨Q.value_correct rfl ht,?_⟩
    intro j hj hg
    fin_cases j
    · exact False.elim (hj rfl)
    · exact False.elim ((not_le_of_gt (Q.value_rival rfl ht')) hg)
  · have hm : 0 ≤ (actual L).nativeGuard (5 / 2) ω () false (m : ℕ) 0 ∧
        (actual L).nativeScore (5 / 2) ω () false (m : ℕ) 1 <
          (actual L).nativeScore (5 / 2) ω () false (m : ℕ) 0 := by
      fin_cases m
      · simpa using Q.race_zero rfl
      · simpa using Q.race_one rfl
    refine ⟨hm.1,?_⟩
    intro j hj _
    fin_cases j
    · exact False.elim (hj rfl)
    · exact hm.2
  · refine ⟨(Q.release_correct rfl ht').1,?_⟩
    intro j hj hg
    fin_cases j
    · exact False.elim (hj rfl)
    · exact False.elim ((not_le_of_gt (Q.release_correct rfl ht').2) hg)

theorem first_two :
    ((schedule L ω).search 0).event = some (0,0) ∧
      ((schedule L ω).search 1).event = some (1,0) := by
  have h0 := RetellingSeparation.event_at_release
    ((actual L).nativeSearch (5 / 2) ω () false 0)
    (actual_release (schedule L ω).initial_release le_rfl)
    (by norm_num : (0 : ℝ) ≤ (5 / 2 : ℝ≥0)) 0
    (by simpa using (Q.early_quality 0).1) (by simpa using (Q.early_quality 0).2)
  have hr : (schedule L ω).release 1 = 1 := by
    rw [(schedule L ω).next_release 0 0 0 h0]
    rw [pause_eq]
    norm_num
  exact ⟨h0,RetellingSeparation.event_at_release
    ((actual L).nativeSearch (5 / 2) ω () false 1) (actual_release hr (by norm_num))
    (by norm_num : (1 : ℝ) ≤ (5 / 2 : ℝ≥0)) 0
      (by simpa using (Q.early_quality 1).1) (by simpa using (Q.early_quality 1).2)⟩

theorem releases :
    (schedule L ω).release 1 = 1 ∧ (schedule L ω).release 2 = 2 := by
  have h := Q.first_two
  constructor
  · rw [(schedule L ω).next_release 0 0 0 h.1]
    rw [pause_eq]
    norm_num
  · rw [(schedule L ω).next_release 1 1 0 h.2]
    rw [pause_eq]
    norm_num

theorem value_timeout (hk : k = 0) : ((schedule L ω).search 2).event = none := by
  change ((actual L).nativeSearch (5 / 2) ω () false 2).event = none
  apply (native_none_iff _).mpr
  rw [actual_release Q.releases.2 (by norm_num)]
  exact fun t ht i ↦ Q.value_closed hk ht i

theorem rival_error (hk : k = 1) : ((schedule L ω).search 2).event = some (2,1) := by
  apply RetellingSeparation.event_at_release
    ((actual L).nativeSearch (5 / 2) ω () false 2)
    (actual_release Q.releases.2 (by norm_num))
    (by norm_num : (2 : ℝ) ≤ (5 / 2 : ℝ≥0)) 1 (Q.race_two hk).1
  intro j hj _
  fin_cases j
  · exact (Q.race_two hk).2
  · exact False.elim (hj rfl)

theorem release_hit (hk : k = 2) : ((schedule L ω).search 2).event = some (2,0) := by
  apply RetellingSeparation.event_at_release
    ((actual L).nativeSearch (5 / 2) ω () false 2)
    (actual_release Q.releases.2 (by norm_num))
    (by norm_num : (2 : ℝ) ≤ (5 / 2 : ℝ≥0)) 0
      (Q.release_correct hk (by norm_num)).1
  intro j hj hg
  fin_cases j
  · exact False.elim (hj rfl)
  · exact False.elim ((not_le_of_gt (Q.release_correct hk (by norm_num)).2) hg)

theorem practice_records :
    ((actual L).records (5 / 2) ω () false).val.val 0 = (0,Sum.inl 0) ∧
      ((actual L).records (5 / 2) ω () false).val.val 1 = (1,Sum.inl 0) := by
  have h0 : ((actual L).nativeSearch (5 / 2) ω () false 0).event = some (0,0) := Q.first_two.1
  have h1 : ((actual L).nativeSearch (5 / 2) ω () false 1).event = some (1,0) := Q.first_two.2
  simp only [(actual L).native_record_slot,h0,h1,and_self]

theorem control_read : testRead L ω (1 / 2) 1 = some (1 / 2,0) := by
  unfold testRead
  change Option.map _ ((schedule L ω).search 1).event = _
  rw [Q.first_two.2]
  norm_num

theorem later_read : testRead L ω (3 / 2) 2 =
    if k = 0 then none else some (1 / 2,if k = 1 then 1 else 0) := by
  unfold testRead
  change Option.map _ ((schedule L ω).search 2).event = _
  fin_cases k
  · rw [Q.value_timeout rfl]
    norm_num
  · rw [Q.rival_error rfl]
    norm_num
  · rw [Q.release_hit rfl]
    norm_num

theorem relative_release :
    (actual L).nativeRelease (5 / 2) ω () false 1 - (1 / 2) = 1 / 2 ∧
      (actual L).nativeRelease (5 / 2) ω () false 2 - (3 / 2) = 1 / 2 := by
  unfold ObservedContinuation.nativeRelease
  rw [Q.releases.1,Q.releases.2]
  norm_num [actual,complete,A617Judgment.PreparedNative.complete,
    PrimitiveGroup.NativeContinuation.Regulator.observed,primitive]

end Certified
end
end MindFormal.A678PracticeCounters
