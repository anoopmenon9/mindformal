import MindFormal.Example.A617Judgment.SequentialFeature
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} {ω : Ω}

namespace PathCertificate
section General
variable {different boost : Bool} {r : Native different boost hB} {L : r.Regulator}
  (C : PathCertificate L ω)

theorem native_score (c : Bool) (i : Fin 5) {t : ℝ}
    (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    (actual L).nativeScore (11 / 5) ω () c t i =
      mindActivity (C.path.state t) i +
        if c then 0 else mindValue (C.path.state t) i 0 () := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
  have hn := ((C.box ht).1 i).1
  rw [C.realization.state] at hn ⊢
  cases c <;>
    norm_num [complete,PreparedNative.complete,actual,
      PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
      mind,RationalMind.toInstance,data,FiveContent.data,PhysicalNativeReads.scores,
      physicalReadState,linearRead_apply,RationalMind.readMap,mindActivity,mindValue,
      physicalRetract,retractPath,processPath] at hn ⊢
  all_goals exact hn

theorem native_guard (c : Bool) (i : Fin 5) {t : ℝ}
    (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    (actual L).nativeGuard (11 / 5) ω () c t i =
      if c then mindActivity (C.path.state t) i - 1 / 10
      else if i = 0 ∨ i = 1 then (actual L).nativeScore (11 / 5) ω () false t i else -1 := by
  have hn := ((C.box ht).1 i).1
  unfold ObservedContinuation.nativeGuard ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem _ _ ht]
  rw [C.realization.state] at hn ⊢
  cases c <;>
    norm_num [complete,PreparedNative.complete,actual,
      PrimitiveGroup.NativeContinuation.Regulator.observed,primitive,
      mind,RationalMind.toInstance,data,FiveContent.data,PhysicalNativeReads.guards,
      PhysicalNativeReads.scores,physicalReadState,linearRead_apply,RationalMind.readMap,
      mindActivity,mindValue,physicalRetract,retractPath,processPath] at hn ⊢
  all_goals exact hn

theorem initial_release (c : Bool) :
    (actual L).nativeRelease (11 / 5) ω () c 0 = if c then 0 else 11 / 5 := by
  rw [ObservedContinuation.nativeRelease,
    ((actual L).nativeSchedule (11 / 5) ω () c).initial_release]
  cases c <;> norm_num [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive]

theorem release_event (c : Bool) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ))
    (hr : (actual L).nativeRelease (11 / 5) ω () c k = t) (i : Fin 5)
    (hg : 0 ≤ (actual L).nativeGuard (11 / 5) ω () c t i)
    (hw : ∀ j, 0 ≤ (actual L).nativeGuard (11 / 5) ω () c t j → j ≠ i →
      (actual L).nativeScore (11 / 5) ω () c t j <
        (actual L).nativeScore (11 / 5) ω () c t i) :
    ((actual L).nativeSearch (11 / 5) ω () c k).event = some (t,i) := by
  rw [← hr]
  apply (native_release_iff _ (by rw [hr]; exact ht.2) i).mpr
  refine ⟨?_,?_,?_⟩
  · rw [hr]; exact hg
  · intro j hj
    rw [hr] at hj ⊢
    by_cases hj' : j = i
    · rw [hj']
    · exact (hw j hj hj').le
  · intro j hj hs
    rw [hr] at hj hs
    by_cases hj' : j = i
    · rw [hj']
    · exact False.elim ((ne_of_lt (hw j hj hj')) hs)

theorem answer (i j : Fin 5) (hij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0)
    (hm : 1 / 1000000 < mindActivity (C.path.state (11 / 5)) i -
      mindActivity (C.path.state (11 / 5)) j) :
    ((actual L).records (11 / 5) ω () false).val.val 0 = ((11 / 5 : ℝ),Sum.inl i) := by
  have ht : (11 / 5 : ℝ) ∈ Icc 0 (11 / 5 : ℝ) := by norm_num
  have hi : i = 0 ∨ i = 1 := by rcases hij with h | h <;> simp [h.1]
  have hx := C.output_activity i hi
  have hv := (C.banks ht).2
  have hscore : 0 < (actual L).nativeScore (11 / 5) ω () false (11 / 5) i := by
    rw [C.native_score false i ht]
    simp only [Bool.false_eq_true,ite_false]
    linarith [(abs_le.mp (hv i 0)).1]
  have hg : 0 ≤ (actual L).nativeGuard (11 / 5) ω () false (11 / 5) i := by
    rw [C.native_guard false i ht]
    simpa only [Bool.false_eq_true,ite_false,ite_eq_left hi] using hscore.le
  have he := release_event false 0 ht (by simpa using initial_release (L:=L) (ω:=ω) false) i hg (by
    intro a ha hne
    have ha01 : a = 0 ∨ a = 1 := by
      by_contra hn
      rw [C.native_guard false a ht] at ha
      simp only [Bool.false_eq_true,ite_false,ite_eq_right hn] at ha
      linarith
    have hae : a = j := by rcases hij with h | h <;> rcases ha01 with h' | h' <;> simp_all
    subst a
    rw [C.native_score false j ht,C.native_score false i ht]
    simp only [Bool.false_eq_true,ite_false]
    linarith [(abs_le.mp (hv i 0)).1,(abs_le.mp (hv j 0)).2])
  rw [(actual L).native_record_slot,he]
end General

section Different
variable {r : Native true false hB} {L : r.Regulator} (C : PathCertificate L ω)

include C in
theorem different_answer :
    ((actual L).records (11 / 5) ω () false).val.val 0 = ((11 / 5 : ℝ),Sum.inl 0) :=
  answer C 0 1 (Or.inl ⟨rfl,rfl⟩) (by linarith [C.different_margin])
end Different

section Same
variable {r : Native false false hB} {L : r.Regulator} (C : PathCertificate L ω)

include C in
theorem same_answer :
    ((actual L).records (11 / 5) ω () false).val.val 0 = ((11 / 5 : ℝ),Sum.inl 1) :=
  answer C 1 0 (Or.inr ⟨rfl,rfl⟩) C.same_margin
end Same

section Boosted
variable {r : Native true true hB} {L : r.Regulator} (C : PathCertificate L ω)

include C in
theorem boosted_answer :
    ((actual L).records (11 / 5) ω () false).val.val 0 = ((11 / 5 : ℝ),Sum.inl 1) :=
  answer C 1 0 (Or.inr ⟨rfl,rfl⟩) C.boosted_margin
end Boosted
end PathCertificate

end
end MindFormal.A617Judgment.Sequential
