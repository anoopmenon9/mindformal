import MindFormal.Example.ChoicePreparations.CycleLate
import MindFormal.Run.NativeRecordSpace

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (m : Fin 3)

theorem native_guard (z : Ω) (t : ℝ) (i : Fin 6) :
    let D := (experiment G hG m).supportHistory z
    D.reads.guards false (D.realPath t) i =
      if i<3 then D.x t i+D.v t i 0 ()-D.v t i 1 ()-3/10 else -1 := by
  intro D
  change (if data.outputs i then mind.reads.output
    (physicalReadState i (D.realPath t))-(data.actionBar:ℝ) else -1)=_
  rw [(reads _).2]
  norm_num only [data, Rat.cast_div, Rat.cast_ofNat, decide_eq_true_eq]
  rfl

variable {z : Ω} (hz : (experiment G hG m).own.data.toPhysicalNoiseData.Good z)
variable (hb : ∀ t ∈ Icc (0:ℝ) (3/10), InBox (((experiment G hG m).supportHistory z).state t))
variable (hn : ∀ t ∈ Icc (0:ℝ) (3/10), ∀ c,
      |((experiment G hG m).supportHistory z).driver t.toNNReal c| < allowance c)

include hb in
theorem value_read_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i : Fin 6) :
    let D := (experiment G hG m).supportHistory z
    |D.v t i 0 ()-D.v t i 1 ()| ≤ 3/1000 := by
  intro D
  have h0 := (hb t ht).2.2.2 i 0 ()
  have h1 := (hb t ht).2.2.2 i 1 ()
  rw [start_arrays.2.2.1,sub_zero] at h0 h1
  change |D.v t i 0 ()| ≤ 3/2000 at h0
  change |D.v t i 1 ()| ≤ 3/2000 at h1
  have h := abs_sub_le (D.v t i 0 ()) 0 (D.v t i 1 ())
  simp only [sub_zero,zero_sub,abs_neg] at h
  linarith

include hz hb hn in
theorem rival_below {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/10)) (i : Fin 6)
    (hi : i≠right m) :
    let D := (experiment G hG m).supportHistory z
    D.reads.guards false (D.realPath t) i < 0 := by
  intro D
  rw [native_guard]
  split_ifs with hout
  · have hv := (abs_le.mp (value_read_bound G hG m hb ht i)).2
    change D.v t i 0 ()-D.v t i 1 () ≤ 3/1000 at hv
    by_cases hil : i=left m
    · subst i
      have hA := (invariant G hG m hz hb hn t ht).1
      have he := D.activity_near_targetConv (left m) (ϖ := 3/10000000) (t1 := 3/10)
        (fun r hr ↦ (hn r hr (.inr (.inl (left m)))).le) t ht
      have hx := (abs_le.mp he).2
      change D.x t (left m)-D.targetConv (left m) t ≤ _ at hx
      change D.targetConv (left m) t ≤ 19/100 at hA
      linarith
    · have ho : i ∉ offered m := by
        fin_cases m <;> simpa [left,right,offered] using And.intro hil hi
      have hx := inactive_activity G hG m hz hb hn ht i ho
      change D.x t i ≤ 6/10000000 at hx
      linarith
  · norm_num

include hz hb hn in
/-- All competitors stay below their native action guards, while the
derived winning activity overcomes the full moving value-bank bill. -/
theorem native_first : ∃ t,
    (experiment G hG m).supportRecord (3/10) false 0 z=(t,Sum.inl (right m)) := by
  let E := experiment G hG m
  let D := E.supportHistory z
  let S := D.native (3/10) false
  obtain ⟨s,hs,hreach⟩ := reaches G hG m hz hb hn
  have ht : s+1/25 ∈ Icc (0:ℝ) (3/10) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hx := winner_activity G hG m hz hb hn hs hreach
  have hv := (abs_le.mp (value_read_bound G hG m hb ht (right m))).1
  have hright : right m<3 := by fin_cases m <;> decide
  have hguard : 0 ≤ D.reads.guards false (D.realPath (s+1/25)) (right m) := by
    rw [native_guard,ite_eq_left hright]
    change 129/400-activityError ≤ D.x (s+1/25) (right m) at hx
    change -(3/1000) ≤ D.v (s+1/25) (right m) 0 ()-D.v (s+1/25) (right m) 1 () at hv
    norm_num [activityError] at hx
    linarith
  obtain ⟨t,j,he,_⟩ := native_qualified_by (S.search 0)
    (show s+1/25 ∈ Icc (S.release 0) (3/10) by rw [S.initial_release]; exact ht)
    (right m) hguard
  have ha := (S.search 0).attained t j he
  rw [S.initial_release] at ha
  have hj : j=right m := by
    by_contra hne
    have hneg := rival_below G hG m hz hb hn ⟨ha.1,ha.2.1⟩ j hne
    exact (not_le_of_gt hneg) ha.2.2
  subst j
  exact ⟨t,(E.support_record_event_iff (3/10) false 0 z t (right m)).mpr he⟩

/-- The label event is read from the original first retained native slot. -/
def wins : Set Ω := {z | ((experiment G hG m).supportRecord (3/10) false 0 z).2=Sum.inl (right m)}

theorem wins_measurable : MeasurableSet (wins G hG m) :=
  measurableSet_eq_fun
    ((experiment G hG m).support_record_measurable (3/10) false 0).snd measurable_const

/-- Every menu has its own complete native probability bound, with one
common admitted completion, loading and start. -/
theorem native_probability : 1-54/100000000 ≤ G.μ.real (wins G hG m) := by
  let := G.probability
  obtain ⟨good,_,hmass,hgood⟩ := box_event G hG m
  apply hmass.trans
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro z hz
  obtain ⟨t,he⟩ := native_first G hG m (hgood z hz).1
    (fun t ht ↦ (hgood z hz).2 t ht |>.1)
    (fun t ht ↦ (hgood z hz).2 t ht |>.2)
  change ((experiment G hG m).supportRecord (3/10) false 0 z).2=Sum.inl (right m)
  rw [he]

end
end MindFormal.ChoicePreparations.Cycle
