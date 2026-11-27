import MindFormal.Example.A640Arithmetic.HistoryTrained
import MindFormal.Example.A640Arithmetic.HistoryControlOutcome
import MindFormal.Example.A595Trade.Consequential

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem first_count (i : Fin 8) : RetainedClock.nextIndex (A595Carried.firstRecord i)=1 := by
  apply A595Trade.Exclusion.nextIndex_eq
  · simp [A595Carried.firstRecord,emptyActionSlot]
  · intro j hj
    have hj0 : j=0 := by omega
    simp [A595Carried.firstRecord,hj0]

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

theorem actual_primary (taught : Bool) {z : Ω}
    (hz : (experiment B hB taught).own.data.toPhysicalNoiseData.Good z)
    (C : Corridor ((experiment B hB taught).supportHistory z) taught) :
    let G := (experiment B hB taught).supportHistory z
    G.input (1/2) 6=tiny+(3/2)*tiny^2 ∧
      G.input (1/2) 7=tiny/2+(3/2)*tiny^2 := by
  dsimp only
  let G := (experiment B hB taught).supportHistory z
  have he := C.initial_events horizon false
  rw [actual_return B hB taught hz (by norm_num)]
  rw [A595Carried.past_firstRecord _ 3 he (by norm_num) (by rw [C.pause];norm_num)]
  simp only [returned,TaskPreparations.returned,pulseMark,lastSlot]
  rw [first_count]
  cases taught <;> norm_num [A595Carried.firstRecord,baseline,bonus,plus,minus,checkingCode] <;> ring

def TeachingCertificate (G : PhysicalGlobalData 8 2 Unit Unit) (taught : Bool) : Prop :=
  Corridor G taught ∧
  (∀ i j,|mindRelation (G.state 1) i j-(links i j : ℝ)-teachingSlope taught i j| ≤ 200000000*tiny) ∧
  |mindRelation (G.state 1) 2 1-(if taught then 150 else 20)| ≤ 200000000*tiny ∧
  (∀ t∈Icc (1:ℝ) 111,∀ i j,|mindRelation (G.state t) i j-postLinks taught i j| ≤ 1000*rootTiny) ∧
  (∀ i,|mindActivity (G.state 101) i-preparationActivity i| < 20000*rootTiny) ∧
  G.input (1/2) 6=tiny+(3/2)*tiny^2 ∧ G.input (1/2) 7=tiny/2+(3/2)*tiny^2

def RunCertificate (G : PhysicalGlobalData 8 2 Unit Unit) (taught : Bool) : Prop :=
  TeachingCertificate G taught ∧
  ((G.native horizon false).search 0).event=some (0,3) ∧
  ((G.native horizon true).search 0).event=some (0,3) ∧
  (G.native horizon false).release 1=20 ∧
  (∀ t∈Icc (20:ℝ) 101,∀ i,i=3 ∨ i=4 → G.reads.scores false (G.realPath t) i < 1/1000) ∧
  (∃ t∈Ioc (101:ℝ) 111,
    ((G.native horizon false).search 1).event=some (t,if taught then 4 else 3)) ∧
  (taught=false → ∀ r∈Icc (0:ℝ) 10,
    ControlBox (mindActivity (G.state (101+r))) ∧ mindActivity (G.state (101+r)) 4 < 29/250+1/1000000)

def TeachingClaim : Prop :=
  ∃ good : Set Ω,MeasurableSet good ∧ 1-2*fullFailure 8 ≤ B.μ.real good ∧
    ∀ z∈good,∀ taught,TeachingCertificate ((experiment B hB taught).supportHistory z) taught

def Claim : Prop :=
  2*fullFailure 8 < 1/1000000 ∧
  ∃ good : Set Ω,MeasurableSet good ∧ 1-2*fullFailure 8 ≤ B.μ.real good ∧
    ∀ z∈good,∀ taught,RunCertificate ((experiment B hB taught).supportHistory z) taught

theorem run_certificate (taught : Bool) {z : Ω}
    (hz : (experiment B hB taught).own.data.toPhysicalNoiseData.Good z)
    (hb : ∀ t∈Icc (0:ℝ) 111,∀ c,
      |((experiment B hB taught).supportHistory z).driver t.toNNReal c| ≤ tiny) :
    RunCertificate ((experiment B hB taught).supportHistory z) taught := by
  have C := actual_corridor B hB taught hz hb
  have hteach : TeachingCertificate ((experiment B hB taught).supportHistory z) taught := by
    refine ⟨C,?_,C.acquired_link,fun t ht ↦ C.retained_links ht,C.entering_activity,?_⟩
    · intro i j
      simpa only [mul_one] using C.teaching_links (t:=1) (by norm_num) i j
    · exact actual_primary B hB taught hz C
  refine ⟨hteach,C.initial_events horizon false,C.initial_events horizon true,?_,
    fun t ht ↦ C.prepared_outputs ht,?_,?_⟩
  · have he := ((experiment B hB taught).supportHistory z).native horizon false |>.next_release
      0 0 3 (C.initial_events horizon false)
    simpa only [C.pause,zero_add] using he
  · cases taught
    · exact C.control_first_task
    · exact C.trained_first_task
  · intro he
    subst taught
    exact C.control_enclosure

/-- One measurable intersection pays both complete histories. The two
arms share their declared initial bank; no independence is assumed. -/
theorem finite_comparison : Claim B hB := by
  let := B.probability
  obtain ⟨gl,hlm,hlp,hl⟩ := driver_event B hB false
  obtain ⟨gh,hhm,hhp,hh⟩ := driver_event B hB true
  have hmass : 1-2*fullFailure 8 ≤ B.μ.real (gl∩gh) := by
    have hi := measureReal_union_add_inter (μ:=B.μ) (s:=gl) hhm
    have hu : B.μ.real (gl∪gh) ≤ 1 := by simp
    linarith
  refine ⟨?_,gl∩gh,hlm.inter hhm,hmass,?_⟩
  · have hb := hundred_histories_small (by norm_num : 8≤10)
    have he := fullFailure_le 8
    have hn := errorBudget_nonneg 8
    linarith
  · intro z hz taught
    have hg : (experiment B hB taught).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) 111,∀ c,
          |((experiment B hB taught).supportHistory z).driver t.toNNReal c| < tiny := by
      cases taught
      · exact hl z hz.1
      · exact hh z hz.2
    exact run_certificate B hB taught hg.1 (fun t ht c ↦ (hg.2 t ht c).le)

theorem teaching_comparison : TeachingClaim B hB := by
  obtain ⟨good,hgm,hgp,hg⟩ := (finite_comparison B hB).2
  exact ⟨good,hgm,hgp,fun z hz taught ↦ (hg z hz taught).1⟩

end
end MindFormal.A640Arithmetic.History
