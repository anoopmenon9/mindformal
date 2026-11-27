import MindFormal.Example.A617Market.Prepared.Margins
import MindFormal.Example.A617Market.Acquired.ActualNative

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem a_read_winner (ε : ℝ) (s : PhysicalState 4 2 Unit Unit)
    (hba : Acquired.nativeO s.val b < Acquired.nativeO s.val a)
    (hqa : 0 ≤ Acquired.nativeO s.val a-1/2) :
    0 ≤ (mind ε).reads.guards false s a ∧
    (∀ j,0 ≤ (mind ε).reads.guards false s j →
      (mind ε).reads.scores false s j ≤ (mind ε).reads.scores false s a) ∧
    (∀ j,0 ≤ (mind ε).reads.guards false s j →
      (mind ε).reads.scores false s j=(mind ε).reads.scores false s a → a ≤ j) := by
  have hg (j : Content) := action_guard ε s j
  have hv (j : Content) := action_score ε s j
  refine ⟨by rw [hg]; simpa only [a,show (1:Content)<2 from by decide,ite_true] using hqa,?_,?_⟩
  · intro j hj
    fin_cases j
    · rw [hv,hv]
      exact hba.le
    · exact le_rfl
    · norm_num [hg] at hj
    · norm_num [hg] at hj
  · intro j hj he
    fin_cases j
    · rw [hv,hv] at he
      exact (ne_of_lt hba he).elim
    · exact le_rfl
    · norm_num [hg] at hj
    · norm_num [hg] at hj

variable {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {hε : 0 < ε}
  {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}

theorem ControlTube.retention_margin (T : ControlTube hε 0 G hG ω)
    (hε1 : ε ≤ 1/1000000000000) :
    Acquired.nativeO (controlState hε 0 G hG ω 10) b <
      Acquired.nativeO (controlState hε 0 G hG ω 10) a ∧
    0 ≤ Acquired.nativeO (controlState hε 0 G hG ω 10) a-1/2 := by
  have hf := T.prepared_approval hε1
  have hxa := abs_le.mp (T.activity (t:=10) (by norm_num) a)
  have hxb := abs_le.mp (T.activity (t:=10) (by norm_num) b)
  have hb := abs_le.mp (T.score_bound b)
  have href : Acquired.nativeO (reference (controlReward 0) 10) b=1 := by
    norm_num [Acquired.nativeO,reference,ReceiptTiming.heldState,referenceState,
      mindActivity,mindValue,a,b]
  rw [href] at hb
  simp only [referencePresence,ite_true,show b≠a from by decide,ite_false] at hxa hxb
  have hid : Acquired.nativeO (controlState hε 0 G hG ω 10) a-
      Acquired.nativeO (controlState hε 0 G hG ω 10) b=
    Acquired.approval (controlState hε 0 G hG ω 10)+
      mindActivity (controlState hε 0 G hG ω 10) a-
      mindActivity (controlState hε 0 G hG ω 10) b := by
    dsimp only [Acquired.nativeO,Acquired.approval]
    ring
  have he := prepared_error_small hε1
  have hp : presenceError ε noiseRadius < 1/1000 := by
    dsimp only [presenceError,noiseRadius]
    linarith
  constructor <;> linarith

theorem ControlTube.retention (T : ControlTube hε 0 G hG ω)
    (hε1 : ε ≤ 1/1000000000000) :
    ((actualFinite hε (controlReward_bounds 0).1
      ((controlReward_bounds 0).2.trans (by norm_num : (4/5:ℝ) ≤ 1)) G hG ω).coupledHistory
        false).val.val 1=(10,Sum.inl a) := by
  let E := controlExperiment hε 0 G hG
  let D := E.supportHistory ω
  let S := D.native 11 false
  have hfirst : (S.search 0).event=some (0,a) :=
    first_a hε (controlReward_bounds 0).1
      ((controlReward_bounds 0).2.trans (by norm_num : (4/5:ℝ) ≤ 1)) G hG ω
  have hr : S.release 1=10 := by
    simpa only [zero_add,show D.pause false=10 from rfl] using S.next_release 0 0 a hfirst
  have hw := a_read_winner ε (D.realPath 10)
    (T.retention_margin hε1).1 (T.retention_margin hε1).2
  have hreads : D.reads=(mind ε).reads := rfl
  have he := qualified_release_priority (S.search 1) (by rw [hr]; norm_num) a
    (by simpa only [hr,hreads] using hw.1)
    (by simpa only [hr,hreads] using hw.2.1)
    (by simpa only [hr,hreads] using hw.2.2)
  have he' : (S.search 1).event=some (10,a) := by simpa only [hr] using he
  apply (E.support_record_event_iff (11:ℝ≥0) false 1 ω 10 a).mpr
  simpa only [NNReal.coe_ofNat] using he'

theorem ControlTube.retention_received (T : ControlTube hε 0 G hG ω)
    (hε1 : ε ≤ 1/1000000000000) {t : ℝ} (ht : 10 < t) :
    actualInput ε (controlReward 0) (Acquired.inputPast
      ((actualFinite hε (controlReward_bounds 0).1
        ((controlReward_bounds 0).2.trans (by norm_num : (4/5:ℝ) ≤ 1)) G hG ω).coupledHistory
          false).val t) 2=ε/2 := by
  have hp := Acquired.past_window_label (by linarith : 0 ≤ t) ht (T.retention hε1)
  simp only [actualInput,ite_true,deliveredReward,Acquired.inputPast,
    max_eq_left (by linarith : 0 ≤ t),not_le.mpr ht,ite_false] at hp ⊢
  rw [ite_eq_left hp]
  ring

theorem ControlTube.focus_prefix {c : Control} (T : ControlTube hε c G hG ω)
    (hε1 : ε ≤ 1/1000000000000) :
    ∀ k ≤ 10,
      (((controlExperiment hε c G hG).supportHistory ω).native 11 true).release k=k ∧
      ((((controlExperiment hε c G hG).supportHistory ω).native 11 true).search k).event=
        some ((k:ℝ),a) := by
  let D := (controlExperiment hε c G hG).supportHistory ω
  let S := D.native 11 true
  have hp : presenceError ε noiseRadius < 1/1000 := by
    dsimp only [presenceError,noiseRadius]
    linarith
  have hguard (t : ℝ) (ht : t ∈ Icc 0 (10:ℝ)) :
      0 ≤ D.reads.guards true (D.realPath t) a ∧
      ∀ j,j≠a → D.reads.guards true (D.realPath t) j < 0 := by
    have hg (j : Content) : D.reads.guards true (D.realPath t) j=
        min (mindActivity (D.state t) j-1/5) (mindActivity (D.state t) j-3/10) :=
      Acquired.focus_guard ε (D.realPath t) j
    constructor
    · have hh := abs_le.mp (T.activity ht a)
      change -presenceError ε noiseRadius ≤ mindActivity (D.state t) a-referencePresence a ∧
        mindActivity (D.state t) a-referencePresence a ≤ presenceError ε noiseRadius at hh
      norm_num only [referencePresence,ite_true] at hh
      rw [hg,le_min_iff]
      constructor <;> linarith
    · intro j hj
      have hh := abs_le.mp (T.activity ht j)
      change -presenceError ε noiseRadius ≤ mindActivity (D.state t) j-referencePresence j ∧
        mindActivity (D.state t) j-referencePresence j ≤ presenceError ε noiseRadius at hh
      rw [referencePresence,ite_eq_right hj] at hh
      rw [hg]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have pick (k : ℕ) (hk : k ≤ 10) (hr : S.release k=k) :
      (S.search k).event=some ((k:ℝ),a) := by
    have hkt : (k:ℝ) ∈ Icc 0 (10:ℝ) := ⟨by positivity,by exact_mod_cast hk⟩
    have hg := hguard k hkt
    have he := qualified_release_priority (S.search k) (by rw [hr]; exact hkt.2.trans (by norm_num))
      a (by rw [hr]; exact hg.1)
      (by
        intro j hj
        rw [hr] at hj ⊢
        by_cases hja : j=a
        · rw [hja]
        · exact False.elim ((not_lt_of_ge hj) (hg.2 j hja)))
      (by
        intro j hj _
        rw [hr] at hj
        by_cases hja : j=a
        · exact le_of_eq hja.symm
        · exact False.elim ((not_lt_of_ge hj) (hg.2 j hja)))
    simpa only [hr] using he
  intro k
  change k ≤ 10 → S.release k=(k:ℝ) ∧ (S.search k).event=some ((k:ℝ),a)
  induction k with
  | zero =>
      intro hk
      have hr : S.release 0=(0:ℕ) := by simpa using S.initial_release
      exact ⟨hr,pick 0 hk hr⟩
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hr : S.release (k+1)=((k+1:ℕ):ℝ) := by
        have hh := S.next_release k k a hprev.2
        have hpause : D.pause true=1 := by
          change (mind ε).pause true=1
          norm_num [mind,ReceiptTiming.mind,RationalMind.toInstance,ReceiptTiming.data]
        simpa only [hpause,Nat.cast_add,Nat.cast_one] using hh
      exact ⟨hr,pick (k+1) hk hr⟩

end
end MindFormal.A617Market.Prepared
