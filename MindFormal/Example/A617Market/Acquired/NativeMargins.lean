import MindFormal.Example.A617Market.Acquired.ActualNative
import MindFormal.Example.A617Market.Acquired.Preparation
import MindFormal.Example.ReceiptTiming.MainReference

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MindFormal.ReceiptTiming
attribute [local instance] Classical.decEq Classical.propDecidable

def nativeO (s : MindState Content 2 Unit Unit) (i : Content) : ℝ :=
  mindActivity s i+mindValue s i 0 ()-mindValue s i 1 ()

def approval (s : MindState Content 2 Unit Unit) : ℝ :=
  mindValue s a 0 ()-mindValue s a 1 ()-
    (mindValue s b 0 ()-mindValue s b 1 ())

theorem coordinate_error (s r : MindState Content 2 Unit Unit) (c : Coord) :
    |s c-r c| ≤ ‖s-r‖ := by
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (s-r) c

theorem nativeO_error (s r : MindState Content 2 Unit Unit) (i : Content) :
    |nativeO s i-nativeO r i| ≤ 3*‖s-r‖ := by
  have hx := abs_le.mp (coordinate_error s r (.inr (.inl i)))
  have hp := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (i,0,())))))
  have hn := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (i,1,())))))
  apply abs_le.mpr
  dsimp only [nativeO,mindActivity,mindValue]
  constructor <;> linarith

theorem approval_error (s r : MindState Content 2 Unit Unit) :
    |approval s-approval r| ≤ 4*‖s-r‖ := by
  have ha := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (a,0,())))))
  have hb := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (a,1,())))))
  have hc := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (b,0,())))))
  have hd := abs_le.mp (coordinate_error s r (.inr (.inr (.inl (b,1,())))))
  apply abs_le.mpr
  dsimp only [approval,mindValue]
  constructor <;> linarith

theorem entering_strict_advantage :
    nativeO enteringState a-nativeO enteringState b=7/5 := by
  norm_num [nativeO,enteringState,referenceState,mindActivity,mindValue,a,b]

theorem entering_winner {s : MindState Content 2 Unit Unit}
    (hs : ‖s-enteringState‖ < 1/100) :
    nativeO s b < nativeO s a ∧ 0 ≤ nativeO s a+1 := by
  have ha := abs_le.mp (nativeO_error s enteringState a)
  have hb := abs_le.mp (nativeO_error s enteringState b)
  have hea : nativeO enteringState a=12/5 := by
    norm_num [nativeO,enteringState,referenceState,mindActivity,mindValue,a,b]
  have heb : nativeO enteringState b=1 := by
    norm_num [nativeO,enteringState,referenceState,mindActivity,mindValue,a,b]
  rw [hea] at ha
  rw [heb] at hb
  constructor <;> linarith

theorem held_approval (v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    approval (ReceiptTiming.heldState v t)=v t 0-v t 1-1 := by
  norm_num [approval,ReceiptTiming.heldState,referenceState,mindValue,a,b]

theorem held_O_difference (v : ℝ → Fin 2 → ℝ) (t : ℝ) :
    nativeO (ReceiptTiming.heldState v t) a-nativeO (ReceiptTiming.heldState v t) b=
      2/5+approval (ReceiptTiming.heldState v t) := by
  norm_num [nativeO,approval,ReceiptTiming.heldState,referenceState,mindActivity,mindValue,a,b]
  ring

theorem endpoint_winner (arm : Arm) (v : ℝ → Fin 2 → ℝ)
    (he : v 10 0-v 10 1-1=referenceSteady+(match arm with
      | .lateGood => referenceShift | .lateBad => -referenceShift | .steady => 0))
    {s : MindState Content 2 Unit Unit} (hs : ‖s-ReceiptTiming.heldState v 10‖ < 1/1000) :
    nativeO s b < nativeO s a ∧ 0 ≤ nativeO s a+1 := by
  have ha := abs_le.mp (nativeO_error s (ReceiptTiming.heldState v 10) a)
  have hb := abs_le.mp (nativeO_error s (ReceiptTiming.heldState v 10) b)
  have hOb : nativeO (ReceiptTiming.heldState v 10) b=1 := by
    norm_num [nativeO,ReceiptTiming.heldState,referenceState,mindActivity,mindValue,a,b]
  have hF : -(1/10:ℝ) < approval (ReceiptTiming.heldState v 10) := by
    rw [held_approval,he]
    have hr := reference_bounds
    cases arm <;> dsimp <;> linarith [hr.1,hr.2.2.2.2.2.2.1]
  have hgap := held_O_difference v 10
  rw [hOb] at hb hgap
  constructor <;> linarith

theorem a_read_winner (ε : ℝ) (s : PhysicalState 4 2 Unit Unit)
    (hba : nativeO s.val b < nativeO s.val a) (hqa : 0 ≤ nativeO s.val a+1) :
    0 ≤ (mind ε).reads.guards false s a ∧
    (∀ j,0 ≤ (mind ε).reads.guards false s j →
      (mind ε).reads.scores false s j ≤ (mind ε).reads.scores false s a) ∧
    (∀ j,0 ≤ (mind ε).reads.guards false s j →
      (mind ε).reads.scores false s j=(mind ε).reads.scores false s a → a ≤ j) := by
  have hg (j : Content) : (mind ε).reads.guards false s j=
      if j<2 then nativeO s.val j+1 else -1 := action_guard ε s j
  have hv (j : Content) : (mind ε).reads.scores false s j=nativeO s.val j := action_score ε s j
  refine ⟨by rw [hg]; simpa only [a,show (1:Content)<2 from by decide,ite_true] using hqa,?_,?_⟩
  · intro j hj
    fin_cases j
    · rw [hv,hv]
      change nativeO s.val b ≤ nativeO s.val a
      exact hba.le
    · exact le_rfl
    · norm_num [hg] at hj
    · norm_num [hg] at hj
  · intro j hj he
    fin_cases j
    · rw [hv,hv] at he
      change nativeO s.val b=nativeO s.val a at he
      exact (ne_of_lt hba he).elim
    · exact le_rfl
    · norm_num [hg] at hj
    · norm_num [hg] at hj

end
end MindFormal.A617Market.Acquired
