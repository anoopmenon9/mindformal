import MindFormal.Chapters.Ch02.ContinuingPressMean
import MindFormal.Run.ComparisonRace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {E : StateExperiment Ω N n T Λ J} {Ht : ℝ≥0} {B : OwnBox E Ht}
  {C : LoadComparison B}

/-- (16.4), without substituting an identified trained value as a premise. -/
def companionError (B : OwnBox E Ht) (H e0 dv Lv : ℝ) : ℝ :=
  (e0+B.ϖv+H*dv)*Real.exp (Lv*H)

/-- The light route's explicit aversive read, and the already available
full-bank comparison for the baseline and every rival. -/
def trainedPressScore (R : OutputComparison C) (press : Fin N) (av trained : ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  if i=press then C.reference i t-av*trained else R.score t i

def trainedPressError (R : OutputComparison C) (press : Fin N) (av Ev H : ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  if i=press then C.activityError i t+av*(Ev+B.Kv*(t-H)+2*B.ϖv) else R.error t i

def trainedPressLower (R : OutputComparison C) (press : Fin N) (av trained Ev H : ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  if E.mind.reads.outputs i then
    trainedPressScore R press av trained t i-trainedPressError R press av Ev H t i-
      E.mind.reads.actionBar else -1

def trainedPressUpper (R : OutputComparison C) (press : Fin N) (av trained Ev H : ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  if E.mind.reads.outputs i then
    trainedPressScore R press av trained t i+trainedPressError R press av Ev H t i-
      E.mind.reads.actionBar else -1

/-- The score certificate is derived from the primitive local read identity,
the already proved activity comparison and the continuing value estimate. -/
theorem trained_press_guard_enclosure (R : OutputComparison C) (press : Fin N)
    (b : Fin n) (a : T) {av trained Ev H t : ℝ} (hav : 0 ≤ av)
    (hread : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      E.mind.reads.output (physicalReadState press s)=
        mindActivity s.val press-av*mindValue s.val press b a)
    {ω : Ω} (hstream : ω ∈ B.stream) (ht : t ∈ Icc (0 : ℝ) Ht)
    (hbox : InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
      ((E.supportHistory ω).state t))
    (hx : ∀ i, |(E.supportHistory ω).x t i-C.reference i t| ≤ C.activityError i t)
    (hv : |mindValue ((E.supportHistory ω).state t) press b a-trained| ≤
      Ev+B.Kv*(t-H)+2*B.ϖv) (i : Fin N) :
    trainedPressLower R press av trained Ev H t i ≤
      (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i ∧
    (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i ≤
      trainedPressUpper R press av trained Ev H t i := by
  have hs : |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-
      trainedPressScore R press av trained t i| ≤ trainedPressError R press av Ev H t i := by
    by_cases hi : i=press
    · subst i
      simp only [trainedPressScore,trainedPressError]
      change |E.mind.reads.output (physicalReadState press ((E.supportHistory ω).realPath t))-
        (C.reference press t-av*trained)| ≤ _
      rw [hread _ (B.start_mem ω hstream) _ hbox]
      have halg : mindActivity ((E.supportHistory ω).realPath t).val press-
          av*mindValue ((E.supportHistory ω).realPath t).val press b a-
          (C.reference press t-av*trained) =
        ((E.supportHistory ω).x t press-C.reference press t)-
          av*(mindValue ((E.supportHistory ω).state t) press b a-trained) := by
        change (E.supportHistory ω).x t press-
          av*mindValue ((E.supportHistory ω).state t) press b a-
          (C.reference press t-av*trained) = _
        ring
      rw [halg]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg hav]
      exact add_le_add (hx press) (mul_le_mul_of_nonneg_left hv hav)
    · simpa only [trainedPressScore,trainedPressError,ite_eq_right hi,OutputComparison.error] using
        R.path_score hstream ht hbox i (hx i)
  change |(E.supportHistory ω).reads.output (physicalReadState i
    ((E.supportHistory ω).realPath t))-trainedPressScore R press av trained t i| ≤ _ at hs
  change (if E.mind.reads.outputs i then _ else -1) ≤
    (if E.mind.reads.outputs i then _ else -1) ∧
    (if E.mind.reads.outputs i then _ else -1) ≤
      (if E.mind.reads.outputs i then _ else -1)
  split_ifs
  · change _ ≤ (E.supportHistory ω).reads.output
      (physicalReadState i ((E.supportHistory ω).realPath t))-E.mind.reads.actionBar ∧
      (E.supportHistory ω).reads.output (physicalReadState i
        ((E.supportHistory ω).realPath t))-E.mind.reads.actionBar ≤ _
    exact ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2]⟩
  · exact ⟨le_rfl,le_rfl⟩

end
end MindFormal
