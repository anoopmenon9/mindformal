import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeRecallWindows
set_option linter.style.header false

namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit MatchedSaving
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
  {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}

/-- Source reference/error tests for either native clock. The errors cover
all enclosed states in every mode, so pulse-duration and returned-input
changes cannot escape the next phase's coefficient bills. -/
structure RecallReference (C : RecallInputs L) (ω : Ω) (clock : Bool)
    (slot : ℕ) (label : Fin N) where
  phase : ℝ
  lower : ℝ
  upper : ℝ
  guardError : ℝ
  scoreError : ℝ
  guard : ℝ → Fin N → ℝ
  score : ℝ → Fin N → ℝ
  phase_nonneg : 0 ≤ phase
  phase_lower : phase ≤ lower
  ordered : lower ≤ upper
  within : upper ≤ H
  release : phase ≤ ((E.supportHistory ω).native H clock).release slot ∧
    ((E.supportHistory ω).native H clock).release slot ≤ upper
  guard_bound : ∀ t ∈ Icc phase upper, ∀ s : PhysicalState N n T Λ,
    C.Enclosed ω t s → ∀ j, |E.mind.reads.guards clock s j - guard t j| ≤ guardError
  score_bound : ∀ t ∈ Icc lower upper, ∀ s : PhysicalState N n T Λ,
    C.Enclosed ω t s → ∀ j, |E.mind.reads.scores clock s j - score t j| ≤ scoreError
  before : ∀ t ∈ Ico phase lower, ∀ j, guard t j < - guardError
  qualification : guardError ≤ guard upper label
  dominance : ∀ t ∈ Icc lower upper, ∀ j, j ≠ label → - guardError ≤ guard t j →
    guardError ≤ guard t label ∧ score t j + 2 * scoreError < score t label

def RecallReference.window {C : RecallInputs L} {ω : Ω} {clock : Bool}
    {slot : ℕ} {label : Fin N} (R : RecallReference C ω clock slot label) :
    RecallWindow C ω clock slot label where
  phase := R.phase
  lower := R.lower
  upper := R.upper
  phase_nonneg := R.phase_nonneg
  phase_lower := R.phase_lower
  ordered := R.ordered
  within := R.within
  release := R.release
  before := by
    intro t ht s hs j
    have he := (abs_le.mp (R.guard_bound t
      ⟨ht.1,ht.2.le.trans R.ordered⟩ s hs j)).2
    linarith [R.before t ht j]
  qualification := by
    intro s hs
    have he := (abs_le.mp (R.guard_bound R.upper
      ⟨R.phase_lower.trans R.ordered,le_rfl⟩ s hs label)).1
    linarith [R.qualification]
  dominance := by
    intro t ht s hs j hj hq
    have hgj := abs_le.mp (R.guard_bound t ⟨R.phase_lower.trans ht.1,ht.2⟩ s hs j)
    have hgw := abs_le.mp (R.guard_bound t ⟨R.phase_lower.trans ht.1,ht.2⟩ s hs label)
    have hjref : - R.guardError ≤ R.guard t j := by linarith [hgj.2]
    have hd := R.dominance t ht j hj hjref
    have hsj := abs_le.mp (R.score_bound t ht s hs j)
    have hsw := abs_le.mp (R.score_bound t ht s hs label)
    constructor
    · linarith [hd.1,hgw.1]
    · linarith [hd.2,hsj.2,hsw.1]

end
end MindFormal.ValueRetention
