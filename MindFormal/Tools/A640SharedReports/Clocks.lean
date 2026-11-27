import MindFormal.Tools.A640SharedReports.Lessons
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- Each hop's actual release, protected first hit and positive latency
is bounded in its declared concurrent schedule. Queued-resource costs
belong in eligibility; merely naming a cyclic graph gives no such premise. -/
theorem path_clock {length:ℕ} (arrival cost:ℕ→ℝ) {base:ℝ}
    (start:arrival 0 ≤ base)
    (step:∀ k<length,arrival (k+1) ≤ arrival k+cost k) :
    arrival length ≤ base+∑ k∈Finset.range length,cost k := by
  have hh:∀ n,n ≤ length → arrival n ≤ base+∑ k∈Finset.range n,cost k:=by
    intro n
    induction n with
    | zero => simpa using start
    | succ n ih =>
      intro hn
      have hprev:=ih (by omega)
      have hstep:=step n (by omega)
      rw [Finset.sum_range_succ]
      linarith
  exact hh length le_rfl

/-- Verified parallel lessons and finite transport paths close a candidate
retention horizon. Serial exposure has its separately displayed sum. -/
theorem share_clock {I P:Type*} [Fintype I] [Nonempty I] [Fintype P] [Nonempty P]
    (train:I→ℝ) (length:P→ℕ) (arrival:P→ℕ→ℝ)
    (eligible hit lag:P→ℕ→ℝ) (prep read Hmax:ℝ)
    (start:∀ p,arrival p 0 ≤ prep+Finset.univ.sup' Finset.univ_nonempty train)
    (step:∀ p,∀ k<length p,arrival p (k+1) ≤
      arrival p k+eligible p k+hit p k+lag p k)
    (fits:prep+Finset.univ.sup' Finset.univ_nonempty train+
      Finset.univ.sup' Finset.univ_nonempty
        (fun p ↦ ∑ k∈Finset.range (length p),(eligible p k+hit p k+lag p k))+read ≤ Hmax) :
    Finset.univ.sup' Finset.univ_nonempty (fun p ↦ arrival p (length p))+read ≤
      prep+Finset.univ.sup' Finset.univ_nonempty train+
        Finset.univ.sup' Finset.univ_nonempty
          (fun p ↦ ∑ k∈Finset.range (length p),(eligible p k+hit p k+lag p k))+read ∧
    Finset.univ.sup' Finset.univ_nonempty (fun p ↦ arrival p (length p))+read ≤ Hmax ∧
    ((∀ i,0 ≤ train i) → Finset.univ.sup' Finset.univ_nonempty train ≤ ∑ i,train i) := by
  have hp (p:P):arrival p (length p) ≤ prep+Finset.univ.sup' Finset.univ_nonempty train+
      Finset.univ.sup' Finset.univ_nonempty
        (fun p ↦ ∑ k∈Finset.range (length p),(eligible p k+hit p k+lag p k)):=by
    have hh:=path_clock (arrival p) (fun k ↦ eligible p k+hit p k+lag p k)
      (start p) (fun k hk ↦ by linarith [step p k hk])
    have hmax:=Finset.le_sup'
      (fun p ↦ ∑ k∈Finset.range (length p),(eligible p k+hit p k+lag p k))
      (Finset.mem_univ p)
    linarith
  have hs:=Finset.sup'_le Finset.univ_nonempty (fun p ↦ arrival p (length p))
    (fun p (_:p∈Finset.univ) ↦ hp p)
  have htime:=add_le_add hs (le_refl read)
  refine ⟨htime,htime.trans fits,?_⟩
  intro hn
  apply Finset.sup'_le _ train
  intro i hi
  exact Finset.single_le_sum (fun j _ ↦ hn j) hi

/-- The actual required native failure events are combined without an
independence hypothesis. Every teacher, train, message and read charge is
included once; the classification of their causes is only accounting. -/
theorem teaching_failure_bill {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (teacher:Set Ω)
    (train message read:I→Set Ω) (εteacher:ℝ) (εtrain εmessage εread:I→ℝ)
    (ht:μ.real teacher ≤ εteacher)
    (htrain:∀ i,μ.real (train i) ≤ εtrain i)
    (hm:∀ i,μ.real (message i) ≤ εmessage i)
    (hr:∀ i,μ.real (read i) ≤ εread i) :
    μ.real (teacher ∪ ⋃ i,train i∪message i∪read i) ≤
      εteacher+∑ i,(εtrain i+εmessage i+εread i) := by
  apply common_failure_bound μ teacher (fun i:I ↦ train i∪message i∪read i)
    εteacher (fun i ↦ εtrain i+εmessage i+εread i) ht
  intro i
  exact (measureReal_union_le _ _).trans (by
    have hh:μ.real (train i∪message i) ≤ εtrain i+εmessage i:=
      (measureReal_union_le _ _).trans (add_le_add (htrain i) (hm i))
    linarith [hr i])

end
end MindFormal.A640SharedReports
