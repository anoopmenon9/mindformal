import MindTag
import MindFormal.Tools.A640SharedReports.Clocks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- KM1.17. P: the actually completed, disjoint full lesson intervals in
one verified candidate retention horizon. H: nonnegative integrable total
teaching damping, positive lesson floor and duration, complete intervals
contained in that horizon. Steps: none. C: the displayed ceiling count
supplies the required finite acquisition dose; off-interval losses and
eligibility must be included in the separate complete row/slot checks. -/
@[clause "19.28" 48]
theorem result_19_28_48_L642 {H dose omega duration:ℝ}
    (mu:ℝ→ℝ) (ho:0<omega) (hd:0<duration)
    (left right:Fin ⌈dose/(omega*duration)⌉₊→ℝ) (hH:0 ≤ H)
    (hm:IntervalIntegrable mu volume 0 H) (hm0:∀ s∈Icc (0:ℝ) H,0 ≤ mu s)
    (bounds:∀ i,0 ≤ left i ∧ left i ≤ right i ∧ right i ≤ H)
    (disjoint:Pairwise (fun i j ↦ Disjoint (Ioc (left i) (right i)) (Ioc (left j) (right j))))
    (length:∀ i,duration ≤ right i-left i)
    (floor:∀ i,∀ s∈Icc (left i) (right i),omega ≤ mu s) :
    dose ≤ ∫ s in (0:ℝ)..H,mu s :=
  completed_lesson_threshold mu ho hd left right hH hm hm0 bounds disjoint length floor

/-- KM1.17. P: actual completed path timestamps in a verified concurrent code schedule. H: each full lesson slot, release/hit/latency budget and candidate horizon closes, with all relay retention and resource conflicts already verified by their own native margins. Steps: none. C: the exact maximum of parallel training times plus the maximum required path sum and read time bounds shared use within Hmax; serial training uses the sum. A finite path schedule is required, not supplied by recirculation. -/
@[clause "19.28" 49]
theorem result_19_28_49_L642 {I P:Type*} [Fintype I] [Nonempty I] [Fintype P] [Nonempty P]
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
    ((∀ i,0 ≤ train i) → Finset.univ.sup' Finset.univ_nonempty train ≤ ∑ i,train i) :=
  share_clock train length arrival eligible hit lag prep read Hmax start step fits

/-- KM1.17. P: the actual finite teacher/acquisition/message/read failure events on the complete native history probability space. H: their stated complete certificate bills. Steps: none. C: the total teaching and query failure is bounded by the displayed sum, without independence. No successful acquired bank or query event is assumed to construct the pair or fan-out examples. -/
@[clause "19.28" 50]
theorem result_19_28_50_L642 {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (teacher:Set Ω)
    (train message read:I→Set Ω) (εteacher:ℝ) (εtrain εmessage εread:I→ℝ)
    (ht:μ.real teacher ≤ εteacher)
    (htrain:∀ i,μ.real (train i) ≤ εtrain i)
    (hm:∀ i,μ.real (message i) ≤ εmessage i)
    (hr:∀ i,μ.real (read i) ≤ εread i) :
    μ.real (teacher ∪ ⋃ i,train i∪message i∪read i) ≤
      εteacher+∑ i,(εtrain i+εmessage i+εread i) :=
  teaching_failure_bill μ teacher train message read εteacher εtrain εmessage εread ht htrain hm hr

end
end MindFormal.A640SharedReports
