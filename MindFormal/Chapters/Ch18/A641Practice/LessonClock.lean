import MindFormal.Tools.A641Practice.LessonClock
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- AS6.11 derives the count tail and expected slot count from the full
independent Bernoulli finite-pattern sampling premise. The hit counts only
usable complete lessons; the separate dose/retention/gate certificate still
has to cover a chosen finite horizon. Slot duration and preparation/read
cost are then applied in their own time units. -/
@[clause "23.9" 13]
theorem result_23_9_13_L646 {X : Ω → Set ℕ} {p : I}
    (sampling : BernoulliSlots (μ:=μ) X p) (hp : 0<(p:ℝ)) (m : ℕ)
    (duration preparation readTime : ℝ)
    (hd : 0≤duration) (hprep : 0≤preparation) (hread : 0≤readTime) :
    (∀ N,μ.real {ω | lessonCount X N ω<m}=
      ∑ d∈(Finset.range m).filter (fun d ↦ d≤N),
        (N.choose d:ℝ)*(p:ℝ)^d*(1-(p:ℝ))^(N-d)) ∧
    (∫⁻ ω,BernoulliSlots.waitingSlots (X:=X) m ω ∂μ)=ENNReal.ofReal ((m:ℝ)/(p:ℝ)) ∧
    (∫⁻ ω,ENNReal.ofReal duration*BernoulliSlots.waitingSlots (X:=X) m ω+
      ENNReal.ofReal preparation+ENNReal.ofReal readTime ∂μ)=
      ENNReal.ofReal (duration*((m:ℝ)/(p:ℝ))+preparation+readTime) := by
  refine ⟨?_,sampling.expected_waitingSlots hp m,
    sampling.expected_calendar hp m hd hprep hread⟩
  intro N
  rw [sampling.count_tail m N]
  unfold lessonTail slotMass
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd hnot
  have hn : N<d := by simpa only [Finset.mem_filter,hd,true_and,not_le] using hnot
  simp [Nat.choose_eq_zero_of_lt hn]

end
end MindFormal.A641Practice
