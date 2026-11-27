import MindFormal.Tools.A641Practice.LessonClock
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Filtration

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice
open scoped unitInterval ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The constant conditional probability of a mark, tested against every
measurable event in the entire past. The filtration may include all actions,
deliveries and innovations. No joint mark distribution is assumed. -/
structure ConditionalMarks (ℱ : Filtration ℕ mΩ) (mark : ℕ → Set Ω) (p : I) : Prop where
  adapted : ∀ n, MeasurableSet[ℱ (n + 1)] (mark n)
  chance : ∀ n S, MeasurableSet[ℱ n] S →
    μ (S ∩ mark n) = ENNReal.ofReal (p : ℝ) * μ S

namespace ConditionalMarks
variable {ℱ : Filtration ℕ mΩ} {mark : ℕ → Set Ω} {p : I}
  (h : ConditionalMarks (μ := μ) ℱ mark p)
include h

omit [IsProbabilityMeasure μ] in
theorem measurable (n : ℕ) : MeasurableSet (mark n) := ℱ.le _ _ (h.adapted n)

theorem mass (n : ℕ) : μ (mark n) = ENNReal.ofReal (p : ℝ) := by
  simpa only [univ_inter, measure_univ, mul_one] using h.chance n univ MeasurableSet.univ

theorem independent : iIndepSet mark μ := by
  apply (iIndepSet_iff_meas_biInter h.measurable).mpr
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert n s hmax ih =>
    have hn : n ∉ s := fun hn ↦ (hmax n hn).false
    have hpast : MeasurableSet[ℱ n] (⋂ j ∈ s, mark j) := by
      apply MeasurableSet.biInter (s.finite_toSet.countable)
      intro j hj
      exact ℱ.mono (by have := hmax j hj; omega) _ (h.adapted j)
    rw [Finset.set_biInter_insert, inter_comm, h.chance n _ hpast, ih,
      Finset.prod_insert hn, h.mass]

/-- The random set of all received-input opportunity marks. -/
def stream (ω : Ω) : Set ℕ := {n | ω ∈ mark n}

omit [IsProbabilityMeasure μ] in
theorem stream_measurable : Measurable (stream (mark := mark)) := by
  apply measurable_pi_iff.mpr
  intro n
  change Measurable (fun ω ↦ ω ∈ mark n)
  apply measurable_to_prop
  simpa only [preimage_singleton_true, ofPred_mem_eq] using h.measurable n

theorem slots : BernoulliSlots (μ := μ) (stream (mark := mark)) p := by
  refine ⟨h.stream_measurable, fun N ↦ ?_⟩
  let X : ℕ → Ω → ℕ := fun n ↦ (mark n).indicator (fun _ ↦ 1)
  let g : ℕ → ℕ → Prop := fun n d ↦ d = 1 ∧ n < N
  have hX (n : ℕ) : HasLaw (X n) (bernoulliMeasure (1 : ℕ) 0 p) μ := by
    have hh := hasLaw_indicator_bernoulliMeasure (P := μ) (1 : ℕ) (h.measurable n).nullMeasurableSet
    have hp : (⟨μ.real (mark n), by simp⟩ : I) = p := by
      apply Subtype.ext
      simp only [measureReal_def, h.mass, ENNReal.toReal_ofReal p.property.1]
    simpa only [hp] using hh
  have hg (n : ℕ) : Measurable (g n) := .of_discrete
  have hcomp (n : ℕ) : HasLaw (g n ∘ X n) (bernoulliMeasure (n < N) False p) μ := by
    have hh := (hasLaw_map (hg n).aemeasurable).comp (hX n)
    simpa only [map_bernoulliMeasure' _ _ (hg n), g, Nat.zero_ne_one,
      false_and, true_and] using hh
  have hi : iIndepFun X μ := h.independent.iIndepFun_indicator
  have hall := (hi.comp g hg).hasLaw_infinitePi hcomp
    (measurable_pi_iff.mpr (fun n ↦ (hg n).comp (measurable_const.indicator (h.measurable n)))).aemeasurable
  have hmap := (hasLaw_map (MeasurableEquiv.setOfPred.measurable.aemeasurable)).comp hall
  change HasLaw (fun ω ↦ {i | g i (X i ω)})
    ((Measure.infinitePi (fun i ↦ bernoulliMeasure (i ∈ Iio N) False p)).map
      (fun P : ℕ → Prop ↦ {i | P i})) μ at hmap
  rw [← setBernoulli_eq_map (Iio N) p] at hmap
  convert hmap using 1
  funext ω
  ext n
  simp only [X, g,
    stream, mem_inter_iff, mem_ofPred_eq, mem_Iio]
  by_cases hm : ω ∈ mark n <;> simp [hm, Set.indicator]

end ConditionalMarks
end
end MindFormal.A695LearningValue
