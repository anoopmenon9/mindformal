import MindFormal.Example.ReasoningPreparations.FiniteProbability
import MindFormal.Equations.ReportIllustrations
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Concepts.GradedOddness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A prespecified bounded rating of the original retained symbol. Its
deferral code is explicit in `code`; all choices in [1,7] obey the same bill. -/
def ratingRead (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (code : Fin N ⊕ Unit → ℝ) (ω : Ω) : ℝ := code (E.supportRecord H false 0 ω).2

theorem rating_mean_error (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (code : Fin N ⊕ Unit → ℝ) (range : ∀ o, code o ∈ Icc (1:ℝ) 7)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : Set Ω) (hm : MeasurableSet good) (ε : ℝ)
    (hp : 1-ε≤μ.real good) (winner : Fin N)
    (records : ∀ ω ∈ good, (E.supportRecord H false 0 ω).2=Sum.inl winner) :
    |(∫ ω,ratingRead E H code ω ∂μ)-code (Sum.inl winner)|≤6*ε := by
  let r := code (Sum.inl winner)
  let actual := ratingRead E H code
  have ha : Measurable actual := (measurable_of_finite code).comp
    (E.support_record_measurable H false 0).snd
  have hrange (ω : Ω) : actual ω ∈ Icc (1:ℝ) 7 := range _
  have hi : Integrable actual μ := (integrable_const (7:ℝ)).mono' ha.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(hrange ω).1])]
      exact (hrange ω).2)
  have hfail : μ.real goodᶜ≤ε := by
    have h := probReal_add_probReal_compl (μ:=μ) hm
    linarith
  have agree (ω : Ω) (hω : ω ∈ good) : actual ω=r := by
    change code (E.supportRecord H false 0 ω).2=code (Sum.inl winner)
    rw [records ω hω]
  have hr : r ∈ Icc (1:ℝ) 7 := range _
  have low := bounded_read_gap μ good hm (fun ω ↦ actual ω-r)
    (hi.sub (integrable_const r)) (gap:=0) le_rfl (by norm_num : (0:ℝ)≤6) hfail
    (fun ω hω ↦ by rw [agree ω hω]; simp)
    (fun ω _ ↦ by linarith [(hrange ω).1,hr.2])
  have high := bounded_read_gap μ good hm (fun ω ↦ r-actual ω)
    ((integrable_const r).sub hi) (gap:=0) le_rfl (by norm_num : (0:ℝ)≤6) hfail
    (fun ω hω ↦ by rw [agree ω hω]; simp)
    (fun ω _ ↦ by linarith [(hrange ω).2,hr.1])
  rw [integral_sub hi (integrable_const r),integral_const,probReal_univ,one_smul] at low
  rw [integral_sub (integrable_const r) hi,integral_const,probReal_univ,one_smul] at high
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end MindFormal.Concepts.GradedOddness
