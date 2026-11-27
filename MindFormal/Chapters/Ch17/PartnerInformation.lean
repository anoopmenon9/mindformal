import MindFormal.Tools.BinaryInformation
import MindFormal.Chapters.Ch11.InformationOwn
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.PartnerInformation
noncomputable section
open Set MeasureTheory ProbabilityTheory

/-- The controlled-record obstruction is mathematical on any complete record
law. In particular no statistic of an unreceived private setting is added. -/
theorem record_errors {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set Y) (hA : MeasurableSet A) :
    1-Page.totalVariation μ ν ≤ μ.real A+ν.real Aᶜ ∧
      (μ = ν → 1 ≤ μ.real A+ν.real Aᶜ) := by
  refine ⟨Page.binary_errors_lower μ ν hA,?_⟩
  intro he
  subst ν
  exact (probReal_add_probReal_compl (μ := μ) hA).ge

/-- The represented scalar and public context are tested together. The range
is the quotient, and the chosen representative only defines its canonical
factor; the measurable-factor condition is exactly the source's requirement.
Include next-scalar/context distributions among the tested kernels for an
iterated code. -/
theorem scalar_sufficiency {S C O D : Type*}
    [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace O]
    (scalar : S → ℝ) (context : S → C) (K : D → Kernel S O) :
    let key := fun s ↦ (scalar s,context s)
    let representative := fun c : Set.range key ↦ Classical.choose c.property
    (∃ factor : D → Kernel (Set.range key) O,
      ∀ d s, factor d ⟨key s,⟨s,rfl⟩⟩ = K d s) ↔
    (∀ d s t, key s = key t → K d s = K d t) ∧
      ∀ d, Measurable (fun c : Set.range key ↦ K d (representative c)) := by
  dsimp only
  let key := fun s ↦ (scalar s,context s)
  let representative := fun c : Set.range key ↦ Classical.choose c.property
  have hrepresentative (c : Set.range key) : key (representative c) = c.val :=
    Classical.choose_spec c.property
  constructor
  · rintro ⟨factor,hfactor⟩
    constructor
    · intro d s t he
      rw [← hfactor d s,← hfactor d t]
      congr 1
      exact Subtype.ext he
    · intro d
      have he : (fun c : Set.range key ↦ K d (representative c)) = factor d := by
        funext c
        rw [← hfactor d (representative c)]
        congr 1
        exact Subtype.ext (hrepresentative c)
      rw [he]
      exact (factor d).measurable
  · rintro ⟨fiber,hm⟩
    refine ⟨fun d ↦ ⟨fun c ↦ K d (representative c),hm d⟩,?_⟩
    intro d s
    exact fiber d _ s (hrepresentative ⟨key s,⟨s,rfl⟩⟩)

end
end MindFormal.PartnerInformation
