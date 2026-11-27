import MindFormal.Example.A617Judgment.SequentialProbability
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Sequential.Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 10.27.10; L620. P: the original forty-source Brownian ground and its
null completion. H: the admitted mind, both physical preparations, strict-past
world and complete continuations are constructed. No retained slot, answer,
bridge, success event or response probability is a hypothesis. C: the actual
first two IV records have the same label 4 in both experiments, at 0 and 1.1.
The first stimulus is withdrawn at 1; its slot remains above .0124 throughout
[1.1,2.2] on the common event. Both outputs are eligible and V is released at
2.2. The actual DIFFERENT-probability contrast exceeds .99, with opposite
native answers and the full J13 certificate on each original-noise event.
This prepared task competence is conditional, with no acquisition claim.
All II writers, III value kinds, positive nonconstant gain, D4, full pools,
original positive noises, IV/V and causal returns remain present. Signed W/v
are unbounded and only activity has a physical floor. -/
@[clause "10.27" 10]
theorem result_10_27_10_L620
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r₀ : Sequential.Native false false hB, ∃ L₀ : r₀.Regulator,
    ∃ r₁ : Sequential.Native true false hB, ∃ L₁ : r₁.Regulator,
      CountableContinuationRepair.OrdinaryFloor (Sequential.complete L₀) () ∧
      CountableContinuationRepair.OrdinaryFloor (Sequential.complete L₁) () ∧
      (∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 / 1000000 ≤ μ.real good ∧
        ∀ ω ∈ good,
          (((L₀.observed.records (11 / 5) ω () true).val.val 0 = (0,Sum.inl 4)) ∧
           ((L₀.observed.records (11 / 5) ω () true).val.val 1 = (11 / 10,Sum.inl 4))) ∧
          (((L₁.observed.records (11 / 5) ω () true).val.val 0 = (0,Sum.inl 4)) ∧
           ((L₁.observed.records (11 / 5) ω () true).val.val 1 = (11 / 10,Sum.inl 4))) ∧
          (∀ t ∈ Icc (11 / 10) (11 / 5 : ℝ),
            31 / 2500 ≤ mindActivity (L₁.observed.path () t.toNNReal ω) 2)) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
        ∀ ω ∈ good, (Sequential.comparison L₀).Certified ω ∧
          (L₀.observed.records (11 / 5) ω () false).val.val 0 = (11 / 5,Sum.inl 1)) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
        ∀ ω ∈ good, (Sequential.comparison L₁).Certified ω ∧
          (L₁.observed.records (11 / 5) ω () false).val.val 0 = (11 / 5,Sum.inl 0)) ∧
      99 / 100 < μ.real (Sequential.reply L₁ 0) - μ.real (Sequential.reply L₀ 0) := by
  obtain ⟨r₀⟩ := PrimitiveGroup.exists_native_continuation
    (Sequential.primitive false false) hB hnull
  obtain ⟨L₀⟩ := r₀.exists_regulator hnull
  obtain ⟨r₁⟩ := PrimitiveGroup.exists_native_continuation
    (Sequential.primitive true false) hB hnull
  obtain ⟨L₁⟩ := r₁.exists_regulator hnull
  have hc := Sequential.shared_label_countercontrast L₀ L₁
  refine ⟨r₀,L₀,r₁,L₁,Sequential.floor L₀,Sequential.floor L₁,hc.1,?_,?_,hc.2⟩
  · simpa [Sequential.winner] using Sequential.response_event L₀ (Or.inl rfl)
  · simpa [Sequential.winner] using Sequential.response_event L₁ (Or.inl rfl)

/-- 10.27.12; L620. P: the same original Brownian ground and null completion.
H: no desired response law or feature/report bridge. C: a native fine
comparison is calibrated by opposite SAME/DIFFERENT responses in the two
baseline stimulus conditions. Holding the fine stimulus channels, entering
state and signed fine-comparison bank fixed, change only feature channel 4.
Its actual sequential distance crosses 1/3 upward on an event of mass at
least 1-2e-6, while DIFFERENT probability decreases by more than .99.
This is a strict probability countercontrast, not equality inferred from
high-probability answer labels. Both outputs and both native clocks remain;
all writes, value kinds, nonconstant gain, traces, full normalization and
strict-past act-dependent returns are included in each F1 event. No claim
about acquiring the prepared comparison bank or d-prime is asserted. -/
@[clause "10.27" 12]
theorem result_10_27_12_L620
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ rs : Sequential.Native false false hB, ∃ Ls : rs.Regulator,
    ∃ r₀ : Sequential.Native true false hB, ∃ L₀ : r₀.Regulator,
    ∃ r₁ : Sequential.Native true true hB, ∃ L₁ : r₁.Regulator,
      CountableContinuationRepair.OrdinaryFloor (Sequential.complete Ls) () ∧
      CountableContinuationRepair.OrdinaryFloor (Sequential.complete L₀) () ∧
      CountableContinuationRepair.OrdinaryFloor (Sequential.complete L₁) () ∧
      (∀ t i, i ≠ (4 : Fin 5) →
        Sequential.input true false t i = Sequential.input true true t i) ∧
      μ.real (Sequential.reply Ls 0) ≤ 1 / 1000000 ∧
      1 - 1 / 1000000 ≤ μ.real (Sequential.reply L₀ 0) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 / 1000000 ≤ μ.real good ∧
        ∀ ω ∈ good,
          |mindActivity (L₀.observed.path () 1 ω) 4 -
            mindActivity (L₀.observed.path () (21 / 10) ω) 4| < 1 / 3 ∧
          1 / 3 < |mindActivity (L₁.observed.path () 1 ω) 4 -
            mindActivity (L₁.observed.path () (21 / 10) ω) 4|) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
        ∀ ω ∈ good, (Sequential.comparison L₀).Certified ω ∧
          (L₀.observed.records (11 / 5) ω () false).val.val 0 = (11 / 5,Sum.inl 0)) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
        ∀ ω ∈ good, (Sequential.comparison L₁).Certified ω ∧
          (L₁.observed.records (11 / 5) ω () false).val.val 0 = (11 / 5,Sum.inl 1)) ∧
      99 / 100 < μ.real (Sequential.reply L₀ 0) - μ.real (Sequential.reply L₁ 0) := by
  obtain ⟨rs⟩ := PrimitiveGroup.exists_native_continuation
    (Sequential.primitive false false) hB hnull
  obtain ⟨Ls⟩ := rs.exists_regulator hnull
  obtain ⟨r₀⟩ := PrimitiveGroup.exists_native_continuation
    (Sequential.primitive true false) hB hnull
  obtain ⟨L₀⟩ := r₀.exists_regulator hnull
  obtain ⟨r₁⟩ := PrimitiveGroup.exists_native_continuation
    (Sequential.primitive true true) hB hnull
  obtain ⟨L₁⟩ := r₁.exists_regulator hnull
  have hc := Sequential.feature_countercontrast L₀ L₁
  refine ⟨rs,Ls,r₀,L₀,r₁,L₁,Sequential.floor Ls,Sequential.floor L₀,Sequential.floor L₁,
    ?_,Sequential.opposite_probability Ls (Or.inl rfl) 0 (by decide),?_,hc.1,?_,?_,hc.2⟩
  · intro t i hi
    fin_cases i <;> simp_all [Sequential.input]
  · simpa [Sequential.winner] using Sequential.winner_probability L₀ (Or.inl rfl)
  · simpa [Sequential.winner] using Sequential.response_event L₀ (Or.inl rfl)
  · simpa [Sequential.winner] using Sequential.response_event L₁ (Or.inr rfl)

end
end MindFormal.A617Judgment
