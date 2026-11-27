import MindTag
import MindFormal.Run.A617Transaction.SourceWrites
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory GroupsWorld A617Market RetellingSeparation
open CountableScopeRepair.CompleteProjection
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Source-cue relations and every value element use the ordinary complete
writers. Their native integral course and positive-write strengthening are
proved, retaining actual forecasts, both II terms and original innovations.
The positive received-write and excursion margin are needed for a strict
increase; merely naming an imagined source supplies neither. -/
@[clause "04.27" 1]
theorem result_04_27_1_L619 (a : A) (i j : Fin (N a)) (H : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hl : (E.normal.range a).lower c=none) (hu : (E.normal.range a).upper c=none)
    {α b : ℝ} (hm : b < α*(H:ℝ)) :
    (∀ t ω, writer E a t ω (.inl (i,j))=sourceForcing E a i j t ω-
      rowMatrix E a i j j t ω*mindRelation (E.observed.path a t ω) i j) ∧
    (∀ d v t ω, writer E a t ω (.inr (.inr (.inl (i,d,v))))=
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i)*
      (E.observed.member a).drift.η d*(E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) d) ∧
    (∀ᵐ ω ∂μ, IntervalIntegrable (fun t : ℝ ↦ writer E a t.toNNReal ω c) volume 0 H ∧
      (∀ t ∈ Icc 0 (H:ℝ), E.observed.path a t.toNNReal ω c=E.observed.path a 0 ω c+
        (∫ s in (0:ℝ)..t,writer E a s.toNNReal ω c)+coordinateInnovation E a c t.toNNReal ω) ∧
      ((∀ t ∈ Ioc (0:ℝ) H, α ≤ writer E a t.toNNReal ω c) →
        |coordinateInnovation E a c H ω| ≤ b → E.observed.path a 0 ω c < E.observed.path a H ω c)) := by
  refine ⟨source_writer E a i j,source_value_writer E a i,?_⟩
  filter_upwards [unregulated_course E a H c hl hu,native_write_strengthens E a H c hl hu hm]
    with ω hc hi
  exact ⟨hc.1,hc.2,hi⟩

/-- S1--S3 include both the direct residual corridor, allowing cancellations,
and the sufficient separate full-coefficient bounds. The native course is
not an imposed scalar writer or a frozen prediction error. -/
@[clause "04.27" 2]
theorem result_04_27_2_L619 (a : A) (i j : Fin (N a)) (H : ℝ≥0)
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    {rate level start e eF eA W b : ℝ} (hr : 0 < rate)
    (he : 0 ≤ e) (heF : 0 ≤ eF) (heA : 0 ≤ eA) (hW : 0 ≤ W) :
    (∀ᵐ ω ∂μ,
      ((∀ t ∈ Icc 0 (H:ℝ), |writer E a t.toNNReal ω (.inl (i,j))-
        rate*(level-mindRelation (E.observed.path a t.toNNReal ω) i j)| ≤ e) →
      (∀ t ∈ Icc 0 (H:ℝ), |coordinateInnovation E a (.inl (i,j)) t.toNNReal ω| ≤ b) →
      |mindRelation (E.observed.path a H ω) i j-relaxation rate level start H| ≤
        |mindRelation (E.observed.path a 0 ω) i j-start| *Real.exp (-rate*H)+
          e/rate*(1-Real.exp (-rate*H))+2*b)) ∧
    (∀ᵐ ω ∂μ,
      ((∀ t ∈ Icc 0 (H:ℝ), |sourceForcing E a i j t.toNNReal ω-rate*level| ≤ eF ∧
        |rowMatrix E a i j j t.toNNReal ω-rate| ≤ eA ∧
        |mindRelation (E.observed.path a t.toNNReal ω) i j| ≤ W) →
      (∀ t ∈ Icc 0 (H:ℝ), |coordinateInnovation E a (.inl (i,j)) t.toNNReal ω| ≤ b) →
      |mindRelation (E.observed.path a H ω) i j-relaxation rate level start H| ≤
        |mindRelation (E.observed.path a 0 ω) i j-start| *Real.exp (-rate*H)+
          (eF+eA*W)/rate*(1-Real.exp (-rate*H))+2*b)) := by
  exact ⟨native_source_direct E a i j H hl hu hr he,
    native_source_route E a i j H hl hu hr heF heA hW⟩

end
end MindFormal.A617Transaction
