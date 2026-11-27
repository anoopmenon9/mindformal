import MindFormal.Run.A617Transaction.SourceRead
import MindFormal.Run.CountableContinuationRepair.Native
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A617Market
open CountableContinuationRepair CountableScopeRepair.CompleteProjection RetellingSeparation
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The ordinary unbounded coordinate equation, derived from the original
complete experiment. No relation/value boundary correction is inserted. -/
theorem unregulated_course (a : A) (H : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hl : (E.normal.range a).lower c=none) (hu : (E.normal.range a).upper c=none) :
    ∀ᵐ ω ∂μ, IntervalIntegrable (fun t : ℝ ↦ writer E a t.toNNReal ω c) volume 0 H ∧
      ∀ t : ℝ, t ∈ Icc 0 (H:ℝ) →
        E.observed.path a t.toNNReal ω c=E.observed.path a 0 ω c+
          (∫ s in (0:ℝ)..t, writer E a s.toNNReal ω c)+coordinateInnovation E a c t.toNNReal ω := by
  filter_upwards [native_representation E a H] with ω ⟨hf,w,p,hw,he⟩
  let L : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have hfc : IntervalIntegrable (fun t : ℝ ↦ writer E a t.toNNReal ω c) volume 0 H :=
    ⟨L.integrable_comp hf.1,L.integrable_comp hf.2⟩
  refine ⟨hfc,?_⟩
  intro t ht
  let T : HorizonTime (H:ℝ) := ⟨t,ht⟩
  have hh := congrFun (he T) c
  have hp : p.correction T c=0 := by
    simp only [NormalPath.correction,ContinuousMap.sub_apply,Pi.sub_apply,
      p.lower_absent c hl,p.upper_absent c hu,sub_self]
  have hi : (∫ s in (0:ℝ)..t,nativeWriter E a ω s) c=
      ∫ s in (0:ℝ)..t,writer E a s.toNNReal ω c := by
    exact (L.intervalIntegral_comp_comm
      (hf.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc le_rfl ht.2))).symm
  have ht' : t.toNNReal=(⟨t,ht.1⟩ : ℝ≥0) := by ext; exact Real.coe_toNNReal _ ht.1
  simpa only [T,onHorizon,nativePath,forcingInput,horizonPrimitive,ContinuousMap.add_apply,
    ContinuousMap.const_apply,ContinuousMap.coe_mk,Pi.add_apply,hp,add_zero,hw,hi,ht'] using hh

/-- S1--S3 for an actual full II relation. Every other predictor, focus,
nonconstant gain, trace and returned input remains inside the two coefficients. -/
theorem native_source_route (a : A) (i j : Fin (N a)) (H : ℝ≥0)
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    {rate level start eF eA W b : ℝ} (hr : 0 < rate)
    (heF : 0 ≤ eF) (heA : 0 ≤ eA) (hW : 0 ≤ W) :
    ∀ᵐ ω ∂μ,
      ((∀ t ∈ Icc 0 (H:ℝ), |sourceForcing E a i j t.toNNReal ω-rate*level| ≤ eF ∧
        |rowMatrix E a i j j t.toNNReal ω-rate| ≤ eA ∧
        |mindRelation (E.observed.path a t.toNNReal ω) i j| ≤ W) →
      (∀ t ∈ Icc 0 (H:ℝ), |coordinateInnovation E a (.inl (i,j)) t.toNNReal ω| ≤ b) →
      |mindRelation (E.observed.path a H ω) i j-relaxation rate level start H| ≤
        |mindRelation (E.observed.path a 0 ω) i j-start| * Real.exp (-rate*H)+
          (eF+eA*W)/rate*(1-Real.exp (-rate*H))+2*b) := by
  filter_upwards [unregulated_course E a H (.inl (i,j)) hl hu] with ω ⟨hi,he⟩
  intro hc hn
  let w := fun t : ℝ ↦ mindRelation (E.observed.path a t.toNNReal ω) i j
  let D := fun t : ℝ ↦ writer E a t.toNNReal ω (.inl (i,j))
  have hinc : ∀ t ∈ Icc 0 (H:ℝ), w H-w t=(∫ s in t..(H:ℝ),D s)+
      (coordinateInnovation E a (.inl (i,j)) H ω-coordinateInnovation E a (.inl (i,j)) t.toNNReal ω) := by
    intro t ht
    have hT := he H ⟨H.coe_nonneg,le_rfl⟩
    have ht' := he t ht
    have hit : IntervalIntegrable D volume 0 t := hi.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht.2)
    have heq := intervalIntegral.integral_interval_sub_left hi hit
    simp only [Real.toNNReal_coe] at hT
    dsimp only [w,mindRelation,D] at heq ⊢
    simp only [Real.toNNReal_coe]
    linarith
  have hh := full_route_bound (level := level) (start := start) (e := eF+eA*W) H.coe_nonneg hr (by positivity)
    w D (fun t ↦ coordinateInnovation E a (.inl (i,j)) t.toNNReal ω)
    (((continuous_apply (.inl (i,j))).comp ((E.observed.continuous a ω).comp (by fun_prop))).continuousOn)
    hi hn (by simpa only [Real.toNNReal_coe] using hinc) (by
      intro t ht
      dsimp only [D]
      rw [source_writer]
      exact full_writer_corridor (hc t ht).1 (hc t ht).2.1 (hc t ht).2.2)
  simpa only [w,mindRelation,Real.toNNReal_coe,Real.toNNReal_zero] using hh

/-- Direct S1 retains cancellations between the two complete writers. -/
theorem native_source_direct (a : A) (i j : Fin (N a)) (H : ℝ≥0)
    (hl : (E.normal.range a).lower (.inl (i,j))=none)
    (hu : (E.normal.range a).upper (.inl (i,j))=none)
    {rate level start e b : ℝ} (hr : 0 < rate) (he : 0 ≤ e) :
    ∀ᵐ ω ∂μ,
      ((∀ t ∈ Icc 0 (H:ℝ), |writer E a t.toNNReal ω (.inl (i,j))-
        rate*(level-mindRelation (E.observed.path a t.toNNReal ω) i j)| ≤ e) →
      (∀ t ∈ Icc 0 (H:ℝ), |coordinateInnovation E a (.inl (i,j)) t.toNNReal ω| ≤ b) →
      |mindRelation (E.observed.path a H ω) i j-relaxation rate level start H| ≤
        |mindRelation (E.observed.path a 0 ω) i j-start| * Real.exp (-rate*H)+
          e/rate*(1-Real.exp (-rate*H))+2*b) := by
  filter_upwards [unregulated_course E a H (.inl (i,j)) hl hu] with ω ⟨hi,hcourse⟩
  intro hc hn
  let w := fun t : ℝ ↦ mindRelation (E.observed.path a t.toNNReal ω) i j
  let D := fun t : ℝ ↦ writer E a t.toNNReal ω (.inl (i,j))
  have hinc : ∀ t ∈ Icc 0 (H:ℝ), w H-w t=(∫ s in t..(H:ℝ),D s)+
      (coordinateInnovation E a (.inl (i,j)) H ω-coordinateInnovation E a (.inl (i,j)) t.toNNReal ω) := by
    intro t ht
    have hT := hcourse H ⟨H.coe_nonneg,le_rfl⟩
    have ht' := hcourse t ht
    have hit : IntervalIntegrable D volume 0 t := hi.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht.2)
    have heq := intervalIntegral.integral_interval_sub_left hi hit
    simp only [Real.toNNReal_coe] at hT
    dsimp only [w,mindRelation,D] at heq ⊢
    simp only [Real.toNNReal_coe]
    linarith
  have hh := full_route_bound (level := level) (start := start) (e := e) H.coe_nonneg hr he
    w D (fun t ↦ coordinateInnovation E a (.inl (i,j)) t.toNNReal ω)
    (((continuous_apply (.inl (i,j))).comp ((E.observed.continuous a ω).comp (by fun_prop))).continuousOn)
    hi hn (by simpa only [Real.toNNReal_coe] using hinc) hc
  simpa only [w,mindRelation,Real.toNNReal_coe,Real.toNNReal_zero] using hh

/-- A source's value writer retains the complete delivered vector and
forecast, for every kind and horizon. -/
theorem source_value_writer (a : A) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (t : ℝ≥0) (ω : Ω) :
    writer E a t ω (.inr (.inr (.inl (i,b,v))))=
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i)*
      (E.observed.member a).drift.η b*(E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
          (E.observed.path a t ω) v) b := rfl

/-- Positive complete received writes strengthen a relation or value
when their original innovation allowance is smaller than the write.
The course and its integrability are outputs of the native experiment. -/
theorem native_write_strengthens (a : A) (H : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hl : (E.normal.range a).lower c=none) (hu : (E.normal.range a).upper c=none)
    {α b : ℝ} (hmargin : b < α*(H:ℝ)) :
    ∀ᵐ ω ∂μ,
      (∀ t ∈ Ioc (0:ℝ) H, α ≤ writer E a t.toNNReal ω c) →
      |coordinateInnovation E a c H ω| ≤ b →
      E.observed.path a 0 ω c < E.observed.path a H ω c := by
  filter_upwards [unregulated_course E a H c hl hu] with ω ⟨hi,he⟩
  intro hd hn
  have hlo : α*(H:ℝ) ≤ ∫ s in (0:ℝ)..(H:ℝ),writer E a s.toNNReal ω c := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo H.coe_nonneg (intervalIntegrable_const) hi
      (fun t ht ↦ hd t ⟨ht.1,ht.2.le⟩)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hh
  have hh := he H ⟨H.coe_nonneg,le_rfl⟩
  simp only [Real.toNNReal_coe] at hh
  have hz := (abs_le.mp hn).1
  linarith

end
end MindFormal.A617Transaction
