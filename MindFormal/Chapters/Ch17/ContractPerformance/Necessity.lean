import MindFormal.Chapters.Ch17.ContractPerformance.Records
import MindFormal.Run.ActualWriting
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ContractPerformance
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Effective native performance entails record separation and a qualified
response on the state produced by all its writes. `implemented` identifies the
actual response as a read of the declared available record; it does not assert
correctness. Success is the antecedent of this necessary-condition theorem,
not an assumed conclusion of a constructive performance theorem. -/
theorem perfect_performance_necessary
    {Ω C Role D : Type*} [MeasurableSpace Ω]
    {R : Role → Type*} [∀ r, MeasurableSpace (R r)]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    {N n : Role → ℕ} {T Λ J : Role → Type*}
    [∀ r, Fintype (T r)] [∀ r, Fintype (Λ r)] [∀ r, Fintype (J r)]
    (E : C → (r : Role) → StateExperiment Ω (N r) (n r) (T r) (Λ r) (J r))
    (H : C → Role → ℝ≥0) (K : C → Role → ℕ) (after : C → Role → ℝ)
    (hafter : ∀ c r, 0 ≤ after c r) (required : C → D)
    (response : (r : Role) → C → Fin (N r))
    (meaning : (r : Role) → Fin (N r) ⊕ Unit → D)
    (calibrated : ∀ c r, meaning r (Sum.inl (response r c))=required c)
    (record : C → (r : Role) → Ω → R r) (hrecord : ∀ c r, Measurable (record c r))
    (decode : (r : Role) → R r → D) (hdecode : ∀ r, Measurable (decode r))
    (implemented : ∀ c r, ∀ᵐ ω ∂(E c r).ground.μ,
      decode r (record c r ω)=meaning r (((E c r).supportRecord (H c r) false (K c r) ω).2)) :
    (∀ c r, ∀ᵐ ω ∂(E c r).ground.μ, ∃ t ∈ Icc (after c r) (H c r : ℝ),
      (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c))) →
    (∀ a b, Relation.ReflTransGen
        (fun c c' ↦ ∃ r, ¬((E c r).ground.μ.map (record c r)) ⟂ₘ
          ((E c' r).ground.μ.map (record c' r))) a b → required a=required b) ∧
    (∀ c r, ∀ᵐ ω ∂(E c r).ground.μ,
      ∃ t ∈ Icc (after c r) (H c r : ℝ),
        (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c)) ∧
        0 ≤ ((E c r).supportHistory ω).reads.guards false
          (((E c r).supportHistory ω).realPath t) (response r c) ∧
        ∀ j : CoordinateIndex (Fin (N r)) (n r) (T r) (Λ r), mindFloor j=false →
          ((E c r).supportHistory ω).state t j-((E c r).supportHistory ω).state 0 j =
            (∫ s in (0:ℝ)..t, assembledDrift ((E c r).supportHistory ω).data
              (((E c r).supportHistory ω).input s) (((E c r).supportHistory ω).pulse s)
              (((E c r).supportHistory ω).state s) j)+
            (((E c r).supportHistory ω).driver t.toNNReal j-
              ((E c r).supportHistory ω).driver 0 j)) := by
  intro success
  have correct (c : C) (r : Role) : ∀ᵐ x ∂((E c r).ground.μ.map (record c r)),
      decode r x=required c := by
    apply (ae_map_iff (hrecord c r).aemeasurable
      ((hdecode r) (measurableSet_singleton (required c)))).mpr
    filter_upwards [implemented c r,success c r] with ω himp hs
    obtain ⟨t,_,he⟩ := hs
    rw [he] at himp
    exact himp.trans (calibrated c r)
  constructor
  · intro a b chain
    have he := labels_constant_on_components
      (fun c r ↦ (E c r).ground.μ.map (record c r)) decode
      required hdecode correct chain
    exact he
  · intro c r
    filter_upwards [success c r] with ω hs
    obtain ⟨t,ht,he⟩ := hs
    have hn := ((E c r).support_record_event_iff (H c r) false (K c r) ω t (response r c)).mp he
    have hqual := ((((E c r).supportHistory ω).native (H c r) false).search
      (K c r)).attained t (response r c) hn |>.2.2
    refine ⟨t,ht,he,hqual,?_⟩
    intro j hj
    simpa only [Real.toNNReal_zero] using
      physicalGlobal_increment ((E c r).supportHistory ω) j hj le_rfl
        ((hafter c r).trans ht.1)

/-- Any implemented multi-label decoder pays the binary information lower
bound for two distinct required labels, even when other answers are possible. -/
theorem decoded_errors_lower {R D : Type*} [MeasurableSpace R]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (Q Q' : Measure R) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (decode : R → D) (hd : Measurable decode) {a b : D} (hne : a ≠ b) :
    1-Page.totalVariation Q Q' ≤
      Q.real {x | decode x ≠ a}+Q'.real {x | decode x ≠ b} := by
  have hm : MeasurableSet {x | decode x=b} := hd (measurableSet_singleton b)
  have hsub : {x | decode x=b} ⊆ {x | decode x≠a} := by
    intro x hx ha
    exact hne (ha.symm.trans hx)
  have he := Page.binary_errors_lower Q Q' hm
  have hc : {x | decode x=b}ᶜ = {x | decode x≠b} := by ext x; rfl
  rw [hc] at he
  have hq := measureReal_mono (μ := Q) hsub
  linarith

/-- Necessary performance conditions at both finite error and zero error.
The risk is that of the actually implemented native response, and qualification
plus own writes holds at every achieved response, without a probability-one
success premise. Exact component separation is the zero-error specialization. -/
theorem necessary_for_performance
    {Ω C Role D : Type*} [MeasurableSpace Ω]
    {R : Role → Type*} [∀ r, MeasurableSpace (R r)]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    {N n : Role → ℕ} {T Λ J : Role → Type*}
    [∀ r, Fintype (T r)] [∀ r, Fintype (Λ r)] [∀ r, Fintype (J r)]
    (E : C → (r : Role) → StateExperiment Ω (N r) (n r) (T r) (Λ r) (J r))
    (H : C → Role → ℝ≥0) (K : C → Role → ℕ) (after : C → Role → ℝ)
    (hafter : ∀ c r, 0 ≤ after c r) (required : C → D)
    (response : (r : Role) → C → Fin (N r))
    (meaning : (r : Role) → Fin (N r) ⊕ Unit → D)
    (calibrated : ∀ c r, meaning r (Sum.inl (response r c))=required c)
    (record : C → (r : Role) → Ω → R r) (hrecord : ∀ c r, Measurable (record c r))
    (decode : (r : Role) → R r → D) (hdecode : ∀ r, Measurable (decode r))
    (implemented : ∀ c r, ∀ᵐ ω ∂(E c r).ground.μ,
      decode r (record c r ω)=meaning r (((E c r).supportRecord (H c r) false (K c r) ω).2)) :
    (∀ a b r, required a ≠ required b →
      1-Page.totalVariation ((E a r).ground.μ.map (record a r))
        ((E b r).ground.μ.map (record b r)) ≤
      (E a r).ground.μ.real {ω | meaning r (((E a r).supportRecord (H a r) false (K a r) ω).2) ≠ required a}+
      (E b r).ground.μ.real {ω | meaning r (((E b r).supportRecord (H b r) false (K b r) ω).2) ≠ required b}) ∧
    (∀ c r ω t, t ∈ Icc (after c r) (H c r : ℝ) →
      (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c)) →
      0 ≤ ((E c r).supportHistory ω).reads.guards false
        (((E c r).supportHistory ω).realPath t) (response r c) ∧
      ∀ j : CoordinateIndex (Fin (N r)) (n r) (T r) (Λ r), mindFloor j=false →
        ((E c r).supportHistory ω).state t j-((E c r).supportHistory ω).state 0 j =
          (∫ s in (0:ℝ)..t, assembledDrift ((E c r).supportHistory ω).data
            (((E c r).supportHistory ω).input s) (((E c r).supportHistory ω).pulse s)
            (((E c r).supportHistory ω).state s) j)+
          (((E c r).supportHistory ω).driver t.toNNReal j-
            ((E c r).supportHistory ω).driver 0 j)) ∧
    ((∀ c r, ∀ᵐ ω ∂(E c r).ground.μ, ∃ t ∈ Icc (after c r) (H c r : ℝ),
      (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c))) →
    (∀ a b, Relation.ReflTransGen
        (fun c c' ↦ ∃ r, ¬((E c r).ground.μ.map (record c r)) ⟂ₘ
          ((E c' r).ground.μ.map (record c' r))) a b → required a=required b) ∧
    (∀ c r, ∀ᵐ ω ∂(E c r).ground.μ,
      ∃ t ∈ Icc (after c r) (H c r : ℝ),
        (E c r).supportRecord (H c r) false (K c r) ω=(t,Sum.inl (response r c)) ∧
        0 ≤ ((E c r).supportHistory ω).reads.guards false
          (((E c r).supportHistory ω).realPath t) (response r c) ∧
        ∀ j : CoordinateIndex (Fin (N r)) (n r) (T r) (Λ r), mindFloor j=false →
          ((E c r).supportHistory ω).state t j-((E c r).supportHistory ω).state 0 j =
            (∫ s in (0:ℝ)..t, assembledDrift ((E c r).supportHistory ω).data
              (((E c r).supportHistory ω).input s) (((E c r).supportHistory ω).pulse s)
              (((E c r).supportHistory ω).state s) j)+
            (((E c r).supportHistory ω).driver t.toNNReal j-
              ((E c r).supportHistory ω).driver 0 j))) := by
  refine ⟨?_,?_,perfect_performance_necessary E H K after hafter required response meaning
    calibrated record hrecord decode hdecode implemented⟩
  · intro a b r hne
    let : IsProbabilityMeasure (E a r).ground.μ := (E a r).ground.probability
    let : IsProbabilityMeasure (E b r).ground.μ := (E b r).ground.probability
    let : IsProbabilityMeasure ((E a r).ground.μ.map (record a r)) :=
      (Measure.isProbabilityMeasure_map_iff (hrecord a r).aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure ((E b r).ground.μ.map (record b r)) :=
      (Measure.isProbabilityMeasure_map_iff (hrecord b r).aemeasurable).mpr inferInstance
    have he := decoded_errors_lower ((E a r).ground.μ.map (record a r))
      ((E b r).ground.μ.map (record b r)) (decode r) (hdecode r) hne
    have hmap (c : C) :
        ((E c r).ground.μ.map (record c r)).real {x | decode r x≠required c} =
        (E c r).ground.μ.real {ω | meaning r (((E c r).supportRecord (H c r) false (K c r) ω).2) ≠ required c} := by
      have hm : MeasurableSet {x | decode r x≠required c} :=
        (hdecode r (measurableSet_singleton (required c))).compl
      simp only [measureReal_def]
      rw [Measure.map_apply (hrecord c r) hm]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [implemented c r] with ω hi
      change (decode r (record c r ω)≠required c) = _
      rw [hi]
    rw [hmap a,hmap b] at he
    exact he
  · intro c r ω t ht he
    have hn := ((E c r).support_record_event_iff (H c r) false (K c r) ω t (response r c)).mp he
    refine ⟨((((E c r).supportHistory ω).native (H c r) false).search
      (K c r)).attained t (response r c) hn |>.2.2,?_⟩
    intro j hj
    simpa only [Real.toNNReal_zero] using
      physicalGlobal_increment ((E c r).supportHistory ω) j hj le_rfl
        ((hafter c r).trans ht.1)

end
end MindFormal.ContractPerformance
