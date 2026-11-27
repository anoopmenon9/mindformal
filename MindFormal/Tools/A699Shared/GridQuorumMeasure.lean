import MindFormal.Tools.A699Shared.GridQuorum
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

theorem sampledActivity_continuous_input {H : ℝ} (ν : ℝ) (S : Finset (HorizonTime H))
    (t : HorizonTime H) : Continuous (fun f : C(HorizonTime H, ℝ) ↦ sampledActivity ν S f t) := by
  have hr : Continuous (fun f : C(HorizonTime H, ℝ) ↦ sampledFloorRegulator S f t) := by
    apply NNReal.continuous_coe.comp
    apply Continuous.finset_sup_apply
    intro s _
    exact continuous_real_toNNReal.comp (continuous_eval_const (min s t)).neg
  exact ((continuous_eval_const t).add hr).const_mul _

theorem sampledQuorum_measurable {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {H : ℝ} (ν : ℝ) (S : Finset (HorizonTime H))
    (f : Ω → I → C(HorizonTime H, ℝ)) (hf : Measurable f) (b : I → ℝ) (m : ℕ) :
    MeasurableSet {ω | sampledQuorum ν S (f ω) b m} := by
  let := Fintype.ofFinite I
  have he : {ω | sampledQuorum ν S (f ω) b m} =
      ⋃ t : S, ⋃ s : {s : Finset I // s.card = m},
        ⋂ i ∈ s.val, {ω | b i ≤ sampledActivity ν S (f ω i) t.val} := by
    ext ω
    simp only [mem_ofPred_eq, sampledQuorum, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨t, ht, s, hsm, hs⟩
      exact ⟨⟨t, ht⟩, ⟨s, hsm⟩, hs⟩
    · rintro ⟨t, s, hs⟩
      exact ⟨t.val, t.property, s.val, s.property, hs⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le measurable_const
    ((sampledActivity_continuous_input ν S t.val).measurable.comp
      ((measurable_pi_apply i).comp hf))

/-- Once immediate entrance and endpoint atom exclusion identify weak
and strict quorum events, the decreasing finite-grid survival probabilities
converge to the exact continuous survival probability. The grid events
are explicitly constructed from sampled reflected drivers. -/
theorem sampledQuorum_survival_limit {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H : ℝ} (ν : ℝ)
    (S : ℕ → Finset (HorizonTime H)) (hm : Monotone S)
    (hd : Dense (⋃ n, (S n : Set (HorizonTime H))))
    (f : Ω → I → C(HorizonTime H, ℝ)) (hf : Measurable f) (b : I → ℝ) (m : ℕ)
    (ha : ∀ᵐ ω ∂μ,
      (∃ t : HorizonTime H, ∃ s : Finset I, s.card = m ∧
        ∀ i ∈ s, b i ≤ liftedActivity ν (f ω i) t) ↔
      ∃ t : HorizonTime H, ∃ s : Finset I, s.card = m ∧
        ∀ i ∈ s, b i < liftedActivity ν (f ω i) t) :
    Tendsto (fun n ↦ μ.real {ω | ¬sampledQuorum ν (S n) (f ω) b m}) atTop
      (𝓝 (1 - μ.real {ω | ∃ t : HorizonTime H, ∃ s : Finset I, s.card = m ∧
        ∀ i ∈ s, b i ≤ liftedActivity ν (f ω i) t})) := by
  let A := {ω | ∃ t : HorizonTime H, ∃ s : Finset I, s.card = m ∧
    ∀ i ∈ s, b i ≤ liftedActivity ν (f ω i) t}
  let E (n : ℕ) := {ω | sampledQuorum ν (S n) (f ω) b m}
  have hmono : Monotone E := fun _ _ h _ hh ↦ sampledQuorum_mono ν (hm h) _ b m hh
  have he : (⋃ n, E n) =ᵐ[μ] A := by
    filter_upwards [ha] with ω hω
    apply propext
    constructor
    · intro hh
      obtain ⟨n, hn⟩ := mem_iUnion.mp hh
      exact sampledQuorum_implies_weak ν (S n) (f ω) b m hn
    · intro hh
      obtain ⟨n, hn⟩ := (strictQuorum_eventually_sampled ν S hm hd (f ω) b m (hω.mp hh)).exists
      exact mem_iUnion.mpr ⟨n, hn⟩
  have ht : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 (μ A)) := by
    rw [← measure_congr he]
    exact tendsto_measure_iUnion_atTop hmono
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top μ A)).tendsto.comp ht
  have hs : Tendsto (fun n ↦ 1 - μ.real (E n)) atTop (𝓝 (1 - μ.real A)) :=
    tendsto_const_nhds.sub hr
  have heq (n : ℕ) : μ.real {ω | ¬sampledQuorum ν (S n) (f ω) b m} = 1 - μ.real (E n) := by
    change μ.real (E n)ᶜ = _
    rw [measureReal_compl (sampledQuorum_measurable ν (S n) f hf b m), probReal_univ]
  simp_rw [heq]
  exact hs

end
end MindFormal.A699Shared
