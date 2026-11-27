import MindFormal.Chapters.Ch07Concepts.FiniteProtocols
import Mathlib.Probability.Independence.Basic
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Finite continuation events keep the actual criterion streak. The
independence below is a condition on received displays, never on native acts. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- VN3.6's probability of n successive A displays from the declared
independent balanced received stream. The statement includes n=1, rather
than silently replacing every charged streak by a fresh streak. -/
theorem balanced_prefix_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (display : Fin n → Ω → Bool)
    (independent : iIndepFun display μ)
    (balanced : ∀ j, μ {z | display j z=true} = ENNReal.ofReal (1/2:ℝ)) :
    μ.real {z | ∀ j, display j z=true} = (1/2:ℝ)^n := by
  have h := independent.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ ↦ ({true}:Set Bool)) (fun _ _ ↦ measurableSet_singleton true)
  have he : (⋂ j ∈ (Finset.univ : Finset (Fin n)), display j ⁻¹' ({true}:Set Bool)) =
      {z | ∀ j, display j z=true} := by ext z; simp
  rw [he] at h
  have heach j : μ (display j ⁻¹' ({true}:Set Bool)) = ENNReal.ofReal (1/2:ℝ) := balanced j
  simp only [heach,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [Measure.real,h,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num)]

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Both bounds of a criterion predicate follow from the finite native
record. Preparation and the whole evolving return history are shared with
the source margins; no conditional success chance is supplied. -/
theorem native_criterion_probability (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu=0) {K : ℕ}
    (label : Ω → Fin K → Fin N) (lo hi : Ω → Fin K → ℝ)
    (w : ∀ z ∈ C.run.good, ∀ q,
      LearningWindowMargins C.run z (label z q) (lo z q) (hi z q))
    (initial : ∀ z (hz : z ∈ C.run.good) (h : 0<K), (w z hz ⟨0,h⟩).phase≤0)
    (next : ∀ z (hz : z ∈ C.run.good) (q : Fin K) (h : q.val+1<K),
      (w z hz ⟨q.val+1,h⟩).phase ≤ lo z q+C.run.data.pause false ∧
      hi z q+C.run.data.pause false ≤ hi z ⟨q.val+1,h⟩)
    (event : Ω → (Fin K → Fin N ⊕ Unit) → Prop) :
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    |C.run.data.μ.real {z | event z ((consecutivePlan C.run K label lo hi).observed z)}-
      C.run.data.μ.real {z | event z ((consecutivePlan C.run K label lo hi).label z)}| ≤
        C.control.failure := by
  obtain ⟨_,_,hown,_⟩ := C.own_tube hC hu
  exact ⟨hown,finite_event_error C.run _
    (consecutivePlan_margins C.run label lo hi w initial next) event⟩

end
end MindFormal.Concepts
