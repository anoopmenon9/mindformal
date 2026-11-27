import MindTag
import MindFormal.Run.A641Awareness.Signs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory GivenCompleteHistory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype D]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)

/-- A partial external alignment is charged only on its declared domain.
Injection is required on that domain, not on unused external labels. -/
theorem partial_union_count (domain : A → Finset D)
    (χ : (a : A) → D → Fin (N a)) (hinj : ∀ a,Set.InjOn (χ a) (domain a))
    (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) :
    (Finset.univ.filter (fun d ↦ ∃ a,d ∈ domain a ∧
      bar a ≤ activity r a t ω (χ a d))).card ≤
      ∑ a,(Finset.univ.filter (fun i ↦ bar a ≤ activity r a t ω i)).card := by
  let labels (a : A) := Finset.univ.filter (fun d ↦ d ∈ domain a ∧
    bar a ≤ activity r a t ω (χ a d))
  have he : Finset.univ.filter (fun d ↦ ∃ a,d ∈ domain a ∧
      bar a ≤ activity r a t ω (χ a d))=Finset.univ.biUnion labels := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,labels]
  rw [he]
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro a _
  apply Finset.card_le_card_of_injOn (χ a)
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.2⟩
  · intro d hd e he hde
    exact hinj a (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp he).2.1 hde

/-- AS1's aligned counts are counts of actual activities in each native
recipient. A fixed common label set injects into every member's aware set;
the union is bounded by the sum, without identifying member pools. -/
@[clause "23.6" 57]
theorem result_23_6_57_L645
    (χ : (a : A) → D → Fin (N a)) (hinj : ∀ a,Function.Injective (χ a))
    (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) :
    (∀ a,(Finset.univ.filter (fun d ↦ ∀ b,bar b ≤ activity r b t ω (χ b d))).card ≤
      (Finset.univ.filter (fun i ↦ bar a ≤ activity r a t ω i)).card) ∧
    (Finset.univ.filter (fun d ↦ ∃ a,bar a ≤ activity r a t ω (χ a d))).card ≤
      ∑ a,(Finset.univ.filter (fun i ↦ bar a ≤ activity r a t ω i)).card := by
  constructor
  · intro a
    apply Finset.card_le_card_of_injOn (χ a)
    · intro d hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2 a⟩
    · exact (hinj a).injOn
  · simpa only [Finset.mem_univ,true_and] using
      partial_union_count r (fun _ ↦ Finset.univ) χ (fun a ↦ (hinj a).injOn) bar t ω

/-- AS1's partial-domain union bound, retaining every declared valid
label and requiring injectivity only where that label is represented. -/
@[clause "23.6" 64]
theorem result_23_6_64_L645 (domain : A → Finset D)
    (χ : (a : A) → D → Fin (N a)) (hinj : ∀ a,Set.InjOn (χ a) (domain a))
    (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) :
    (Finset.univ.filter (fun d ↦ ∃ a,d ∈ domain a ∧
      bar a ≤ activity r a t ω (χ a d))).card ≤
      ∑ a,(Finset.univ.filter (fun i ↦ bar a ≤ activity r a t ω i)).card :=
  partial_union_count r domain χ hinj bar t ω

end
end MindFormal.A641Awareness
