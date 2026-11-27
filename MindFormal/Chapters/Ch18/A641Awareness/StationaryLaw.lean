import MindTag
import MindFormal.Run.A641Awareness.Signs

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J)

/-- AS1 §4. P: the selected stationary augmented law pi, including any
stream memory, unfinished pulse and release clocks. H: its actual
realization Z and measurable activity projection X. C: every aware-set
probability is exactly the displayed measurable projection of pi.
Invariant-law existence, uniqueness and attraction are not asserted. -/
@[clause "23.6" 56]
theorem result_23_6_56_L645 {Aug : Type*} [MeasurableSpace Aug]
    (π : Measure Aug) (Z : ℝ≥0 → Ω → Aug)
    (hZ : ∀ t,Measurable (Z t)) (stationary : ∀ t,μ.map (Z t)=π)
    (a : A) (X : Aug → Fin (N a) → ℝ) (hX : ∀ i,Measurable (fun z ↦ X z i))
    (actual : ∀ t ω i,activity r a t ω i=X (Z t ω) i)
    (bar : ℝ) (t : ℝ≥0) (S : Finset (Fin (N a))) :
    μ {ω | ∀ i, (i∈S → bar ≤ activity r a t ω i) ∧
      (i∉S → activity r a t ω i < bar)} =
    π {z | ∀ i,(i∈S → bar ≤ X z i) ∧ (i∉S → X z i < bar)} := by
  classical
  have hm : MeasurableSet {z | ∀ i,(i∈S → bar ≤ X z i) ∧ (i∉S → X z i < bar)} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i∈S
    · simpa only [hi,true_implies,not_true_eq_false,false_implies,and_true] using
        measurableSet_le measurable_const (hX i)
    · simpa only [hi,false_implies,not_false_eq_true,true_implies,true_and] using
        measurableSet_lt (hX i) measurable_const
  rw [← stationary t,Measure.map_apply (hZ t) hm]
  congr 1
  ext ω
  simp only [mem_preimage,mem_ofPred_eq,actual]

end
end MindFormal.A641Awareness
