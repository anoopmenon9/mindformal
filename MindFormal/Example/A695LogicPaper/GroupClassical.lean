import MindFormal.Example.A695LogicPaper.GroupLive

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.EpisodeFamily
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {G J : ℕ} [NeZero G] [NeZero J] {Ω : Type*} [MeasurableSpace Ω]

/-- The parameters are chosen once before the native ground and all
physical words. The acquired bank starts at zero; its finite statistics,
positive noises, continuing writers, and live perturbation are constructed.
Only the primitive episode clock realization is supplied. -/
theorem finite_classical_family (m : ℕ) {failure : ℝ} (hf : 0 < failure) :
    ∃ A : Bank G J m (failure/(Fintype.card (Word G J m)+1)),
    ∃ ε : ℝ,∃ he : 0 < ε,∃ he1 : ε < 1,
      2*ε < A.alpha/4 ∧ comparisonError A ε < min 1 (A.alpha/4) ∧
      ∀ (B : EquationGround Ω (Coord (G*J))) (hB : CompletedEquationGround B)
      (clock : ClockRealization B ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩
        ((generator (G := G) (J := J) A.fast_pos A.slow_pos).markLaw
          (A.fast+A.slow) (add_pos A.fast_pos A.slow_pos) (rate_cap A.fast_pos A.slow_pos))),
      ∃ S : Set Ω,MeasurableSet S ∧ 1-failure < B.μ.real S ∧
        (∀ ω ∈ S,∀ w : Word G J m,
          (∀ i,A.alpha ≤ mindActivity
            (((wordExperiment B hB A clock ε he he1 w).supportHistory ω).state
              (NativeRead.horizon A.C)) i ↔ entails (wordSet w : Set (Port G J)) i) ∧
          NativeTeaching B hB A clock ε he he1 w ω) ∧
        (failure < 1/2 → ∀ w : Word G J m,∀ i,
          ((1/2:ℝ) < B.μ.real {ω | A.alpha ≤ mindActivity
            (((wordExperiment B hB A clock ε he he1 w).supportHistory ω).state
              (NativeRead.horizon A.C)) i} ↔ entails (wordSet w : Set (Port G J)) i)) := by
  obtain ⟨A⟩ := bank_exists (G := G) (J := J) m
    (by positivity : 0 < failure/(Fintype.card (Word G J m)+1))
  obtain ⟨ε,he,he1,he2,herr⟩ := live_parameter A
  refine ⟨A,ε,he,he1,he2,herr,?_⟩
  intro B hB clock
  let := B.probability
  obtain ⟨S,hSm,hSp,hS⟩ := live_battery B hB A clock ε he he1 he2 herr
  have hn : (0:ℝ) ≤ Fintype.card (Word G J m) := Nat.cast_nonneg _
  have hp := mul_le_mul_of_nonneg_left A.price.le hn
  have hratio : (Fintype.card (Word G J m):ℝ)*
      (failure/(Fintype.card (Word G J m)+1)) < failure := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hm : 1-failure < B.μ.real S := by linarith
  refine ⟨S,hSm,hm,hS,?_⟩
  intro hhalf w i
  exact majority_on_event B.μ S hSm (by linarith) _ _ (fun ω hω ↦ (hS ω hω w).1 i)

end
end MindFormal.A695LogicPaper.Grouped
