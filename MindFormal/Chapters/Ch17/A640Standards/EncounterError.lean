import MindTag
import MindFormal.Run.A640Standards.Encounter
import MindFormal.Tools.A640Standards.KernelError

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows A617Market Page KernelError
open scoped NNReal ENNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))

/-- Actual full encounter kernels are constructed from the native
experiment. Analytically justified reference rows and invariant measures
are the printed stationary approximation holds, not finite-tube conclusions.
The complete free flag is retained until conditional normalization. -/
@[clause "19.22" 44]
theorem result_19_22_44_L641
    (L : Kernel X X) [IsMarkovKernel L]
    (R : Kernel X (NativeMark A N Unit)) [IsMarkovKernel R]
    (P Q ν : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure ν] {ε δP δK : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (minor : ∀ x, ENNReal.ofReal ε • ν ≤ L x)
    (transitions : ∀ x, totalVariation (p.transition E x) (L x) ≤ δP)
    (marks : ∀ x, totalVariation (p.markKernel E x) (R x) ≤ δK)
    (hP : p.transition E ∘ₘ P = P) (hQ : L ∘ₘ Q = Q)
    (positive : min 1 (δP / ε + δK) < (R ∘ₘ Q).real {r | r.1=true}) :
    let actual := p.markKernel E ∘ₘ P
    let reference := R ∘ₘ Q
    let free : Set (NativeMark A N Unit) := {r | r.1=true}
    let Δ := min 1 (δP/ε+δK)
    let price := min 1 (2*Δ/(reference.real free-Δ))
    totalVariation P Q ≤ δP/ε ∧ totalVariation actual reference ≤ Δ ∧
      0 < actual.real free ∧
      totalVariation (ProbabilityTheory.cond actual free)
        (ProbabilityTheory.cond reference free) ≤ price ∧
      (∀ (event : Set (NativeMark A N Unit)), MeasurableSet event →
        |(ProbabilityTheory.cond actual free).real event-
          (ProbabilityTheory.cond reference free).real event| ≤ price) ∧
      (∀ (u v : NativeMark A N Unit → ℝ) (l r : ℝ), Measurable u → Measurable v →
        0 ≤ r → (∀ x, l ≤ u x ∧ u x ≤ l+r) → (∀ x, l ≤ v x ∧ v x ≤ l+r) →
        |((∫ x, u x ∂(ProbabilityTheory.cond actual free))-
          (∫ x, v x ∂(ProbabilityTheory.cond actual free)))-
          ((∫ x, u x ∂(ProbabilityTheory.cond reference free))-
          (∫ x, v x ∂(ProbabilityTheory.cond reference free)))| ≤ 2*r*price) ∧
      totalVariation (ProbabilityTheory.cond actual univ)
        (ProbabilityTheory.cond reference univ) ≤ Δ := by
  dsimp only
  have hi := invariant_error (p.transition E) L P Q ν hε hε1 minor transitions hP hQ
  have hm := mark_error (p.transition E) L (p.markKernel E) R P Q ν
    hε hε1 minor transitions marks hP hQ
  have hf : MeasurableSet {r : NativeMark A N Unit | r.1=true} :=
    measurable_fst (measurableSet_singleton true)
  have hc := conditioned_tv (p.markKernel E ∘ₘ P) (R ∘ₘ Q) _ hf hm positive
  have hp0 : (p.markKernel E ∘ₘ P) {r | r.1=true} ≠ 0 := by
    intro h
    simp [measureReal_def,h] at hc
  have hq0 : (R ∘ₘ Q) {r | r.1=true} ≠ 0 := by
    intro h
    have hn := (totalVariation_nonnegative (p.markKernel E ∘ₘ P) (R ∘ₘ Q)).trans hm
    rw [measureReal_def,h,ENNReal.toReal_zero] at positive
    exact (not_lt_of_ge hn) positive
  have := cond_isProbabilityMeasure hp0
  have := cond_isProbabilityMeasure hq0
  refine ⟨hi,hm,hc.1,hc.2,?_,?_,all_free _ _ hm⟩
  · intro event he
    exact ((totalVariation_attained _ _).2 event he).trans hc.2
  · intro u v l r hu hv hr bu bv
    exact incentive_error _ _ u v hu hv hr bu bv hc.2

end
end MindFormal.A640Standards
