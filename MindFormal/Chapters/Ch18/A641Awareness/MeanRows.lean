import MindTag
import MindFormal.Run.A641Awareness.MeanRows

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- 19.30 (2.1). P: the given full native continuation and the original
finite source domain. H: no physical W regulator, positive mean receiving
exposure and the printed finite product integrals. C: the entire averaged
bank has one common presence direction plus both complete covariances,
endpoint change and actual original innovation increment. Each finite
horizon uses an original stopping window covering it; no mean-zero passage
is needed for this pathwise identity. Columns may be restricted afterwards;
all unmonitored columns remain in F_i's prediction error. -/
@[clause "19.30" 1]
theorem result_19_30_1_L645
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,
      H ≤ (E.equations.window k).time ω ∧ ∀ a (i : Fin (N a)),
      0 < timeMean H (loss E a ω i) →
      (∀ j,IntervalIntegrable (fun t ↦ meanForce E a ω i t*meanPresence E a ω j t)
        volume 0 H) →
      (∀ j,IntervalIntegrable (fun t ↦ loss E a ω i t*meanWeight E a ω i j t)
        volume 0 H) → ∀ j,
      timeMean H (meanWeight E a ω i j)=
        timeMean H (meanForce E a ω i)/timeMean H (loss E a ω i)*
          timeMean H (meanPresence E a ω j)+
        (timeCov H (meanForce E a ω i) (meanPresence E a ω j)-
          timeCov H (loss E a ω i) (meanWeight E a ω i j)-
          (meanWeight E a ω i j H-meanWeight E a ω i j 0)/H+
          (innovation E k a (.inl (i,j)) ω H-innovation E k a (.inl (i,j)) ω 0)/H)/
            timeMean H (loss E a ω i) := finite_mean_rows E lower upper

end
end MindFormal.A641Awareness
