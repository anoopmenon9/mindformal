import MindTag
import MindFormal.Chapters.Ch19.ProjectedGroup

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory ProjectedHistory ProjectedGroup
open scoped NNReal BigOperators
variable {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A] [Fintype J]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a,Fintype (T a)] [∀ a,Fintype (Λ a)]

/-- Same-loading constructed communication protocols share their original member innovations, including every coordinate and both endpoints. The common ground and additive loading are the printed matching holds; no event or equality of actual paths is assumed. -/
@[clause "23.10" 33]
theorem result_23_10_33_L645 (E E' : AdmittedGroup Ω A N n T Λ J)
    (hg : E'.ground = E.ground)
    (hl : ∀ a, (E'.constant a).matrix = (E.constant a).matrix) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a s t c,
      (memberRun E ω a).driver t c - (memberRun E ω a).driver s c =
        (memberRun E' ω a).driver t c - (memberRun E' ω a).driver s c := by
  exact ProjectedGroup.matched_protocols E E' hg hl

/-- Each constructed group member retains exactly its exponential receiver-dose fraction when the full projected forcing and original projected loading vanish. Every native gain, value, trace, clock and act return remains in the constructed group. -/
@[clause "23.10" 34]
theorem result_23_10_34_L645 (E : AdmittedGroup Ω A N n T Λ J)
    (D : A → Type*) [∀ a, Finite (D a)] (b : ∀ a, D a → Fin (N a) → ℝ)
    (hl : ∀ a i d j, loading E a i (b a d) j = 0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a i t, 0 ≤ t →
      (∀ s ∈ Icc 0 t, vectorForcing (memberRun E ω a) i (b a) s = 0) →
      vector (memberRun E ω a) i (b a) t =
        doseRetention (loss (memberRun E ω a) i) t • vector (memberRun E ω a) i (b a) 0 := by
  exact ProjectedGroup.zero_transverse_retention E D b hl

/-- The exact receiver-dose factor compares two actual constructed protocols with the printed zero transverse forcing/loading and equal entering contrast. It includes zero contrast and uses neither division nor a message-count inference. -/
@[clause "23.10" 35]
theorem result_23_10_35_L645 (E E' : AdmittedGroup Ω A N n T Λ J)
    (hg : E'.ground = E.ground) (D : A → Type*) [∀ a, Finite (D a)]
    (b : ∀ a, D a → Fin (N a) → ℝ)
    (hl : ∀ a i d j, loading E a i (b a d) j = 0)
    (hl' : ∀ a i d j, loading E' a i (b a d) j = 0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a i t, 0 ≤ t →
      (∀ s ∈ Icc 0 t, vectorForcing (memberRun E ω a) i (b a) s = 0) →
      (∀ s ∈ Icc 0 t, vectorForcing (memberRun E' ω a) i (b a) s = 0) →
      vector (memberRun E' ω a) i (b a) 0 = vector (memberRun E ω a) i (b a) 0 →
      vector (memberRun E' ω a) i (b a) t =
        Real.exp (-((∫ s in (0:ℝ)..t, loss (memberRun E' ω a) i s) -
          ∫ s in (0:ℝ)..t, loss (memberRun E ω a) i s)) •
            vector (memberRun E ω a) i (b a) t := by
  exact ProjectedGroup.zero_transverse_two_protocols E E' hg D b hl hl'

end
end MindFormal.A641Awareness
