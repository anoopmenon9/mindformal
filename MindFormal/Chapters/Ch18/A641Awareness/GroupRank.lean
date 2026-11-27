import MindTag
import MindFormal.Run.A641Awareness.MeanRows
import MindFormal.Tools.A641Awareness.StackRank

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory GroupsWorld GivenCompleteHistory Module Submodule Set
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (hB:=hB))

def groupMeanPresence {C : Type*} (column : (a : A) → C → Fin (N a))
    (H : ℝ≥0) (ω : Ω) (a : A) (j : C) : ℝ :=
  timeMean H (meanPresence E a ω (column a j))

def groupMeanMultiplier {R : A → Type*} (row : (a : A) → R a → Fin (N a))
    (H : ℝ≥0) (ω : Ω) (a : A) (r : R a) : ℝ :=
  timeMean H (meanForce E a ω (row a r))/timeMean H (loss E a ω (row a r))

/-- (2.6)'s principal geometry for the actual finite coupled group on a
declared aligned column instrument. Each coefficient is the complete
native mean force divided by its own receiving exposure, and each member
retains its own mean presence. C: rank is bounded by their span and then
by headcount; collinear directions give rank at most one, and independent
directions with a nonzero counted multiplier per member attain headcount.
This is the reference term of the native finite-history identity, not a
claim that covariance/endpoint/innovation remainders vanish or that the
stack is available to a recipient as an acquired decoder. -/
@[clause "19.30" 6]
theorem result_19_30_6_L645 {C : Type*} [Fintype C]
    {R : A → Type*} [∀ a,Finite (R a)]
    (column : (a : A) → C → Fin (N a)) (row : (a : A) → R a → Fin (N a))
    (H : ℝ≥0) (ω : Ω) :
    let p := groupMeanPresence E column H ω
    let χ := groupMeanMultiplier E row H ω
    ((stackedPrincipal p χ).rank ≤ finrank ℝ (span ℝ (range p)) ∧
      finrank ℝ (span ℝ (range p)) ≤ Fintype.card A) ∧
    (∀ (v : C → ℝ) (scale : A → ℝ),(∀ a,p a=scale a • v) → (stackedPrincipal p χ).rank ≤ 1) ∧
    (LinearIndependent ℝ p → (∀ a,∃ r,χ a r ≠ 0) →
      (stackedPrincipal p χ).rank=Fintype.card A) :=
  ⟨stackedPrincipal_rank _ _,fun v scale hp ↦ stackedPrincipal_one_direction _ _ v scale hp,
    fun hp hχ ↦ stackedPrincipal_independent _ _ hp hχ⟩

end
end MindFormal.A641Awareness
