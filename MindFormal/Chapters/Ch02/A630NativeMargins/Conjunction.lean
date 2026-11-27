import MindFormal.Run.A630NativeMargins.Corridor
import MindTag

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A678NativeEncounter
open scoped NNReal

variable {Ω A J K : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- RP12's common-event conjunction rule without a restriction on the
number of protected comparisons. The printed complete native corridor
budget derives a measurable event of the stated probability on which
every positive reference margin survives its four verified activity,
value, output and attention errors. This measurable certificate lies
inside the full conjunction even when the index set is uncountable.
The full writers, original noise, input, focus and physical zero floor
remain present; the failure probability is charged once.
Supplied proof steps: none. -/
@[clause "02.20" 4]
theorem result_02_20_4_conjunction_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0} (C : CorridorBudget E H)
    (F : K → MarginView (N := N) (n := n) (V := V) H → ℝ)
    (Lx Lv Lo Ly : K → ℝ)
    (sensitivity : ∀ k, MarginSensitivity (F k) (Lx k) (Lv k) (Lo k) (Ly k))
    (margin : ∀ ω ∈ C.inputEnclosure, ∀ k,
      Lx k * C.error + Lv k * C.error + Lo k * C.scoreError false +
        Ly k * C.scoreError true < F k (stateView E (C.reference.path ω))) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - C.failure ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, 0 < F k (stateView E (groupPath E H ω)) := by
  refine ⟨C.good,C.good_measurable,C.good_mass,?_⟩
  intro ω hω k
  have hs := (abs_le.mp (sensitivity k _ _ C.error C.error
    (C.scoreError false) (C.scoreError true) C.error_nonneg C.error_nonneg
      (C.scoreError_nonneg false) (C.scoreError_nonneg true) (C.good_close hω))).1
  have hm := margin ω (C.good_subset hω) k
  linarith

end
end MindFormal.A630NativeMargins
