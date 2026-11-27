import MindFormal.Chapters.Ch17.A640Standards.FiniteAgreement
import MindFormal.Run.A640Standards.CompletionDistance
import MindFormal.Tools.A640Standards.NashModulus

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*}
  (decode : (i : A) → Fin (N i) → Option (C i))

/-- The missing-act price is computed from the actual joint record law.
Completion tests the free flag and every menu. Its raw finite parent mark
keeps absent and off-menu native outputs distinct. Arbitrary subsequent
finite decoding, including a distinct missing label, contracts the cost. -/
@[clause "19.62" 4]
theorem result_missing_charge_19_62_4_L641 {D : Type*} [Fintype D]
    (positive : 0 < (p.kernel E ∘ₘ π).real (p.completeRecords decode))
    (read : NativeMark A N Unit → D) :
    MarkError.tv
      (MarkError.push (choiceMass (p.kernel E ∘ₘ π) p.actRead) read)
      (MarkError.push (choiceMass (p.completedMeasure E π decode) p.actRead) read) ≤
        1 - (p.kernel E ∘ₘ π).real (p.completeRecords decode) := by
  let ok (m : NativeMark A N Unit) : Bool :=
    m.1 && decide (∀ i, EncounterProtocol.menuRead decode m i ≠ none)
  have he : CompletionMass.completeEvent p.actRead ok = p.completeRecords decode := by
    ext r
    simp only [CompletionMass.completeEvent, EncounterProtocol.completeRecords,
      mem_preimage, mem_ofPred_eq, ok, Bool.and_eq_true, decide_eq_true_eq]
  have hb := CompletionMass.actual_distance (p.kernel E ∘ₘ π) p.actRead
    p.actRead_measurable ok (by simpa only [he] using positive) read
  simpa only [he, EncounterProtocol.completedMeasure] using hb

/-- The finite game's distance modulus is derived and positive at each
positive tolerance. It is not a supplied equilibrium-distance bound. -/
@[clause "19.62" 4]
theorem result_positive_modulus_19_62_4_L641 {I : Type*} [Fintype I] [Nonempty I]
    {D : I → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (u : I → ((i : I) → D i) → ℝ) {h : ℝ} (hh : 0 < h) :
    0 < MenuGames.Law.regretModulus u h :=
  MenuGames.Law.regretModulus_positive u hh

end
end MindFormal.A640Standards
