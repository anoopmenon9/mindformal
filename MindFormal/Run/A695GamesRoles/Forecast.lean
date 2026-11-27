import MindFormal.Tools.A695GamesRoles.Probe
import MindFormal.Run.A678NativeEncounter.Encounter
import MindFormal.Run.A678NativeRoles.Performance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeEncounter
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {Pending History Mark : Type*}
  [MeasurableSpace Pending] [MeasurableSpace History]
  [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]

/-- The probe kernel is computed from the entire native encounter. Free
conditioning is part of the probe; performance continues to score actual
primary deliveries with its independently declared finite instrument. -/
def CommonProbeLaw
    (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark)) : Prop :=
  NativeBinding E D.pending D.history D.entry D.exit D.marks
    D.entryBefore D.deadlineClosed ∧
  D.kernel E ∘ₘ μ.map (D.enter E) = μ.map (D.record E) ∧
  (∀ (π : Measure (Instrument.Entering (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
        (Pending := Pending) (History := History))) [IsProbabilityMeasure π]
      (free reply : Set (OfferRecord A N n V Λ Mark)),
    MeasurableSet free → MeasurableSet reply →
    (∀ᵐ x ∂π, (D.kernel E x) free ≠ 0) →
    ∀ (hL hC : Instrument.Entering (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
        (Pending := Pending) (History := History) → ℝ),
      Measurable hL → Measurable hC →
      (∀ x, hL x ∈ Icc (0:ℝ) 1) → (∀ x, hC x ∈ Icc (0:ℝ) 1) →
      ((∫ x, (∫ r, squaredLoss reply (hL x) r ∂cond (D.kernel E x) free) ∂π) -
        (∫ x, (∫ r, squaredLoss reply (hC x) r ∂cond (D.kernel E x) free) ∂π) =
        ∫ x, ((hL x-freeProbability (D.kernel E) free reply x)^2 -
          (hC x-freeProbability (D.kernel E) free reply x)^2) ∂π) ∧
      ((∫ x, (∫ r, squaredLoss reply (hC x) r ∂cond (D.kernel E x) free) ∂π) <
        (∫ x, (∫ r, squaredLoss reply (hL x) r ∂cond (D.kernel E x) free) ∂π) ↔
        0 < ∫ x, ((hL x-freeProbability (D.kernel E) free reply x)^2 -
          (hC x-freeProbability (D.kernel E) free reply x)^2) ∂π)) ∧
  (∀ {X : Type*} [MeasurableSpace X]
      (p : A678NativeRoles.Protocol (Ω := Ω) (A := A) (N := N) (n := n)
        (V := V) (Λ := Λ) (X := X)) (S : A678NativeRoles.PrimaryReturn A N n V Λ),
    Measurable (fun ω ↦ S.raw E (A678NativeRoles.actualRecord E p ω)) →
    NativeBinding E D.pending D.history p.entry p.exit
      (fun ω ↦ S.raw E (A678NativeRoles.actualRecord E p ω)) p.entryBefore p.deadlineClosed)

theorem common_probe_law (floor : FloorOnly E)
    (D : Instrument (Ω := Ω) (Pending := Pending) (History := History) (Mark := Mark)) :
    CommonProbeLaw E D := by
  refine ⟨D.binding E floor, D.marginal E floor, ?_, ?_⟩
  · intro π _ free reply hf hr hfree hL hC hmL hmC hbL hbC
    have h := common_probe_integrated (D.kernel E) π hf hr hfree hmL hmC hbL hbC
    exact ⟨h, by rw [← h]; exact (sub_pos).symm⟩
  · intro X _ p S hs
    exact native_binding E D.pending D.history p.entry p.exit
      (fun ω ↦ S.raw E (A678NativeRoles.actualRecord E p ω)) p.entryBefore p.deadlineClosed
      floor D.pending_measurable D.history_measurable p.entry_measurable p.exit_measurable hs

end
end MindFormal.A695GamesRoles
