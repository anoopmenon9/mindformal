import MindFormal.Example.A617Choice.TrainingChoiceNumbers
import MindFormal.Example.A617Choice.TrainingChoicePrefix

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
noncomputable section
open Set MeasureTheory A617Judgment
open scoped NNReal
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}
  {A σstar Qu δ tol bmin p : ℝ} {query : ℝ≥0}
  (C : ChoicePlan A z b σstar Qu δ tol bmin p query)
  {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
  (clock : ClockSource B C.clockRate C.clockLaw)

def MenuWorks (j : J) (bg : ℝ) (offered : Fin d → Bool) (w : Fin d) : Prop :=
  let u := menuInput C.σ σstar C.recipe.ε bg offered
  ∃ hu : 0 ≤ u,
    (∀ ω, ((C.queryExperiment B hB clock j u hu).supportHistory ω).state 0 = 0) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - p ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        C.Acquired j ((C.queryExperiment B hB clock j u hu).supportHistory ω) ∧
          C.Wins B hB clock j u hu w ω

theorem menu_works (hσstar : 0 < σstar) (j : J) (bg : ℝ) (hbg : 0 ≤ bg)
    (offered : Fin d → Bool) (hz : ∀ i, 0 ≤ z j i)
    (hQu : 1 ≤ Qu) (hbgQ : bg / C.recipe.ε ≤ Qu)
    (hbmin : ∀ i, bmin ≤ b j i) (htol : ∀ i, tol ≤ b j i)
    (w : Fin d)
    (hdeadline : b j w + tol < held 1 (menuTarget A σstar (z j) bg offered w) query)
    (hpair : ∀ i, i ≠ w → 0 < menuTarget A σstar (z j) bg offered i →
      (b j w + tol) * menuTarget A σstar (z j) bg offered i <
        (b j i - tol) * menuTarget A σstar (z j) bg offered w) :
    C.MenuWorks B hB clock j bg offered w := by
  exact ⟨_, C.query_event B hB clock hσstar j bg hbg offered hz hQu hbgQ hbmin htol
    w hdeadline hpair⟩

def PairedWorks (j : J) (bg : Fin 2 → ℝ) (offered : Fin 2 → Fin d → Bool)
    (winner : Fin 2 → Fin d) : Prop :=
  let u := fun m ↦ menuInput C.σ σstar C.recipe.ε (bg m) (offered m)
  ∃ hu : ∀ m, 0 ≤ u m,
    (∀ m ω, ((C.queryExperiment B hB clock j (u m) (hu m)).supportHistory ω).state 0 = 0) ∧
    (∀ m, C.MenuWorks B hB clock j (bg m) (offered m) (winner m)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 * p ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0 : ℝ) C.horizon,
          ((C.queryExperiment B hB clock j (u 0) (hu 0)).supportHistory ω).state t =
            ((C.queryExperiment B hB clock j (u 1) (hu 1)).supportHistory ω).state t) ∧
        ∀ m, C.Acquired j
            ((C.queryExperiment B hB clock j (u m) (hu m)).supportHistory ω) ∧
          C.Wins B hB clock j (u m) (hu m) (winner m) ω

/-- The same preparation supports both counterfactual menu reads. The
shared preparation, both complete native winner events and their union bill
are derived here. No histories are reset or supplied as desired data. -/
theorem paired_works (j : J) (bg : Fin 2 → ℝ) (offered : Fin 2 → Fin d → Bool)
    (winner : Fin 2 → Fin d)
    (hmenu : ∀ m, C.MenuWorks B hB clock j (bg m) (offered m) (winner m)) :
    C.PairedWorks B hB clock j bg offered winner := by
  obtain ⟨h0, hz0, S, hS, hμS, hs⟩ := hmenu 0
  obtain ⟨h1, hz1, T, hT, hμT, ht⟩ := hmenu 1
  let u := fun m ↦ menuInput C.σ σstar C.recipe.ε (bg m) (offered m)
  let hu : ∀ m : Fin 2, 0 ≤ u m := by
    intro m
    fin_cases m
    · exact h0
    · exact h1
  let := B.probability
  have hmass : 1 - 2 * p ≤ B.μ.real (S ∩ T) := by
    apply le_trans ?_ (pair_event_mass B.μ S T hS hT hμS hμT)
    linarith [min_le_right (1 : ℝ) (p + p)]
  obtain ⟨good, hm, he, hg⟩ := event_restrict_ae B.μ
    (fun s hn ↦ B.filtration.le 0 _ (hB s hn)) (S ∩ T) (hS.inter hT)
    _ (C.query_prefix B hB clock j (u 0) (u 1) (hu 0) (hu 1))
  refine ⟨hu, ?_, hmenu, good, hm, ?_, ?_⟩
  · intro m ω
    fin_cases m
    · exact hz0 ω
    · exact hz1 ω
  · rw [he]
    exact hmass
  · intro ω hω
    have hh := hg ω hω
    refine ⟨hh.2, ?_⟩
    intro m
    fin_cases m
    · exact hs ω hh.1.1
    · exact ht ω hh.1.2

end
end MindFormal.A617Choice.TrainingFamily.General.ChoicePlan
