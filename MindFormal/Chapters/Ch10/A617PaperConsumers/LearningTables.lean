import MindFormal.Chapters.Ch10.A617PaperConsumers.Profiles

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def learningTable (stage : Fin 3) (w : List (Fin 2)) (i : Fin 2) : Bool :=
  if stage = 1 then !w.isEmpty else w.getLast? == some i

def learningProbability
    (E : Fin 3 → List (Fin 2) → StateExperiment Ω N n T Λ J)
    (H : Fin 3 → List (Fin 2) → ℝ) (α : ℝ) (letter : Fin 2 → Fin N)
    (stage : Fin 3) (w : List (Fin 2)) (i : Fin 2) : ℝ :=
  (E stage w).ground.μ.real {ω | α ≤ ((E stage w).supportHistory ω).x (H stage w) (letter i)}

def learningMajority
    (E : Fin 3 → List (Fin 2) → StateExperiment Ω N n T Λ J)
    (H : Fin 3 → List (Fin 2) → ℝ) (α : ℝ) (letter : Fin 2 → Fin N)
    (stage : Fin 3) (w : List (Fin 2)) (i : Fin 2) : Bool :=
  decide ((1 / 2 : ℝ) < learningProbability E H α letter stage w i)

theorem joint_table_marginal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good A : Set Ω) (hg : MeasurableSet good) (hp : (99 / 100 : ℝ) < μ.real good)
    (b : Bool) (hread : ∀ ω ∈ good, (ω ∈ A ↔ b = true)) :
    (b = true → (99 / 100 : ℝ) < μ.real A) ∧
      (b = false → μ.real A < (1 / 100 : ℝ)) ∧ decide ((1 / 2 : ℝ) < μ.real A) = b := by
  have hc := probReal_add_probReal_compl (μ := μ) hg
  cases b
  · have hs : A ⊆ goodᶜ := by
      intro ω hA hgood
      have hh := (hread ω hgood).mp hA
      simp at hh
    have hm : μ.real A ≤ μ.real goodᶜ := measureReal_mono hs
    refine ⟨by simp, fun _ ↦ by linarith, ?_⟩
    exact decide_eq_false (by linarith)
  · have hs : good ⊆ A := fun ω hω ↦ (hread ω hω).mpr rfl
    have hm : μ.real good ≤ μ.real A := measureReal_mono hs
    refine ⟨fun _ ↦ hp.trans_le hm, by simp, ?_⟩
    exact decide_eq_true (by linarith)

/-- 06.26.6. P: all forty-five actual native word histories (three
preparations, fifteen words) with the same declared two-letter awareness
read. H: the source's single joint table event of probability strictly above
.99; no independence of histories or verdicts is assumed. C: each true
cell has marginal probability >.99, each false cell <.01, every marginal
majority bit equals its table cell, and the three complete majority profiles
are 0101,1111,0101. This conditional implication neither assumes nor proves
the acquisition/existence claim of .1–.5; that separate event remains owed. -/
@[clause "06.26" 6]
theorem result_06_26_6_L622
    (E : Fin 3 → List (Fin 2) → StateExperiment Ω N n T Λ J)
    (H : Fin 3 → List (Fin 2) → ℝ) (α : ℝ) (letter : Fin 2 → Fin N)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hground : ∀ stage w, (E stage w).ground.μ = μ)
    (good : Set Ω) (hg : MeasurableSet good) (hp : (99 / 100 : ℝ) < μ.real good)
    (htable : ∀ ω ∈ good, ∀ stage w, w ∈ binaryBattery 3 → ∀ i,
      (α ≤ ((E stage w).supportHistory ω).x (H stage w) (letter i) ↔
        learningTable stage w i = true)) :
    (∀ stage w, w ∈ binaryBattery 3 → ∀ i,
      (learningTable stage w i = true →
        (99 / 100 : ℝ) < learningProbability E H α letter stage w i) ∧
      (learningTable stage w i = false →
        learningProbability E H α letter stage w i < (1 / 100 : ℝ)) ∧
      learningMajority E H α letter stage w i = learningTable stage w i) ∧
    binaryProfile (learningMajority E H α letter 0) = 5 ∧
    binaryProfile (learningMajority E H α letter 1) = 15 ∧
    binaryProfile (learningMajority E H α letter 2) = 5 := by
  have hm stage w (hw : w ∈ binaryBattery 3) i :
      (learningTable stage w i = true →
        (99 / 100 : ℝ) < learningProbability E H α letter stage w i) ∧
      (learningTable stage w i = false →
        learningProbability E H α letter stage w i < (1 / 100 : ℝ)) ∧
      learningMajority E H α letter stage w i = learningTable stage w i := by
    unfold learningMajority learningProbability
    rw [hground]
    exact joint_table_marginal μ good _ hg hp _ (fun ω hω ↦ htable ω hω stage w hw i)
  refine ⟨hm, ?_, ?_, ?_⟩ <;>
    rw [A595Paper.binaryProfile_congr _ _ (fun w hw i ↦ (hm _ w hw i).2.2)]
  · simpa [learningTable] using formation_tables.1
  · simpa [learningTable] using formation_tables.2
  · simpa [learningTable] using formation_tables.1

end
end MindFormal.A617PaperConsumers
