import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Simulation
import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Focus
import MindFormal.Tools.A630PaperPrograms.Certificates

set_option linter.style.header false

namespace MindFormal.A630TM2
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]

/-- The neural member, alphabet, sensory intensity, native release and
positive amplitude are fixed before quantifying over finite run lengths. -/
theorem native_local_event
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧
      (1 - failurePrice (viewCount Γ)) ^ count ≤ ground.μ.real good ∧
      ∀ ω ∈ good,
        let G := (paperExperiment ground complete H v initial start table).supportHistory ω
        (∀ k ≤ count, Ready (viewCount Γ) G k) ∧
        (∀ k ≤ count, ((G.native H false).search k).event =
          some ((k : ℝ), controlledLabel initial start table k)) ∧
        (∀ k < count, ReportRead G ((k : ℝ) + 1)
          (viewPort (controlledTape initial start table k).view)) ∧
        (∀ k ≤ count, historyState initial (portCommand start table)
          (nativePrefixHistory (G.native H false) (k + 1)) =
            controlledTape initial start table k) ∧
        (∀ k < count, Quiet (viewCount Γ) G k) ∧
        (paperExperiment ground complete H v initial start table).own.data.toPhysicalNoiseData.Good
          ω := by
  let E := paperExperiment ground complete H v initial start table
  obtain ⟨good, hm, hp, hg⟩ := prefix_noise (viewCount Γ) E rfl count hH
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  have hs := native_local_simulation ground complete H v initial start table count hH ω
    (hg ω hω).1 (hg ω hω).2
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, (fun k hk ↦
    quiet_of_no_excursion (viewCount Γ) E (fun _ ↦ (k : ℝ≥0)) ω (hg ω hω).1
      ((hg ω hω).2 k hk)), (hg ω hω).1⟩

/-- 25.10.3, TM2.7. P: the single admitted finite member and original
Brownian ground, with its amplitude chosen once under the printed design
bound (p_star=1/2), before any program or length. H: complete continuation.
C: every finite primitive prefix has the product and Jp bounds at this
same positive allowance. Full original-innovation certificates construct
the native word and re-entry, without assuming independent operation
errors. Values and both races remain live. This is an upper certificate
bill, not terminal error after repair or unlimited fixed-member accuracy. -/
@[clause "25.10" 3]
theorem result_25_10_3_L635
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) :
    0 < fixedNoise (viewCount Γ) ∧ fixedNoise (viewCount Γ) ≤ designBound (viewCount Γ) ∧
    0 < failurePrice (viewCount Γ) ∧ failurePrice (viewCount Γ) < 1 / 2 ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      ground.μ.real goodᶜ ≤ 1 - (1 - failurePrice (viewCount Γ)) ^ count ∧
      1 - (1 - failurePrice (viewCount Γ)) ^ count ≤
        (count : ℝ) * failurePrice (viewCount Γ) ∧
      ∀ ω ∈ good,
        let G :=
          (paperExperiment ground complete (count + 1) v initial start table).supportHistory ω
        (∀ k ≤ count, Ready (viewCount Γ) G k) ∧
        (∀ k ≤ count, ((G.native (count + 1) false).search k).event =
          some ((k : ℝ), controlledLabel initial start table k)) ∧
        (∀ k ≤ count, historyState initial (portCommand start table)
          (nativePrefixHistory (G.native (count + 1) false) (k + 1)) =
            controlledTape initial start table k) := by
  let := ground.probability
  have hp := failure_price_bounds (viewCount Γ)
  obtain ⟨good, hm, hg, hs⟩ := native_local_event ground complete (count + 1) v initial start
    table count le_rfl
  refine ⟨fixed_noise_positive _, fixed_noise_design _, hp.1, hp.2, good, hm, ?_, ?_, ?_⟩
  · linarith [probReal_add_probReal_compl (μ := ground.μ) hm]
  · exact A630PaperPrograms.fixed_error_budget ⟨hp.1.le, by linarith [hp.2]⟩ count
  · intro ω hω
    exact ⟨(hs ω hω).1, (hs ω hω).2.1, (hs ω hω).2.2.2.1⟩

end
end MindFormal.A630TM2
