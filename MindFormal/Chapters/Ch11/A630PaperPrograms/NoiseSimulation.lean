import MindFormal.Chapters.Ch11.A630PaperPrograms.NoiseFamily
import MindFormal.Chapters.Ch10.A595Paper.Simulation
import MindFormal.Run.A595Paper.Control

set_option linter.style.header false

/-! Native simulation of a fixed local paper table on one continuing run.
The complete certificate is a finite family of original-driver excursion
complements at native stopping cuts. The proof constructs the successful
native stream by induction; no command stream or row enclosure is an input. -/
namespace MindFormal.A630PaperPrograms.NoiseChoice
open MindFormal.A595Paper
noncomputable section
open Set MeasureTheory
open Logic.L82.Paper
open scoped NNReal

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
variable (σ : ℝ) (hσ : 0 < σ)

theorem native_local_simulation
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) (ω : Ω)
    (hg : let E := paperExperiment σ hσ ground complete H v initial start table
      E.own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ k < count, ω ∉
      (paperExperiment σ hσ ground complete H v initial start table).ownExcursion ordinaryCoordinate
        (ordinaryAllowance (preparedRowRadius (viewCount Γ)))
        (fun _ ↦ (k : ℝ≥0)) 1) :
    let G := (paperExperiment σ hσ ground complete H v initial start table).supportHistory ω
    (∀ k ≤ count, ((G.native H false).search k).event =
      some ((k : ℝ), controlledLabel initial start table k)) ∧
    (∀ k < count, ReportRead G ((k : ℝ) + 1)
      (viewPort (controlledTape initial start table k).view)) ∧
    (∀ k ≤ count, historyState initial (portCommand start table)
      (nativePrefixHistory (G.native H false) (k + 1)) = controlledTape initial start table k) := by
  let E := paperExperiment σ hσ ground complete H v initial start table
  let G := E.supportHistory ω
  let label := controlledLabel initial start table
  have hHr : (count : ℝ) + 1 ≤ H := by exact_mod_cast hH
  have hpause : G.pause false = 1 := rfl
  have hpaper (k : ℕ)
      (he : ∀ j ≤ k, ((G.native H false).search j).event = some ((j : ℝ), label j)) :
      historyState initial (portCommand start table)
        (nativePrefixHistory (G.native H false) (k + 1)) =
          controlledTape initial start table k := by
    rw [historyState_prefix (G.native H false) (k + 1)
      (fun j ↦ label j.val) (fun j ↦ (j.val : ℝ))
      (fun j ↦ he j.val (by have := j.isLt; omega)) initial (portCommand start table)]
    exact controlled_prefix initial start table k
  have aux : ∀ k ≤ count,
      Ready (viewCount Γ) G k ∧
      (∀ j ≤ k, ((G.native H false).search j).event = some ((j : ℝ), label j)) ∧
      ∀ j < k, ReportRead G ((j : ℝ) + 1)
        (viewPort (controlledTape initial start table j).view) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Nat.cast_zero] using
          paper_ready σ hσ ground complete H v initial start table ω
      · intro j hj
        have hj0 : j = 0 := by omega
        subst j
        simpa only [Nat.cast_zero, label, controlledLabel] using
          paper_initial_act σ hσ ground complete H v initial start table ω
      · intro j hj
        omega
    | succ k ih =>
      intro hk
      have hkc : k < count := by omega
      obtain ⟨entry, he, aware⟩ := ih (by omega)
      have hek := he k le_rfl
      have quiet := quiet_of_no_excursion (viewCount Γ) E (fun _ ↦ (k : ℝ≥0)) ω hg
        (hnoise k hkc)
      change Quiet (viewCount Γ) G (k : ℝ) at quiet
      have hkr : (k : ℝ) + 1 ≤ count := by exact_mod_cast hk
      have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          (k : ℝ) + s ∈ Icc 0 (H : ℝ) := by
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, hs.1, hs.2]
      have hcode (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          ∃ foreground : Finset (Fin (viewCount Γ + 4)),
            1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧
              G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ) foreground := by
        obtain ⟨correct, hc⟩ := paper_input_code σ hσ ground complete H v initial start table ω hg
          ((k : ℝ) + s) (hw s hs)
        exact ⟨{correct}, by simp, by simp, hc⟩
      have hinput (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
          G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ)
            {viewPort (controlledTape initial start table k).view} := by
        rw [input_after_act G H k k ((k : ℝ) + s) (label k) (hw s ⟨hs.1.le, hs.2⟩)
          hek (by linarith [hs.1]) (by rw [hpause]; linarith [hs.2])]
        rw [paper_read σ hσ ground complete H v initial start table ω hg,
          hpaper k he, paper_observation_code]
      have step := ordinary_operation (viewCount Γ) G rfl rfl rfl (Nat.cast_nonneg k)
        entry quiet hcode (viewPort (controlledTape initial start table k).view) hinput H
        (by linarith) k (label k) hek
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Nat.cast_add, Nat.cast_one] using step.1
      · intro j hj
        by_cases hle : j ≤ k
        · exact he j hle
        · have hjk : j = k + 1 := by omega
          subst j
          simpa only [Nat.cast_add, Nat.cast_one, label, controlledLabel] using step.2.1
      · intro j hj
        by_cases hlt : j < k
        · exact aware j hlt
        · have hjk : j = k := by omega
          subst j
          exact step.2.2
  obtain ⟨_, he, aware⟩ := aux count le_rfl
  exact ⟨he, aware, fun k hk ↦ hpaper k (fun j hj ↦ he j (hj.trans hk))⟩


end
end MindFormal.A630PaperPrograms.NoiseChoice
