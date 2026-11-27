import MindFormal.Chapters.Ch10.A595Paper.Family
import MindFormal.Run.A595Paper.Control

set_option linter.style.header false

/-! Native simulation of a fixed local paper table on one continuing run.
The complete certificate is a finite family of original-driver excursion
complements at native stopping cuts. The proof constructs the successful
native stream by induction; no command stream or row enclosure is an input. -/
namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory
open Logic.L82.Paper
open scoped NNReal

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]

def ReportRead (G : PhysicalGlobalData (viewCount Γ + 4) 2 Unit Unit)
    (t : ℝ) (correct : Fin (viewCount Γ + 4)) : Prop :=
  (1 / 5 : ℝ) ≤ G.x t correct ∧
    ∀ i, i ≠ correct → ¬ (1 / 5 : ℝ) ≤ G.x t i

theorem native_local_simulation
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) (ω : Ω)
    (hg :
      (paperExperiment ground complete H v initial start table).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ k < count, ω ∉
      (paperExperiment ground complete H v initial start table).ownExcursion ordinaryCoordinate
        (ordinaryAllowance (preparedRowRadius (viewCount Γ)))
        (actCut (paperExperiment ground complete H v initial start table) k count) 1) :
    let G := (paperExperiment ground complete H v initial start table).supportHistory ω
    (∀ k ≤ count, ((G.native H false).search k).event =
      some ((k : ℝ), controlledLabel initial start table k)) ∧
    (∀ k < count, ReportRead G ((k : ℝ) + 1)
      (viewPort (controlledTape initial start table k).view)) ∧
    (∀ k ≤ count, historyState initial (portCommand start table)
      (nativePrefixHistory (G.native H false) (k + 1)) = controlledTape initial start table k) := by
  let E := paperExperiment ground complete H v initial start table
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
          paper_ready ground complete H v initial start table ω
      · intro j hj
        have hj0 : j = 0 := by omega
        subst j
        simpa only [Nat.cast_zero, label, controlledLabel] using
          paper_initial_act ground complete H v initial start table ω
      · intro j hj
        omega
    | succ k ih =>
      intro hk
      have hkc : k < count := by omega
      obtain ⟨entry, he, aware⟩ := ih (by omega)
      have hek := he k le_rfl
      have hcut : (actCut E k count ω : ℝ) = k :=
        actCut_event E k count H ω k (label k) hek (by exact_mod_cast hkc.le)
      have quiet := quiet_of_no_excursion (viewCount Γ) E (actCut E k count) ω hg
        (hnoise k hkc)
      rw [hcut] at quiet
      have hkr : (k : ℝ) + 1 ≤ count := by exact_mod_cast hk
      have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          (k : ℝ) + s ∈ Icc 0 (H : ℝ) := by
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, hs.1, hs.2]
      have hcode (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          ∃ foreground : Finset (Fin (viewCount Γ + 4)),
            1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧
              G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ) foreground := by
        obtain ⟨correct, hc⟩ := paper_input_code ground complete H v initial start table ω hg
          ((k : ℝ) + s) (hw s hs)
        exact ⟨{correct}, by simp, by simp, hc⟩
      have hinput (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
          G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ)
            {viewPort (controlledTape initial start table k).view} := by
        rw [input_after_act G H k k ((k : ℝ) + s) (label k) (hw s ⟨hs.1.le, hs.2⟩)
          hek (by linarith [hs.1]) (by rw [hpause]; linarith [hs.2])]
        rw [paper_read ground complete H v initial start table ω hg,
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

/-- A finite local table is physically executed with its full native
history and the printed linear error allowance. This is the common physical
contract; a program consumer must still prove its literal table's algorithm. -/
theorem native_local_event
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (count : ℝ) / (51200 * primitiveCap) ≤ ground.μ.real good ∧
      ∀ ω ∈ good,
        let G := (paperExperiment ground complete H v initial start table).supportHistory ω
        (∀ k ≤ count, ((G.native H false).search k).event =
          some ((k : ℝ), controlledLabel initial start table k)) ∧
        (∀ k < count, ReportRead G ((k : ℝ) + 1)
          (viewPort (controlledTape initial start table k).view)) ∧
        (∀ k ≤ count, historyState initial (portCommand start table)
          (nativePrefixHistory (G.native H false) (k + 1)) =
            controlledTape initial start table k) := by
  let E := paperExperiment ground complete H v initial start table
  obtain ⟨good, hm, hp, hg⟩ := finite_native_noise (viewCount Γ) E rfl count hH
  exact ⟨good, hm, hp, fun ω hω ↦ native_local_simulation ground complete H v initial start
    table count hH ω (hg ω hω).1 (hg ω hω).2⟩

end
end MindFormal.A595Paper
