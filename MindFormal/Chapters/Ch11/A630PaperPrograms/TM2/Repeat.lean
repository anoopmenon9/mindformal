import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Certificate
import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Envelope
import MindFormal.Tools.A630PaperPrograms.PreparedCoding

set_option linter.style.header false

namespace MindFormal.A630TM2
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal BigOperators

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]

def NativeExecution
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ) (count : ℕ) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧
    (1 - failurePrice (viewCount Γ)) ^ count ≤ ground.μ.real good ∧
    ∀ ω ∈ good,
      let G := (paperExperiment ground complete H v initial start table).supportHistory ω
      (∀ k ≤ count, Ready (viewCount Γ) G k) ∧
      (∀ k ≤ count, ((G.native H false).search k).event =
        some ((k : ℝ), controlledLabel initial start table k)) ∧
      (∀ k ≤ count, historyState initial (portCommand start table)
        (nativePrefixHistory (G.native H false) (k + 1)) = controlledTape initial start table k) ∧
      ∀ k < count, Envelope (viewCount Γ) G k
        (viewPort (controlledTape initial start table k).view) H

/-- 25.10.1. P: one fixed finite view/command association, neural start
and bounded unit-range sensory code. All counts, including the four
reserved start/redundancy ports, enter N and every bound. H: only the
original complete equation ground; the finite primitive length is
quantified after the fixed member. C: actual native acts, paper folds,
strict whole-state re-entry and guaranteed IV focus on each block are
constructed, at the same positive amplitude and fixed sensory strength.
The initial paper alone contains the varying program and work records.
No successful command word, enclosure or attention event is an input. -/
@[clause "25.10" 1]
theorem result_25_10_1_L635
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) :
    NativeExecution ground complete H v initial start table count ∧
    Fintype.card (A630PaperPrograms.PreparedContent start table) = viewCount Γ + 4 ∧
    (∀ i, A630PaperPrograms.perceptProjection
      ((A630PaperPrograms.preparedEquiv start table i).val) = portPattern i) ∧
    (∀ i, A630PaperPrograms.motorProjection
      ((A630PaperPrograms.preparedEquiv start table i).val) = portCommand start table i) := by
  refine ⟨?_, A630PaperPrograms.prepared_coding start table⟩
  obtain ⟨good, hm, hp, hs⟩ := native_local_event ground complete H v initial start table count hH
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  let G := (paperExperiment ground complete H v initial start table).supportHistory ω
  obtain ⟨entry, acts, reads, paper, noise, hg⟩ := hs ω hω
  refine ⟨entry, acts, paper, ?_⟩
  intro k hk
  have hHr : (count : ℝ) + 1 ≤ H := by exact_mod_cast hH
  have hkr : (k : ℝ) + 1 ≤ count := by exact_mod_cast hk
  have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (k : ℝ) + s ∈ Icc 0 (H : ℝ) := by
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, hs.1, hs.2]
  have hcode (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ foreground : Finset (Fin (viewCount Γ + 4)),
        1 ≤ foreground.card ∧ foreground.card ≤ 1 ∧
          G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ) foreground := by
    obtain ⟨correct, hc⟩ := paper_input_code ground complete H v initial start table ω hg
      ((k : ℝ) + s) (hw s hs)
    exact ⟨{correct}, by simp, by simp, hc⟩
  have hinput (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      G.input ((k : ℝ) + s) = sensoryCode (viewCount Γ)
        {viewPort (controlledTape initial start table k).view} := by
    rw [input_after_act G H k k ((k : ℝ) + s) (controlledLabel initial start table k)
      (hw s ⟨hs.1.le, hs.2⟩) (acts k hk.le) (by linarith [hs.1])
      (by change (k : ℝ) + s ≤ k + 1; linarith [hs.2])]
    rw [paper_read ground complete H v initial start table ω hg, paper k hk.le,
      paper_observation_code]
  exact (result_25_10_5_L635 (viewCount Γ) G rfl rfl rfl (Nat.cast_nonneg k)
    (entry k hk.le) (noise k hk) hcode _ hinput H (by linarith)).1

/-- 25.10.2. P/H: the same admitted member and original continuing run.
C: the complete native repeatability certificate uses the full II row
identity at every time; both prediction-error and binding writers remain
inside its source/operator. Every actual input remains in (0,1], including
after incorrect acts. Relations, values, traces, both records and unfinished
pulses are carried by the same path; no clearing/reset service exists in
this constructed world. No value or relation regulator is introduced. -/
@[clause "25.10" 2]
theorem result_25_10_2_L635
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) :
    NativeExecution ground complete H v initial start table count ∧
    ∀ ω,
      let G := (paperExperiment ground complete H v initial start table).supportHistory ω
      (∀ t i j,
        assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i, j)) =
          rowSource (actualGain G t) (G.x t i)
            (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i))
            (fun k ↦ actualPresence G k t) j -
          ∑ k, rowEntry (actualGain G t) (G.x t i)
            (fun k ↦ actualPresence G k t) (G.x t) j k * G.W t i k) ∧
      ((paperExperiment ground complete H v initial start table).own.data.toPhysicalNoiseData.Good
        ω →
        ∀ t ∈ Icc 0 (H : ℝ), ∀ i, G.input t i ∈ Ioc (0 : ℝ) 1) := by
  refine ⟨(result_25_10_1_L635 ground complete H v initial start table count hH).1, ?_⟩
  intro ω
  refine ⟨fun t i j ↦ actual_full_row_operator (fixedParameters (viewCount Γ)) _ rfl i j t, ?_⟩
  intro hg t ht i
  obtain ⟨correct, hc⟩ := paper_input_code ground complete H v initial start table ω hg t ht
  rw [hc]
  exact sensory_code_bounds (viewCount Γ) {correct} i

end
end MindFormal.A630TM2
