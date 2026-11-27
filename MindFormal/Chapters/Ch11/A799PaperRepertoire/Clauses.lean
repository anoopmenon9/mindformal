import MindFormal.Chapters.Ch11.A799PaperRepertoire.Program
import MindFormal.Chapters.Ch11.A799PaperRepertoire.Family
import MindFormal.Chapters.Ch11.A630PaperPrograms.Certificates
import MindFormal.Tools.A630PaperPrograms.PreparedCoding
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawExistence
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawContinuation
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawConditional
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawParameters
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawComposition
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawFixedBattery
import MindTag

set_option linter.style.header false

/-! 06.24 (CR0.1): one finite repertoire performs and counts the local
operations of a paper program. The five asserting clauses of the Claim, on
EQUATIONS' mind: finitely many Brownian sources, activity reflected at zero
only, links and values unbounded, every part moving. -/
namespace MindFormal.A799PaperRepertoire
noncomputable section
open Set MeasureTheory Logic.L82.Paper A595Paper A630PaperPrograms
open A695LogicPaper.PrivatePaper A695LogicPaper.GenericPaper A695LogicPaper.BooleanArithmetic
open scoped NNReal BigOperators

/-- 06.24.1. P: one positive amplitude `σ`, chosen before everything else;
any finite glyph alphabet with its finite three-square views; any fixed start
command and local table (every look, every literal write in a visible square,
every unit move); any initial paper; any common prepared vector of the two
unbounded values; any finite primitive count; the ordinary complete
finite-Brownian ground. H: ground completion and a horizon containing the
count. C: the mind's contents are the finite graph of the table, `viewCount + 4`
of them however the paper or count grows, each sensing only its pattern and
emitting only its literal command; the mind is the admitted member of CR0.2's
family at `σ`; every raw input lies in `(0,1]`. On one constructed measurable
event of mass at least `(1 - p_o)^count`, with `p_o` CR0.5's block price: every
input is the fixed one-foreground code; at every integer time the whole state
re-enters the envelope (activity in `[3𝔪/2, 1.1]`, traces at most two, every
relation at most `K`), with no reset; the `k`-th native V act occurs at time
`k` and is the table's command for the current view; the native paper is the
literal fold of those acts; after each act the recognition content alone is
aware at `α = .2`; and IV's own race focuses it in the block's second half.
Both relation writers, the moving gain, the delivered and learned vector
value and both races run throughout; no command stream, enclosure, success or
focus event is supplied. -/
@[clause "06.24" 1]
theorem result_06_24_1_L799 {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
    (σ : ℝ) (hσ : 0 < σ)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
    (complete : CompletedEquationGround ground) (H : ℝ≥0)
    (v : Fin (viewCount Γ + 4) → PageFamily.Values)
    (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
    (count : ℕ) (hH : (count : ℝ≥0) + 1 ≤ H) :
    Fintype.card (PreparedContent start table) = viewCount Γ + 4 ∧
    (∀ i, perceptProjection (preparedEquiv start table i).val = portPattern i) ∧
    (∀ i, motorProjection (preparedEquiv start table i).val = portCommand start table i) ∧
    (NoiseChoice.paperExperiment σ hσ ground complete H v initial start table).mind =
      (NoiseChoice.chosenParameters (viewCount Γ) σ hσ).mind ∧
    Specified (viewCount Γ) (NoiseChoice.chosenParameters (viewCount Γ) σ hσ).mind
      (preparedRowRadius (viewCount Γ)) (preparedReadScale (viewCount Γ))
      (preparedPresence (viewCount Γ)) σ σ ∧
    InstanceAdmission (NoiseChoice.chosenParameters (viewCount Γ) σ hσ).mind ∧
    (∀ F i, 0 < sensoryCode (viewCount Γ) F i ∧ sensoryCode (viewCount Γ) F i ≤ 1) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      (1 - blockPrice (viewCount Γ + 4) (preparedRowRadius (viewCount Γ)) σ) ^ count ≤
        ground.μ.real good ∧
      ∀ ω ∈ good,
        let G := (NoiseChoice.paperExperiment σ hσ ground complete H v initial start
          table).supportHistory ω
        (∀ t ∈ Icc (0 : ℝ) H, ∃ c, G.input t = sensoryCode (viewCount Γ) {c}) ∧
        (∀ k ≤ count, Ready (viewCount Γ) G k) ∧
        (∀ k ≤ count, ((G.native H false).search k).event =
          some ((k : ℝ), controlledLabel initial start table k)) ∧
        (∀ k ≤ count, historyState initial (portCommand start table)
          (nativePrefixHistory (G.native H false) (k + 1)) =
            controlledTape initial start table k) ∧
        (∀ k < count, ReportRead G ((k : ℝ) + 1)
          (viewPort (controlledTape initial start table k).view)) ∧
        (∀ k < count, ∃ j t, t ∈ Icc ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) ∧
          ((G.native H true).search j).event =
            some (t, viewPort (controlledTape initial start table k).view)) := by
  obtain ⟨hcard, hpercept, hmotor⟩ := prepared_coding start table
  obtain ⟨good, hm, hp, hg⟩ := native_event σ hσ ground complete H v initial start table
    count hH
  exact ⟨hcard, hpercept, hmotor, rfl, chosen_specified (viewCount Γ) σ hσ,
    computational_admission _, sensory_code_bounds (viewCount Γ), good, hm, hp,
    fun ω hω ↦ (hg ω hω).2⟩

/-- 06.24.2, CR0.5–CR0.6. P: (a) any probability space with a measurable
preparation event and measurable complete operation events, preparation
failure at most `p_init`, and conditional failure of each operation on every
reachable complete prefix at most `p_j = min{1, p_o + p_paper,j}`; (b) the
CR0 member at any positive amplitude on the original ground. C: (a) the
complete-prefix error after `J` operations is at most
`1 - (1 - p_init) ∏ (1 - p_j) ≤ min{1, p_init + Σ p_j}`; the product is
conditional, not an independence assumption. (b) At every actual native act
cut, conditional on any event known there, the selected activity and
relation excursion of the next unit block (the failure of its certificate)
has chance at most CR0.5's `p_o`. (c) On exact persistent paper from the
prepared start, an execution with `J` ordinary primitives is correct in every
primitive, command and paper fold except on an event of mass at most
`1 - (1 - p_o)^J ≤ min{1, J p_o}`, at the same fixed amplitude for every `J`. -/
@[clause "06.24" 2]
theorem result_06_24_2_L799 :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (entry : Set Ω) (operation : ℕ → Set Ω),
        MeasurableSet entry → (∀ j, MeasurableSet (operation j)) →
        ∀ pinit ∈ Icc (0 : ℝ) 1, 1 - pinit ≤ μ.real entry →
        ∀ (po : ℝ) (paper : ℕ → ℝ), 0 ≤ po → (∀ j, 0 ≤ paper j) →
        (∀ j, 0 < μ.real (A630PaperPrograms.completePrefix entry operation j) →
          A630PaperPrograms.actualError μ entry operation j ≤ min 1 (po + paper j)) →
        ∀ J : ℕ, μ.real (A630PaperPrograms.completePrefix entry operation J)ᶜ ≤
            1 - (1 - pinit) * ∏ j ∈ Finset.range J, (1 - min 1 (po + paper j)) ∧
          1 - (1 - pinit) * ∏ j ∈ Finset.range J, (1 - min 1 (po + paper j)) ≤
            min 1 (pinit + ∑ j ∈ Finset.range J, min 1 (po + paper j))) ∧
    (∀ {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω] (σ : ℝ) (hσ : 0 < σ)
        (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
        (complete : CompletedEquationGround ground) (H : ℝ≥0)
        (v : Fin (viewCount Γ + 4) → PageFamily.Values)
        (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
        (k : ℕ) (D : ℝ≥0), D + 1 ≤ H → ∀ {A : Set Ω},
        MeasurableSet[(actCut_stopping (NoiseChoice.paperExperiment σ hσ ground complete H v
          initial start table) k D).measurableSpace] A →
        ground.μ.real (A ∩ (NoiseChoice.paperExperiment σ hσ ground complete H v initial start
          table).ownExcursion ordinaryCoordinate
            (ordinaryAllowance (preparedRowRadius (viewCount Γ)))
            (actCut (NoiseChoice.paperExperiment σ hσ ground complete H v initial start
              table) k D) 1) / ground.μ.real A ≤
          blockPrice (viewCount Γ + 4) (preparedRowRadius (viewCount Γ)) σ) ∧
    (∀ {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω] (σ : ℝ) (hσ : 0 < σ)
        (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ + 4)))
        (complete : CompletedEquationGround ground) (H : ℝ≥0)
        (v : Fin (viewCount Γ + 4) → PageFamily.Values)
        (initial : Tape Γ) (start : Command Γ) (table : View Γ → Command Γ)
        (J : ℕ), (J : ℝ≥0) + 1 ≤ H →
        ∃ good : Set Ω, MeasurableSet good ∧
          ground.μ.real goodᶜ ≤
            1 - (1 - blockPrice (viewCount Γ + 4) (preparedRowRadius (viewCount Γ)) σ) ^ J ∧
          1 - (1 - blockPrice (viewCount Γ + 4) (preparedRowRadius (viewCount Γ)) σ) ^ J ≤
            min 1 (J * blockPrice (viewCount Γ + 4) (preparedRowRadius (viewCount Γ)) σ) ∧
          ∀ ω ∈ good,
            let G := (NoiseChoice.paperExperiment σ hσ ground complete H v initial start
              table).supportHistory ω
            (∀ k ≤ J, ((G.native H false).search k).event =
              some ((k : ℝ), controlledLabel initial start table k)) ∧
            (∀ k ≤ J, historyState initial (portCommand start table)
              (nativePrefixHistory (G.native H false) (k + 1)) =
                controlledTape initial start table k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ μ _ entry operation he ho pinit hpinit hentry po paper hpo hpaper cert J
    exact complete_error_bill μ entry operation he ho pinit hpinit hentry
      (fun j ↦ min 1 (po + paper j))
      (fun j ↦ ⟨le_min zero_le_one (add_nonneg hpo (hpaper j)), min_le_left _ _⟩) cert J
  · intro Γ Ω _ _ σ hσ ground complete H v initial start table k D hD A hA
    exact block_conditional σ hσ (viewCount Γ)
      (NoiseChoice.paperExperiment σ hσ ground complete H v initial start table) rfl k D hD hA
  · intro Γ Ω _ _ σ hσ ground complete H v initial start table J hH
    let := ground.probability
    obtain ⟨good, hm, hp, hg⟩ := native_event σ hσ ground complete H v initial start table J hH
    have hb := blockPrice_mem (viewCount Γ + 4) (preparedRowRadius (viewCount Γ)) σ
    refine ⟨good, hm, ?_, ?_, fun ω hω ↦ ⟨(hg ω hω).2.2.2.1, (hg ω hω).2.2.2.2.1⟩⟩
    · linarith [probReal_add_probReal_compl (μ := ground.μ) hm]
    · refine le_min ?_ (fixed_error_budget hb J)
      linarith [pow_nonneg (sub_nonneg.mpr hb.2) J]

/-- 06.24.3. C: CR0.1–CR0.2's explicitly specified family is nonempty: for
every content count `N = n + 4 ≥ 4` and every positive amplitude `σ`, the
installed member with relation radius `1/(128N)`, read scale `1/(8192N)` and
its prepared presence meets every printed coefficient, function and cap of
the family and is admitted (C1–C3, every innovation present). -/
@[clause "06.24" 3]
theorem result_06_24_3_L799 :
    ∀ (n : ℕ) (σ : ℝ) (hσ : 0 < σ),
      Specified n (NoiseChoice.chosenParameters n σ hσ).mind (preparedRowRadius n)
        (preparedReadScale n) (preparedPresence n) σ σ ∧
      InstanceAdmission (NoiseChoice.chosenParameters n σ hσ).mind :=
  fun n σ hσ ↦ ⟨chosen_specified n σ hσ, computational_admission _⟩

/-- 06.24.4, CR0.7–CR0.8. P: the CR0 member at any positive amplitude; any
nonempty NOR program with `G` gates on `R` registers (two source addresses and
a destination per gate), represented on literal unary paper; any register
contents; any input and output counts not both zero. C: the one fixed finite
interpreter evaluates it serially in `scans ≤ 100(G+2)(𝖫+1)^3` tape
transitions, `𝖫` CR0.7's printed span, compiled to between five and six local
commands each; with the prepared start and completion the native act count is
at most `𝖩(G, 𝖫) = 600(G+2)(𝖫+1)^3 + 2`, including every operand and destination
address search, NOR write, instruction advance, output search and report,
rather than one act per gate. On one event of mass at least
`(1 - p_o)^(acts+1)` the mind's own native acts perform all of them on the
continuing run, the final paper is the completed report of the program's
result bit, and the report content is aware at the completion act. -/
@[clause "06.24" 4]
theorem result_06_24_4_L799 (σ : ℝ) (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (viewCount (Glyph NorState Cell) + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount (Glyph NorState Cell) + 4) → PageFamily.Values)
    (P : Program) (mem : Memory) (hcode : 0 < P.code.length)
    (din dout : ℕ) (hd : 1 ≤ din + dout) :
    ∃ scans acts bit,
      run P.code mem (P.address (P.code.length - 1) 2) = bit ∧
      scans ≤ 100 * (P.code.length + 2) *
        (printedSpan P.registers P.code.length din dout + 1) ^ 3 ∧
      5 * scans ≤ acts ∧ acts ≤ 6 * scans ∧
      acts + 2 ≤ operationCap P.code.length (printedSpan P.registers P.code.length din dout) ∧
      MachineRun norTable
        (norConfig (P.description.data (some ∘ mem)) none none none 3 .findInstruction) scans
        (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
          none none none 1 .halt) ∧
      ∀ H : ℝ≥0, ((acts + 1 : ℕ) : ℝ≥0) + 1 ≤ H →
        ∃ good : Set Ω, MeasurableSet good ∧
          (1 - blockPrice (viewCount (Glyph NorState Cell) + 4)
            (preparedRowRadius (viewCount (Glyph NorState Cell))) σ) ^ (acts + 1) ≤
              ground.μ.real good ∧
          ∀ ω ∈ good,
            BlockRecord ((NoiseChoice.paperExperiment σ hσ ground complete H v
              (programPaper P mem) programStart programTable).supportHistory ω)
              H (programPaper P mem) programStart programTable (acts + 1) ∧
            controlledTape (programPaper P mem) programStart programTable (acts + 1) =
              doneTape (norConfig (reportData (P.description.data (some ∘ run P.code mem)) bit)
                none none none 1 .halt) ∧
            ReportRead ((NoiseChoice.paperExperiment σ hσ ground complete H v
              (programPaper P mem) programStart programTable).supportHistory ω)
              ((acts : ℝ) + 1) (viewPort (reportView bit)) :=
  native_program σ hσ ground complete v P mem hcode din dout hd

/-- 06.24.5, CR16.2. C: every Draw-capable mind of CR16.2 (an envelope
parameter tuple with the paper delivery and Draw amplitude at least the
ordinary one) is a member of CR0.2's family and admitted; the ordinary member
at amplitude `σ` is the Draw-capable mind with both amplitudes `σ`; the Draw
weight read from the raw input is zero at every one-foreground code and one at
every two-foreground Draw code; and on this family CR16.2's binary sampling
mode holds as proved in 19.59: the native fair-bit draw and its coupling, the
exit to the computing envelope with ordinary computation continuing, the
conditional allowance (CRS.2), the design choice (CRS.3), the composition
(CRS.4), and one fixed tuple serving the whole finite battery. -/
@[clause "06.24" 5]
theorem result_06_24_5_L799 :
    (∀ (n : ℕ) (P : EnvelopeParameters n) (σs : ℝ), P.parameters.σ ≤ σs →
      P.parameters.κ = paperDelivery n →
      Specified n (drawMind P σs) P.K P.parameters.χ P.parameters.c P.parameters.σ σs ∧
        InstanceAdmission (drawMind P σs)) ∧
    (∀ (n : ℕ) (σ : ℝ) (hσ : 0 < σ),
      drawMind (chosenEnvelope n σ hσ) σ = (NoiseChoice.chosenParameters n σ hσ).mind) ∧
    (∀ (n : ℕ) (fg : Finset (Fin (n + 4))), fg.card = 1 → drawWeight n (sensoryCode n fg) = 0) ∧
    (∀ (n : ℕ) (fg : Finset (Fin (n + 4))), fg.card = 2 → drawWeight n (sensoryCode n fg) = 1) ∧
    (type_of% @A695LogicPaper.result_19_59_1_L696) ∧
    (type_of% @A695LogicPaper.result_19_59_2_L696) ∧
    (type_of% @A695LogicPaper.result_19_59_3_L696) ∧
    (type_of% @A695LogicPaper.result_19_59_4_L696) ∧
    (type_of% @A695LogicPaper.result_19_59_5_L696) ∧
    (type_of% @A695LogicPaper.result_19_59_6_L696) :=
  ⟨fun _ P _ hs hκ ↦ ⟨draw_specified P hs hκ, mind_admitted P hs⟩, chosen_is_draw,
    weight_ordinary, weight_draw, @A695LogicPaper.result_19_59_1_L696,
    @A695LogicPaper.result_19_59_2_L696, @A695LogicPaper.result_19_59_3_L696,
    @A695LogicPaper.result_19_59_4_L696, @A695LogicPaper.result_19_59_5_L696,
    @A695LogicPaper.result_19_59_6_L696⟩

end
end MindFormal.A799PaperRepertoire
