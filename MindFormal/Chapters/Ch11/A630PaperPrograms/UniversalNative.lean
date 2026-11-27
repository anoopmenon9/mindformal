import MindFormal.Tools.A630PaperPrograms.UniversalPaper
import MindFormal.Run.A595Paper.CompiledControl
import MindFormal.Chapters.Ch11.A630PaperPrograms.NoiseCertificate
import MindFormal.Chapters.Ch11.A630PaperPrograms.Entry

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory A595Paper Turing
open scoped NNReal
attribute [local instance] Classical.decEq

namespace Universal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_universal (σ : ℝ) (hσ : 0 < σ)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values)
    (p : Nat.Partrec.Code) (n out : ℕ) (hp : out ∈ p.eval n) :
    ∃ final : TM0.Cfg PaperAtom (TM1to0.Λ' tapeMachine),
    ∃ hf : final.q ∈ states, ∃ head : ℤ, ∃ steps count : ℕ,
      decodedOutput final out ∧ 0 < count ∧ count + 1 ≤ 6 * steps + 2 ∧
      ∃ good : Set Ω, MeasurableSet good ∧
        1 - (count : ℝ) * ordinarySumPrice (viewCount PaperGlyph + 4)
          (Logic.L82.Paper.preparedRowRadius (viewCount PaperGlyph)) σ ≤
            ground.μ.real good ∧
        ∀ ω ∈ good,
          let G := (NoiseChoice.paperExperiment σ hσ ground complete (count + 1) v
            (preparedPaper p n) start table).supportHistory ω
          (∀ k ≤ count, ((G.native (count + 1) false).search k).event =
            some ((k : ℝ), controlledLabel (preparedPaper p n) start table k)) ∧
          historyState (preparedPaper p n) (portCommand start table)
            (nativePrefixHistory (G.native (count + 1) false) (count + 1)) =
              doneTape (TapeMachine.embed states final hf head) := by
  obtain ⟨final, hf, head, steps, count, hout, hpos, hcount, hrun⟩ := paper_halts p n out hp
  have hrun' : LocalRun table ((preparedPaper p n).apply start) count
      (doneTape (TapeMachine.embed states final hf head)) := by
    rw [preparedPaper_start]
    exact hrun
  have hpaper := controlledTape_of_run (preparedPaper p n) start table hrun'
  obtain ⟨good, hm, hg, he⟩ := NoiseChoice.native_local_event σ hσ ground complete
    (count + 1) v (preparedPaper p n) start table count le_rfl
  refine ⟨final, hf, head, steps, count, hout, hpos, hcount, good, hm, hg, ?_⟩
  intro ω hω
  exact ⟨(he ω hω).1, ((he ω hω).2.2 count le_rfl).trans hpaper⟩

end Universal

/-- 25.9.1. P: finite data/control alphabets and an arbitrary finite tape
computation. C: one fixed three-square table implements every transition
by five or six literal writes/unit moves, cleans up its old control mark,
and charges a separate native completion command. The subsequent native
operation certificates implement these literal primitives, including
entering/exiting state and the actual paper effect; no clerk executes a
tape transition as a single world operation. -/
theorem finite_local_compilation {Q A : Type*} [Finite Q] [Finite A]
    [DecidableEq Q] [DecidableEq A] (δ : Transition Q A) :
    (∀ (c : Configuration Q A) (q : Q) (s : A) (right : Bool),
      δ c.control (c.tape.cells c.tape.head) = some (q, s, right) →
      ∃ count, (count = 5 ∨ count = 6) ∧
        LocalRun (localTable δ) c.pack count (c.step q s right).pack) ∧
    (∀ (c d : Configuration Q A) (n : ℕ), MachineRun δ c n d →
      δ d.control (d.tape.cells d.tape.head) = none →
      ∃ count, count + 1 ≤ 6 * n + 2 ∧
        LocalRun (localTable δ) c.pack count (doneTape d)) :=
  ⟨compile_transition δ, fun _ _ _ hr hh ↦ compile_complete δ hr hh⟩

/-- 25.9.2. P: the one compiled universal evaluator, with its finite
supported control and fixed data/annotation alphabet. C: every finitely
halting encoded partial-recursive procedure has a finite local execution
and the decoded answer on persistent paper. The interpreter is compiled
once independently of the interpreted procedure; only finite initial
paper varies. All intermediate phase/control and work records are tape
data. Native realization is conditional on complete operation certificates,
as in 25.9.3–5; it is constructed separately by `native_universal` for a
prepared original-noise mind. No uniform halting-time bound is asserted. -/
theorem fixed_universal_local_compilation
    (p : Nat.Partrec.Code) (n out : ℕ) (hp : out ∈ p.eval n) :
    ∃ final : TM0.Cfg Universal.PaperAtom (TM1to0.Λ' Universal.tapeMachine),
    ∃ hf : final.q ∈ Universal.states, ∃ head : ℤ, ∃ steps count : ℕ,
      Universal.decodedOutput final out ∧ 0 < count ∧ count + 1 ≤ 6 * steps + 2 ∧
      LocalRun Universal.table (Universal.initial p n).pack count
        (doneTape (TapeMachine.embed Universal.states final hf head)) :=
  Universal.paper_halts p n out hp

end
end MindFormal.A630PaperPrograms
