import MindFormal.Tools.A630PaperPrograms.TapeMachine
import MindFormal.Tools.A630PaperPrograms.UniversalInput

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms.Universal
noncomputable section
open Turing A595Paper
attribute [local instance] Classical.decEq

abbrev FiniteControl := TapeMachine.Control states
abbrev PaperGlyph := Glyph FiniteControl PaperAtom

def delta : Transition FiniteControl PaperAtom :=
  TapeMachine.transition machine states machine_supported

def table : View PaperGlyph → Command PaperGlyph := localTable delta

def initial (p : Nat.Partrec.Code) (n : ℕ) : Configuration FiniteControl PaperAtom :=
  TapeMachine.embed states (TM0.init (initialInput (input p n))) machine_supported.1 0

def decodedOutput (final : TM0.Cfg PaperAtom (TM1to0.Λ' tapeMachine)) (out : ℕ) : Prop :=
  ∃ cfg : TM1.Cfg PaperAtom TapeLabels Store,
    TM1to0.trCfg tapeMachine cfg = final ∧ TM2to1.TrCfg (PartrecToTM2.halt [out]) cfg

/-- The fixed finite local interpreter reaches the represented answer,
with cleanup and the separate Done command included. The existential
length is proved from a finite halting computation, never obtained from
a native oracle or supplied command stream. -/
theorem paper_halts (p : Nat.Partrec.Code) (n out : ℕ) (hp : out ∈ p.eval n) :
    ∃ final : TM0.Cfg PaperAtom (TM1to0.Λ' tapeMachine),
    ∃ hf : final.q ∈ states, ∃ head : ℤ, ∃ steps count : ℕ,
      decodedOutput final out ∧ 0 < count ∧ count + 1 ≤ 6 * steps + 2 ∧
      LocalRun table (initial p n).pack count
        (doneTape (TapeMachine.embed states final hf head)) := by
  obtain ⟨final, hfinal, hout⟩ := universal_halts p n out hp
  obtain ⟨hreach, hhalt⟩ := StateTransition.mem_eval.mp hfinal
  obtain ⟨hf, head, steps, hsteps⟩ :=
    TapeMachine.compile_reaches machine states machine_supported machine_supported.1 0 hreach
  have hh := TapeMachine.embed_halt machine states machine_supported final hf head hhalt
  obtain ⟨count, _, hcount, hrun⟩ := compile_run delta hsteps
  exact ⟨final, hf, head, steps, count + 1, hout, by omega, by omega,
    hrun.append (compile_halt delta _ hh)⟩

theorem finite_alphabet : Finite PaperGlyph := inferInstance

/-- The fixed initialization is a single left move from a common sentinel
position. Its motor effect is independent of the description and input. -/
def preparedPaper (p : Nat.Partrec.Code) (n : ℕ) : Tape PaperGlyph :=
  { (initial p n).pack with head := 1 }

def start : Command PaperGlyph := .move false

theorem preparedPaper_start (p : Nat.Partrec.Code) (n : ℕ) :
    (preparedPaper p n).apply start = (initial p n).pack := by
  apply tape_ext
  · rfl
  · norm_num [preparedPaper, start, Tape.apply, initial, TapeMachine.embed,
      Configuration.pack]

end
end MindFormal.A630PaperPrograms.Universal
