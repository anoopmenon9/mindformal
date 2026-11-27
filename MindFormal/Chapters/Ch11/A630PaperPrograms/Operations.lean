import MindFormal.Run.A630PaperPrograms.Operations
import MindFormal.Chapters.Ch11.A630PaperPrograms.UniversalNative

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms
noncomputable section
open A595Paper Turing
open scoped NNReal

variable {Γ : Type*} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 25.9.3. P: the literal local-view world and the source's complete
primitive certificates on an arbitrary admitted continuing path. The
certificate includes the full entering/exiting state and both records.
C: the actual native acts produce exactly the local-table paper fold;
each control write, look/move and completion is its own native act, and
its next release is that act plus the unchanged native pause. No full
successful word or a desired final paper is assumed. -/
@[clause "25.9" 3]
theorem result_25_9_3_L635 (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (initial : Tape Γ) (decode : Fin N → Command Γ)
    (start : Command Γ) (table : View Γ → Command Γ)
    (enter exit : MindState (Fin N) n T Λ →
      FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop)
    (count : ℕ)
    (cert : ∀ k ≤ count, OperationCertificate G H initial decode start table enter exit k) :
    nativePaper G H initial decode (count + 1) = controlledTape initial start table count ∧
    ∀ k ≤ count, ∃ t : ℝ, ∃ i : Fin N,
      ((G.native H false).search k).event = some (t, i) ∧
      decode i = (if k = 0 then start else table (nativePaper G H initial decode k).view) ∧
      (G.native H false).release (k + 1) = t + G.pause false := by
  refine ⟨certified_paper G H initial decode start table enter exit count cert, ?_⟩
  intro k hk
  obtain ⟨t, i, he, hc, _, _⟩ := cert k hk
  exact ⟨t, i, he, hc, (G.native H false).next_release k t i he⟩

/-- 25.12.1. P: a finite local algorithm with its mathematical tape
correctness proof, and complete native operation certificates on the
same actual path. C: its own outputs realize the final paper, including
all access, copying, cleanup and completion primitives in the algorithm.
The world performs only single visible writes/unit moves. The proof
retains the full coupled path and both actual races and records; it
neither freezes a writer nor identifies separate acquired/prepared minds. -/
@[clause "25.12" 1]
theorem result_25_12_1_L635 (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (initial final : Tape Γ) (decode : Fin N → Command Γ)
    (start : Command Γ) (table : View Γ → Command Γ)
    (enter exit : MindState (Fin N) n T Λ →
      FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop)
    (count : ℕ) (program : LocalRun table (initial.apply start) count final)
    (cert : ∀ k ≤ count, OperationCertificate G H initial decode start table enter exit k) :
    nativePaper G H initial decode (count + 1) = final :=
  (certified_paper G H initial decode start table enter exit count cert).trans
    (controlledTape_of_run initial start table program)

/-- 25.12.2. P: the fixed universal finite interpreter and any encoded
procedure which finitely halts. C: it has a proved finite primitive count
including initialization and completion, and every continuing native
mind with the printed complete operation certificates realizes the
decoded answer on its own paper. This quantifies over the native mind;
no operation-success premise is added to an existential witness.
`Universal.native_universal` separately constructs a prepared witness.
The count is existential after a halting proof, not a halting-time oracle. -/
@[clause "25.12" 2]
theorem result_25_12_2_L635 (p : Nat.Partrec.Code) (input output : ℕ)
    (halts : output ∈ p.eval input) :
    ∃ final : TM0.Cfg Universal.PaperAtom (TM1to0.Λ' Universal.tapeMachine),
    ∃ hf : final.q ∈ Universal.states, ∃ head : ℤ, ∃ steps count : ℕ,
      Universal.decodedOutput final output ∧ 0 < count ∧ count + 1 ≤ 6 * steps + 2 ∧
      ∀ (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
        (decode : Fin N → Command Universal.PaperGlyph)
        (enter exit : MindState (Fin N) n T Λ →
          FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop),
        (∀ k ≤ count, OperationCertificate G H (Universal.preparedPaper p input) decode
          Universal.start Universal.table enter exit k) →
        nativePaper G H (Universal.preparedPaper p input) decode (count + 1) =
          doneTape (TapeMachine.embed Universal.states final hf head) := by
  obtain ⟨final, hf, head, steps, count, hout, hpos, hcount, hprogram⟩ :=
    Universal.paper_halts p input output halts
  refine ⟨final, hf, head, steps, count, hout, hpos, hcount, ?_⟩
  intro G H decode enter exit cert
  apply result_25_12_1_L635 G H _ _ decode Universal.start Universal.table enter exit count
    _ cert
  rw [Universal.preparedPaper_start]
  exact hprogram

/-- A finite answer paper, with a single primitive count chosen before the
native mind. The source's complete per-operation certificates are the only
native implementation premise. -/
def UniversalResult (p : Nat.Partrec.Code) (input output : ℕ) : Prop :=
  ∃ final : TM0.Cfg Universal.PaperAtom (TM1to0.Λ' Universal.tapeMachine),
  ∃ hf : final.q ∈ Universal.states, ∃ head : ℤ, ∃ steps count : ℕ,
    Universal.decodedOutput final output ∧ 0 < count ∧ count + 1 ≤ 6 * steps + 2 ∧
    ∀ {N n : ℕ} {T Λ : Type} [Fintype T] [Fintype Λ]
      (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
      (decode : Fin N → Command Universal.PaperGlyph)
      (enter exit : MindState (Fin N) n T Λ →
        FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop),
      (∀ k ≤ count, OperationCertificate G H (Universal.preparedPaper p input) decode
        Universal.start Universal.table enter exit k) →
      nativePaper G H (Universal.preparedPaper p input) decode (count + 1) =
        doneTape (TapeMachine.embed Universal.states final hf head)

theorem universal_result (p : Nat.Partrec.Code) (input output : ℕ)
    (halts : output ∈ p.eval input) : UniversalResult p input output := by
  obtain ⟨final, hf, head, steps, count, hout, hpos, hcount, hprogram⟩ :=
    Universal.paper_halts p input output halts
  refine ⟨final, hf, head, steps, count, hout, hpos, hcount, ?_⟩
  intro N n T Λ _ _ G H decode enter exit cert
  apply result_25_12_1_L635 G H _ _ decode Universal.start Universal.table enter exit count
    _ cert
  rw [Universal.preparedPaper_start]
  exact hprogram

/-- 25.9.1. P: arbitrary finite control/data alphabets, a finite tape
computation and the source's complete primitive native certificates on
any admitted mind. C: both the glyph alphabet and motor repertoire are
finite; each simulated transition uses five or six literal local commands,
and its entire halted execution, including cleanup and
completion, is realized by the mind's own actual paper fold. A harmless
initial visible write costs its own native act. It does not fetch data,
look up an unbounded address or execute a tape step in the world. -/
@[clause "25.9" 1]
theorem result_25_9_1_L635 {Q A : Type} [Finite Q] [Finite A]
    [DecidableEq Q] [DecidableEq A] (δ : Transition Q A) :
    Finite (Glyph Q A) ∧ Finite (Command (Glyph Q A)) ∧
    (∀ (c : Configuration Q A) (q : Q) (s : A) (right : Bool),
      δ c.control (c.tape.cells c.tape.head) = some (q, s, right) →
      ∃ count, (count = 5 ∨ count = 6) ∧
        LocalRun (localTable δ) c.pack count (c.step q s right).pack) ∧
    ∀ (c d : Configuration Q A) (steps : ℕ), MachineRun δ c steps d →
      δ d.control (d.tape.cells d.tape.head) = none →
      ∃ count, count + 1 ≤ 6 * steps + 2 ∧
        ∀ {N n : ℕ} {T Λ : Type} [Fintype T] [Fintype Λ]
          (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
          (decode : Fin N → Command (Glyph Q A))
          (enter exit : MindState (Fin N) n T Λ →
            FiniteActionHistory (Fin N) → FiniteActionHistory (Fin N) → Prop),
          (∀ k ≤ count, OperationCertificate G H c.pack decode
            (.write 1 (c.pack.view 1)) (localTable δ) enter exit k) →
          nativePaper G H c.pack decode (count + 1) = doneTape d := by
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite A
  refine ⟨inferInstance, inferInstance, compile_transition δ, ?_⟩
  intro c d steps hr hh
  obtain ⟨count, hc, hrun⟩ := compile_complete δ hr hh
  refine ⟨count, hc, ?_⟩
  intro N n T Λ _ _ G H decode enter exit cert
  apply result_25_12_1_L635 G H c.pack (doneTape d) decode
    (.write 1 (c.pack.view 1)) (localTable δ) enter exit count _ cert
  have hid : c.pack.apply (.write 1 (c.pack.view 1)) = c.pack := by
    apply tape_ext
    · exact Function.update_eq_self _ _
    · rfl
  rw [hid]
  exact hrun

/-- 25.9.2. P: one fixed universal finite interpreter, independent of
the represented procedure. H: a finitely halting encoded procedure and
the complete primitive certificates of the arbitrary admitted mind.
C: one finite primitive count and decoded final paper realize the
answer; descriptions, simulated control, addresses and every growing
record remain on persistent paper. The finite control/alphabet never
grow with that procedure. Prepared native existence is additionally
constructed by `Universal.native_universal`; no halting oracle or
uniform accuracy for a fixed positive-noise member is asserted. -/
@[clause "25.9" 2]
theorem result_25_9_2_L635 (p : Nat.Partrec.Code) (input output : ℕ)
    (halts : output ∈ p.eval input) : UniversalResult p input output :=
  universal_result p input output halts

end
end MindFormal.A630PaperPrograms
