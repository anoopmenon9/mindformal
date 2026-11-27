import Mathlib.Computability.TuringMachine.ToPartrec

set_option linter.style.header false

namespace MindFormal.A630PaperPrograms.Universal
noncomputable section
open Turing

def evaluation (z : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code z.unpair.1) z.unpair.2

theorem evaluation_partrec : Nat.Partrec evaluation := by
  apply Partrec.nat_iff.mp
  exact (Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst) Computable.snd).comp
      Computable.unpair

/-- The compiler is applied once to universal evaluation. Descriptions
and inputs are then ordinary encoded numbers on its input tape. Neither
the finite control nor this program is selected from the eventual run. -/
def fixedCode : Turing.ToPartrec.Code := Classical.choose
  (Turing.ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr evaluation_partrec)))

theorem fixedCode_semantics (z : ℕ) : fixedCode.eval [z] = (fun n ↦ [n]) <$> evaluation z := by
  exact Classical.choose_spec
    (Turing.ToPartrec.Code.exists_code
      (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr evaluation_partrec)))
      ⟨[z], rfl⟩

def input (p : Nat.Partrec.Code) (n : ℕ) : ℕ := Nat.pair (Encodable.encode p) n

theorem input_semantics (p : Nat.Partrec.Code) (n : ℕ) :
    evaluation (input p n) = p.eval n := by
  simp [evaluation, input]

instance stackFintype : Fintype PartrecToTM2.K' where
  elems := {.main, .rev, .aux, .stack}
  complete := fun k ↦ by cases k <;> simp

instance labelStart : Inhabited PartrecToTM2.Λ' :=
  ⟨PartrecToTM2.trNormal fixedCode .halt⟩

abbrev Stack := PartrecToTM2.K'
abbrev Atom := PartrecToTM2.Γ'
abbrev Labels := PartrecToTM2.Λ'
abbrev Store := Option Atom
abbrev PaperAtom := TM2to1.Γ' Stack (fun _ ↦ Atom)
abbrev TapeLabels := TM2to1.Λ' Stack (fun _ ↦ Atom) Labels Store

def stackMachine : Labels → TM2.Stmt (fun _ : Stack ↦ Atom) Labels Store := PartrecToTM2.tr
def tapeMachine : TapeLabels → TM1.Stmt PaperAtom TapeLabels Store := TM2to1.tr stackMachine
def machine : TM0.Machine PaperAtom (TM1to0.Λ' tapeMachine) := TM1to0.tr tapeMachine

def states : Finset (TM1to0.Λ' tapeMachine) :=
  TM1to0.trStmts tapeMachine (TM2to1.trSupp stackMachine
    (PartrecToTM2.codeSupp fixedCode .halt))

theorem machine_supported : TM0.Supports machine states :=
  TM1to0.tr_supports tapeMachine (TM2to1.tr_supports stackMachine
    (PartrecToTM2.tr_supports fixedCode .halt))

def initialInput (z : ℕ) : List PaperAtom :=
  TM2to1.trInit (K := Stack) (Γ := fun _ ↦ Atom) .main (PartrecToTM2.trList [z])

theorem initial_stack (z : ℕ) :
    TM2.init .main (PartrecToTM2.trList [z]) = PartrecToTM2.init fixedCode [z] := by
  unfold TM2.init PartrecToTM2.init
  congr 1
  funext k
  cases k <;> rfl

/-- A fixed supported tape machine executes every finitely halting
encoded partial-recursive procedure. All simulation work and strings are
retained in its tape. This lemma supplies a pure finite tape computation,
not a native command stream or a halting-time oracle. -/
theorem universal_halts (p : Nat.Partrec.Code) (n out : ℕ) (hp : out ∈ p.eval n) :
    ∃ final : TM0.Cfg PaperAtom (TM1to0.Λ' tapeMachine),
      final ∈ StateTransition.eval (TM0.step machine) (TM0.init (initialInput (input p n))) ∧
      ∃ cfg : TM1.Cfg PaperAtom TapeLabels Store,
        TM1to0.trCfg tapeMachine cfg = final ∧
        TM2to1.TrCfg (PartrecToTM2.halt [out]) cfg := by
  have hout : [out] ∈ fixedCode.eval [input p n] := by
    rw [fixedCode_semantics, input_semantics]
    exact Part.mem_map _ hp
  have h₂ : PartrecToTM2.halt [out] ∈
      StateTransition.eval (TM2.step stackMachine) (TM2.init .main
        (PartrecToTM2.trList [input p n])) := by
    rw [initial_stack, stackMachine, PartrecToTM2.tr_eval]
    exact Part.mem_map _ hout
  obtain ⟨cfg, hcfg, h₁⟩ := StateTransition.tr_eval (TM2to1.tr_respects stackMachine)
    (TM2to1.trCfg_init .main (PartrecToTM2.trList [input p n])) h₂
  obtain ⟨final, hf, h₀⟩ := StateTransition.tr_eval (TM1to0.tr_respects tapeMachine) rfl h₁
  exact ⟨final, h₀, cfg, hf, hcfg⟩

end
end MindFormal.A630PaperPrograms.Universal
