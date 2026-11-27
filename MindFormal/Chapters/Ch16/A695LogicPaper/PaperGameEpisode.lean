import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptBattery
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptScore
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperReceiptCost

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic IntegerProgram
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A prepared finite game contains executable arithmetic syntax and
ordinary bounded scoring of submissions. It contains no native outcome. -/
structure PreparedGame (n m : ℕ) where
  focal : Fin n → Execution
  opponent : Fin m → Execution
  focalRegisters : Fin n → Fin 2 → ℕ
  opponentRegisters : Fin m → Fin 2 → ℕ
  score : Fin n → (Fin 2 → ℕ) → (Fin m → Fin 2 → ℕ) → ℝ
  range : ℝ
  range_nonnegative : 0 ≤ range
  score_bounds : ∀ i w y,0 ≤ score i w y ∧ score i w y ≤ range

namespace PreparedGame
variable {n m : ℕ} (G : PreparedGame n m)

def programs : Fin n ⊕ Fin m → Execution := Sum.elim G.focal G.opponent

def deadline (i : Fin n ⊕ Fin m) : ℝ≥0 := (G.programs i).count+1/2

def paymentTime : ℝ≥0 := ((∑ i,(G.programs i).count : ℕ) : ℝ≥0)+1

theorem deadline_window (i : Fin n ⊕ Fin m) :
    ((G.programs i).count : ℝ) < G.deadline i ∧
      (G.deadline i : ℝ) ≤ (G.programs i).count+1 := by
  simp only [deadline,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_div,
    NNReal.coe_one,NNReal.coe_ofNat]
  constructor <;> linarith

theorem deadline_le_payment (i : Fin n ⊕ Fin m) : G.deadline i ≤ G.paymentTime := by
  have h : (G.programs i).count ≤ ∑ j,(G.programs j).count:=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((G.programs j).count)) (Finset.mem_univ i)
  have hh : ((G.programs i).count : ℝ≥0) ≤ (∑ j,(G.programs j).count : ℕ):=by
    exact_mod_cast h
  dsimp only [deadline,paymentTime]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Symbol)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Symbol+4)))
  (complete : CompletedEquationGround ground)
  (v : (Fin n ⊕ Fin m) → Fin (viewCount Symbol+4) → PageFamily.Values)
  (Λ : ℝ) (hΛ : 0 ≤ Λ)

def quiet (i : Fin n ⊕ Fin m) :
    Receipt Symbol Ω (Fin m → Fin 2 → ℕ) ground.filtration where
  deadline:=G.deadline i
  paymentTime:=G.paymentTime
  payment_after_commitment:=G.deadline_le_payment i
  scale:=Λ
  scale_nonnegative:=hΛ
  record:=fun _ _ _ ↦ 0
  adapted:=measurable_const
  reward:=fun _ _ ↦ 0
  cost:=fun _ _ ↦ 0
  rewardCap:=0
  costCap:=0
  rewardCap_nonnegative:=le_rfl
  costCap_nonnegative:=le_rfl
  reward_bounds:=fun _ _ ↦ ⟨le_rfl,le_rfl⟩
  cost_bounds:=fun _ _ ↦ ⟨le_rfl,le_rfl⟩

def opponentRun (j : Fin m) :=
  receiptExperiment P σs hs ground complete (v (.inr j)) (G.opponent j).initial
    drawView bitGlyph (.write 1 ((G.opponent j).initial.view 1)) RandomInput.table
    (G.quiet ground Λ hΛ (.inr j))

def opponentRecord (ω : Ω) (j : Fin m) : Fin 2 → ℕ :=
  actualWords (G.opponentRun P σs hs ground complete v Λ hΛ j) (G.opponent j)
    (G.opponentRegisters j) ω

theorem opponent_record_adapted :
    @Measurable Ω (Fin m → Fin 2 → ℕ) (ground.filtration G.paymentTime) _
      (G.opponentRecord P σs hs ground complete v Λ hΛ) := by
  refine (@measurable_pi_iff Ω (Fin m) (fun _ ↦ Fin 2 → ℕ)
    (ground.filtration G.paymentTime) (fun _ ↦ inferInstance) _).mpr ?_
  intro j
  exact (committed_finite_adapted (G.opponentRun P σs hs ground complete v Λ hΛ j)
    (G.opponent j) (G.opponentRegisters j)).mono
      (ground.filtration.mono (G.deadline_le_payment (.inr j))) le_rfl

def focalInstrument (i : Fin n) :
    Receipt Symbol Ω (Fin m → Fin 2 → ℕ) ground.filtration where
  deadline:=G.deadline (.inl i)
  paymentTime:=G.paymentTime
  payment_after_commitment:=G.deadline_le_payment (.inl i)
  scale:=Λ
  scale_nonnegative:=hΛ
  record:=G.opponentRecord P σs hs ground complete v Λ hΛ
  adapted:=G.opponent_record_adapted P σs hs ground complete v Λ hΛ
  reward:=fun y s ↦ G.score i (fun k ↦ tapeIntegers (G.focal i).arithmetic s
    (G.focalRegisters i k)) y
  cost:=fun _ _ ↦ 0
  rewardCap:=G.range
  costCap:=0
  rewardCap_nonnegative:=G.range_nonnegative
  costCap_nonnegative:=le_rfl
  reward_bounds:=fun y _ ↦ G.score_bounds i _ y
  cost_bounds:=fun _ _ ↦ ⟨le_rfl,le_rfl⟩

def instruments : (Fin n ⊕ Fin m) →
    Receipt Symbol Ω (Fin m → Fin 2 → ℕ) ground.filtration :=
  Sum.elim (G.focalInstrument P σs hs ground complete v Λ hΛ) (G.quiet ground Λ hΛ ∘ Sum.inr)

def run (i : Fin n ⊕ Fin m) :=
  receiptExperiment P σs hs ground complete (v i) (G.programs i).initial
    drawView bitGlyph (.write 1 ((G.programs i).initial.view 1)) RandomInput.table
    (G.instruments P σs hs ground complete v Λ hΛ i)

def gross (i : Fin n) : Ω → ℝ :=
  receiptScore (G.run P σs hs ground complete v Λ hΛ (.inl i)) (G.focal i)
    (G.focalRegisters i) (G.opponentRecord P σs hs ground complete v Λ hΛ) (G.score i)

omit P σs hs ground complete v Λ hΛ in
def reference (i : Fin n) : ℝ := G.score i (idealWords (G.focal i) (G.focalRegisters i))
  (fun j ↦ idealWords (G.opponent j) (G.opponentRegisters j))

def loss (i : Fin n) : Ω → ℝ :=
  actualGameLossUntil P (G.run P σs hs ground complete v Λ hΛ (.inl i)) G.paymentTime

def total (i : Fin n) (ω : Ω) : ℝ :=
  Λ*G.gross P σs hs ground complete v Λ hΛ i ω-
    G.loss P σs hs ground complete v Λ hΛ i ω-paymentBaseline (Γ:=Symbol)

end PreparedGame
end
end MindFormal.A695LogicPaper.PaperGames
