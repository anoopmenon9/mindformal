import MindFormal.Example.A705SupportChoices.FiveRace
import MindFormal.Example.A705SupportChoices.FiveWorld

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: one mind's run through the first cycle as checked data. A case is a mind's
preparation (seeded or not) and the number `k` of its partners whose prepared last free
commitment is the new act. Its data are the bands through four exposures (rise, plateau,
drain) and the free window, with the checks the kernel decides: every stretch, the
requested act's race at each exposure, the quiet drains, the free race by the larger value,
and the compared contrast at the free release within `1/16` of FM1.3's
`ϱ²V(0) + (1-ϱ²)Δ` with `ϱ = 1/2`, `V(0) = ±4`, `Δ = 2k - 4`. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

/-- The calendar's inputs as rationals. -/
def cueU (e : ℕ) : Fin 3 → ℚ := v3 (if e % 2 = 0 then 1 else 0) (if e % 2 = 0 then 0 else 1) 0
def payU (e : ℕ) (y : ℚ) : Fin 3 → ℚ := v3 (if e % 2 = 0 then 1 else 0) (if e % 2 = 0 then 0 else 1) (y / 10 ^ 4)
def zeroU : Fin 3 → ℚ := v3 0 0 0
def offerU : Fin 3 → ℚ := v3 1 1 0

/-- The payoff of the requested act of exposure `e` with `k` partners new. -/
def payY (k e : ℕ) : ℚ := if e % 2 = 0 then 4 - k else k

/-- The prepared compared values. -/
def startV (seed : Bool) : Fin 3 → ℚ := if seed then v3 0 4 0 else v3 4 0 0

/-- The entering bands contain the prepared start. -/
def StartOK (seed : Bool) (S : Bands) : Prop :=
  ∀ i, S.ml i ≤ 0 ∧ 0 ≤ S.mh i ∧ S.rl i ≤ 0 ∧ 0 ≤ S.rh i ∧ S.wl i ≤ startV seed i ∧ startV seed i ≤ S.wh i

/-- FM1.3's contrast after two blocks and the free act it selects. -/
def refOf (seed : Bool) (k : ℕ) : ℚ := (if seed then 1 else -1) + 3 / 4 * (2 * k - 4)
def winnerOf (seed : Bool) (k : ℕ) : Fin 3 := if 0 < refOf seed k then 1 else 0
def otherOf (w : Fin 3) : Fin 3 := if w = 1 then 0 else 1

/-- One case's data. -/
structure CaseData where
  S0 : Bands
  R : ℕ → List (Phase × Bands)
  P : ℕ → List (Phase × Bands)
  D : ℕ → List (Phase × Bands)
  Q : List (Phase × Bands)

namespace CaseData

/-- The bands entering each exposure, and at the end of its rise, plateau and drain. -/
def startR (C : CaseData) : ℕ → Bands
  | 0 => C.S0
  | e + 1 => lastB (lastB (lastB (startR C e) (C.R e)) (C.P e)) (C.D e)

variable (C : CaseData)

def endR (e : ℕ) : Bands := lastB (C.startR e) (C.R e)
def endP (e : ℕ) : Bands := lastB (C.endR e) (C.P e)
def endD (e : ℕ) : Bands := lastB (C.endP e) (C.D e)

theorem startR_succ (e : ℕ) : C.startR (e + 1) = C.endD e := rfl

end CaseData

/-- The requested act's race in a rise: other outputs quiet on its first two phases, the
act's guard at or above zero at the end of the second, at `1/8` after the start. -/
def riseB (w : Fin 3) (S : Bands) (L : List (Phase × Bands)) (s : ℚ) : Bool :=
  match L with
  | (P1, S1) :: (P2, S2) :: _ => decide (rivalB S P1 w) && decide (rivalB S1 P2 w) && decide (qualB S2 w) &&
      decide (P1.a = s) && decide (P2.a = P1.b) && decide (P2.b = s + 1 / 8)
  | _ => false

/-- The drain's last phase covers `[s+105, s+110]` and is quiet. -/
def drainB (S : Bands) (L : List (Phase × Bands)) (s : ℚ) : Bool :=
  match (triples S L).getLast? with
  | some p => decide (quietB p.2.1 p.1) && decide (p.1.a ≤ s + 105) && decide (p.1.b = s + 110)
  | none => false

/-- The compared contrast at the free release within `1/16` of FM1.3's. -/
def contrastOK (S : Bands) (ref : ℚ) : Prop :=
  ref - 1 / 16 ≤ S.wl 1 - S.wh 0 - 2 * pw ∧ S.wh 1 - S.wl 0 + 2 * pw ≤ ref + 1 / 16

instance (S ref) : Decidable (contrastOK S ref) := by unfold contrastOK; infer_instance

/-- One exposure's checks. -/
def ExpoOK (k : ℕ) (C : CaseData) (e : ℕ) : Prop :=
  pieceB (cueU e) (C.startR e) (C.R e) = true ∧ startT (110 * e) (C.R e) = 110 * e ∧
    endT (110 * e) (C.R e) = 110 * e + 2 ∧
  pieceB (payU e (payY k e)) (C.endR e) (C.P e) = true ∧ startT (110 * e + 2) (C.P e) = 110 * e + 2 ∧
    endT (110 * e + 2) (C.P e) = 110 * e + 100 ∧
  pieceB zeroU (C.endP e) (C.D e) = true ∧ startT (110 * e + 100) (C.D e) = 110 * e + 100 ∧
    endT (110 * e + 100) (C.D e) = 110 * e + 110 ∧
  riseB (if e % 2 = 0 then 0 else 1) (C.startR e) (C.R e) (110 * e) = true ∧
    drainB (C.endP e) (C.D e) (110 * e) = true

instance (k C e) : Decidable (ExpoOK k C e) := by unfold ExpoOK; infer_instance

/-- THE CASE CHECK. -/
def CaseOK (seed : Bool) (k : ℕ) (C : CaseData) : Prop :=
  StartOK seed C.S0 ∧ ExpoOK k C 0 ∧ ExpoOK k C 1 ∧ ExpoOK k C 2 ∧ ExpoOK k C 3 ∧
  pieceB offerU (C.endD 3) C.Q = true ∧ startT 440 C.Q = 440 ∧ endT 440 C.Q = 440 + 1 / 5 ∧
  (∀ p ∈ triples (C.endD 3) C.Q, domB p.2.1 p.1 (winnerOf seed k) (otherOf (winnerOf seed k))) ∧
  qualB (lastB (C.endD 3) C.Q) (winnerOf seed k) ∧ contrastOK (C.endD 3) (refOf seed k)

instance (seed : Bool) (S : Bands) : Decidable (StartOK seed S) := by unfold StartOK; infer_instance
instance (seed k C) : Decidable (CaseOK seed k C) := by unfold CaseOK; infer_instance

end
end MindFormal.A705SupportChoices
