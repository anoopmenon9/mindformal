import MindFormal.Example.A617Choice.TrainingReadInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.ReadData
noncomputable section
open Set Finset MeasureTheory A617Judgment.Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} {P : Parameters d} {reward : Fin 2 → Fin d → ℝ}
  {Q : Generator (Fin d)} {π : Fin d → ℝ} {T : ℝ≥0}
  {C : TrainingCertificate P reward Q π T} (R : ReadData C)

def blankInput : Fin (d + 3) → ℝ := blankReadInput P R.εR
def queryInput (ub : Fin (d + 3) → ℝ) : Fin (d + 3) → ℝ := ub + R.blankInput
def inputBox (ub : Fin (d + 3) → ℝ) : ℝ :=
  1 + ∑ a : Fin d, ‖trainInput P C.U reward a‖ + ‖R.blankInput‖ + ‖R.queryInput ub‖

theorem blankInput_nonnegative : 0 ≤ R.blankInput :=
  fun i ↦ (blankReadInput_bounds P R.εR_pos.le i).1

theorem queryInput_nonnegative (ub : Fin (d + 3) → ℝ) (hub : 0 ≤ ub) :
    0 ≤ R.queryInput ub := add_nonneg hub R.blankInput_nonnegative

theorem inputBox_bounds (ub : Fin (d + 3) → ℝ) :
    0 ≤ R.inputBox ub ∧ (∀ a, ‖trainInput P C.U reward a‖ ≤ R.inputBox ub) ∧
      ‖R.blankInput‖ ≤ R.inputBox ub ∧ ‖R.queryInput ub‖ ≤ R.inputBox ub := by
  have hs : 0 ≤ ∑ a : Fin d, ‖trainInput P C.U reward a‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB := norm_nonneg R.blankInput
  have hQ := norm_nonneg (R.queryInput ub)
  refine ⟨by unfold inputBox; positivity, ?_, ?_, ?_⟩
  · intro a
    have ha := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      norm_nonneg (trainInput P C.U reward i)) (Finset.mem_univ a)
    unfold inputBox
    linarith
  · unfold inputBox
    linarith
  · unfold inputBox
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (PageFamily.Coord (d + 3)))
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockSource B q (Q.markLaw q hq hcap))

def readWorld (K : ℕ) (hT : 0 < T) (hTK : (T : ℝ) < K) (initial : Fin d)
    (ub : Fin (d + 3) → ℝ) (hub : 0 ≤ ub) : ConstructedWorld (mind P) B :=
  world B q (Q.markLaw q hq hcap) clock P K T R.blank
    (show 0 < (T : ℝ) from hT) hTK initial (trainInput P C.U reward)
    R.blankInput (R.queryInput ub)
    (train_nonnegative P C.U_pos.le _ (fun k i ↦ (C.reward_bounds k i).1))
    R.blankInput_nonnegative (R.queryInput_nonnegative ub hub)
    (R.inputBox ub) (R.inputBox_bounds ub).1 (R.inputBox_bounds ub).2.1
    (R.inputBox_bounds ub).2.2.1 (R.inputBox_bounds ub).2.2.2 C.εA_pos

def readExperiment (hB : CompletedEquationGround B) (H : ℝ≥0)
    (K : ℕ) (hT : 0 < T) (hTK : (T : ℝ) < K) (initial : Fin d)
    (ub : Fin (d + 3) → ℝ) (hub : 0 ≤ ub) :=
  experiment B P hB H (R.readWorld B q hq hcap clock K hT hTK initial ub hub)

set_option maxHeartbeats 800000 in
-- Elaborating the full finite native records requires this budget.
/-- The constructed world gives the printed blank/query delivery and return
bounds on every original good path. They are derived from its strict-past
program and arbitrary native action history, without an input-enclosure premise. -/
theorem received_after (hB : CompletedEquationGround B) (H : ℝ≥0)
    (K : ℕ) (hT : 0 < T) (hTK : (T : ℝ) < K) (initial : Fin d)
    (ub : Fin (d + 3) → ℝ) (hub : 0 ≤ ub) (hp : ∀ k, ub (primaryPort d k) = 0)
    (ω : Ω)
    (hg : (R.readExperiment B q hq hcap clock hB H K hT hTK initial ub
      hub).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : (T : ℝ) < t) :
    let E := R.readExperiment B q hq hcap clock hB H K hT hTK initial ub hub
    let base : Fin (d + 3) → ℝ := if t ≤ T + R.blank then 0 else ub
    (∀ i, 0 ≤ (E.supportHistory ω).input t i - base i ∧
      (E.supportHistory ω).input t i - base i ≤ R.extra) ∧
    ∀ k, |(E.supportHistory ω).input t (primaryPort d k) / P.dp| ≤ R.delivered := by
  intro E base
  let W := R.readWorld B q hq hcap clock K hT hTK initial ub hub
  let hist := actionPast t ((((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val)
  have hin : (E.supportHistory ω).input t =
      base + blankReadInput P R.εR +
        pulseReturn (primarySet d) C.εA (P.base.pause false) t hist := by
    change ((experiment B P hB H W).supportHistory ω).input t = _
    rw [own_input B P hB H W ω hg (T.coe_nonneg.trans ht.le)]
    dsimp only [W, readWorld]
    rw [world_program_return]
    simp only [program, not_le.mpr ht, ite_false]
    dsimp only [base]
    split_ifs
    · ext i
      simp only [Pi.add_apply, zero_add]
      rfl
    · rfl
  have hprim (k : Fin 2) : base (primaryPort d k) = 0 := by
    dsimp only [base]
    split_ifs
    · rfl
    · exact hp k
  have hb := received_read_bounds P R.εR_pos.le C.εA_pos.le base hprim
    (P.base.pause false) t hist
  rw [hin]
  refine ⟨hb.1, fun k ↦ ?_⟩
  rw [abs_of_nonneg (hb.2 k).1]
  exact (hb.2 k).2

end
end MindFormal.A617Choice.TrainingFamily.ReadData
