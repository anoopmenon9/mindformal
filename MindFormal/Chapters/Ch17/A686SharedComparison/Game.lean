import MindFormal.Chapters.Ch17.A686SharedComparison.HeldSearch
import MindFormal.Chapters.Ch17.A640SharedReports.OppositeStandards

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A686SharedComparison
noncomputable section
open A640Standards.HeldPool A640SharedReports.HeldStandards
open scoped BigOperators

/-- Two identical minds repeat the declared held query. These profiles are
computed from the actual search decoder, not prescribed independently. -/
def repeatedProfile (P : ℝ) : Fin 2 → Fin 2 := fun _ ↦ heldAct P

/-- The deterministic repeated comparison law, on the original full menu. -/
def repeatedJoint (P : ℝ) : (Fin 2 → Fin 2) → ℝ := point (repeatedProfile P)

def repeatedMarginal (P : ℝ) (i : Fin 2) : Fin 2 → ℝ := point (repeatedProfile P i)

/-- Symmetric two-player payoff table, with each player's own action first. -/
def pairPayoff (u : Fin 2 → Fin 2 → ℝ) (i : Fin 2) (s : Fin 2 → Fin 2) : ℝ :=
  u (s i) (s (1 - i))

def repeatedNash (P : ℝ) (u : Fin 2 → Fin 2 → ℝ) : Prop :=
  Games.NashTest (repeatedJoint P) (repeatedMarginal P)
    (Games.gamePayoff (repeatedMarginal P) (pairPayoff u))

theorem point_probability {X : Type*} [Fintype X] (a : X) :
    FiniteDecision.Probability (point a) := by
  classical
  constructor
  · intro x
    unfold point
    split_ifs <;> norm_num
  · simp [point]

/-- All unilateral menu deviations are tested; point_nash_iff also covers
all mixed deviations by the installed BestReply probability contract. -/
theorem repeated_nash_iff (P : ℝ) (u : Fin 2 → Fin 2 → ℝ) :
    repeatedNash P u ↔ NashPair u (heldAct P) (heldAct P) := by
  rw [repeatedNash]
  change Games.NashTest (point (repeatedProfile P))
    (fun i ↦ point (repeatedProfile P i))
    (Games.gamePayoff (fun i ↦ point (repeatedProfile P i)) (pairPayoff u)) ↔ _
  rw [point_nash_iff]
  simp [pairPayoff, repeatedProfile, NashPair, Fin.forall_fin_succ]

/-- P: the same two RM1.18 held searches and fixed deadline/priority, two
identical minds repeating that eligible query, with each displayed payoff
table fixed before comparing. H: the deterministic repeated-comparison
corner only; no native reset, independent noise, invariant existence or
convergence is inferred. Steps: none. C: the actual search events decode to
(1,1) / (0,0); their full-menu joint laws are the corresponding product point
masses. On these laws NashTest checks every unilateral (hence mixed)
deviation: dominant act2 gives diffuse only, dominant act1 focused only,
coordination both, strict anti-coordination neither. Arbitrary pair payoffs
are tested by the exact point_nash_iff condition, not a learned value rank. -/
@[clause "19.27" 82]
theorem result_19_27_82_L687 :
    ((heldSearch 3 3).event = some (Real.log (7 / 4), 1) ∧
     (heldSearch (9 / 2) 3).event = some (Real.log (23 / 5), 0) ∧
     heldChoice 3 3 = some 1 ∧ heldChoice (9 / 2) 3 = some 0 ∧
     heldAct 3 = 1 ∧ heldAct (9 / 2) = 0) ∧
    repeatedProfile 3 = (fun _ ↦ 1) ∧ repeatedProfile (9 / 2) = (fun _ ↦ 0) ∧
    (∀ P : ℝ, FiniteDecision.Probability (repeatedJoint P) ∧
      ∀ i, FiniteDecision.Probability (repeatedMarginal P i)) ∧
    (∀ P : ℝ, ∀ s : Fin 2 → Fin 2,
      repeatedJoint P s = ∏ i, repeatedMarginal P i (s i)) ∧
    (∀ P : ℝ, ∀ u : Fin 2 → Fin 2 → ℝ,
      repeatedNash P u ↔ ∀ i d,
        pairPayoff u i (Function.update (repeatedProfile P) i d) ≤
          pairPayoff u i (repeatedProfile P)) ∧
    (repeatedNash 3 (dominant 1) ∧ ¬repeatedNash (9 / 2) (dominant 1)) ∧
    (repeatedNash (9 / 2) (dominant 0) ∧ ¬repeatedNash 3 (dominant 0)) ∧
    (repeatedNash 3 coordinate ∧ repeatedNash (9 / 2) coordinate) ∧
    (¬repeatedNash 3 anticordinate ∧ ¬repeatedNash (9 / 2) anticordinate) := by
  have hd := held_binding.2.2.2.2.1
  have hf := held_binding.2.2.2.2.2
  have cases := A640SharedReports.HeldStandards.result_game_19_27_82_L642
  refine ⟨held_binding, by funext i; exact hd, by funext i; exact hf,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P
    exact ⟨point_probability _, fun i ↦ point_probability _⟩
  · intro P s
    exact point_product (repeatedProfile P) s
  · intro P u
    exact point_nash_iff (repeatedProfile P) (pairPayoff u)
  · simpa only [repeated_nash_iff, hd, hf] using cases.1
  · simpa only [repeated_nash_iff, hd, hf] using cases.2.1
  · simpa only [repeated_nash_iff, hd, hf] using cases.2.2.1.symm
  · simpa only [repeated_nash_iff, hd, hf] using cases.2.2.2.symm

end
end MindFormal.A686SharedComparison
