import MindTag
import MindFormal.Run.A695GamesRoles.RoleBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeRoles
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB)}
  {required : (a : A) → Finset (Fin (N a))} {H : ℝ≥0} (D : Bounds E required H)

/-- AS2.3 retains the complete target and original-loading enclosure,
both continuations, every carrier and one common failure bill. The read
does not certify a semantic correspondence; that remains the declared read. -/
@[clause "23.7" 13]
theorem result_23_7_13_L697 (hH : 0 < H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧
      1 - price D ≤ μ.real good ∧
      (∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
          readMargin E required side t ω a i ≤ upperMargin D side ω t a i) ∧
      (∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a role cue meaning,
        margin role cue meaning (lowerMargin D side ω t a) ≤
          margin role cue meaning (readMargin E required side t ω a) ∧
        margin role cue meaning (readMargin E required side t ω a) ≤
          margin role cue meaning (upperMargin D side ω t a)) := role_enclosure D hH

/-- AS2.4's clipped sufficient classification, including singleton time
intervals and arbitrary finite carrier sets. No independent absences. -/
@[clause "23.7" 14]
theorem result_23_7_14_L697 (hH : 0 < H) (G : Finset A)
    (cue : (a : G) → required a.val) (meaning : (a : G) → Finset (required a.val))
    (side : Bool) (a b : ℝ≥0) (hb : b ≤ H) :
    max 0 (μ.real (certainUnrecognized cue meaning D side a b) - price D) ≤
      μ.real (groupUnrecognized (E := E) cue meaning side a b) :=
  (unrecognized_probability D hH G cue meaning side a b hb).1

/-- AS2.4's necessary classification with the same, once-charged price. -/
@[clause "23.7" 15]
theorem result_23_7_15_L697 (hH : 0 < H) (G : Finset A)
    (cue : (a : G) → required a.val) (meaning : (a : G) → Finset (required a.val))
    (side : Bool) (a b : ℝ≥0) (hb : b ≤ H) :
    μ.real (groupUnrecognized (E := E) cue meaning side a b) ≤
      min 1 (μ.real (possibleUnrecognized cue meaning D side a b) + price D) :=
  (unrecognized_probability D hH G cue meaning side a b hb).2

end
end MindFormal.A695GamesRoles
