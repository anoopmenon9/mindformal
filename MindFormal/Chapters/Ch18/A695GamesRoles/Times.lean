import MindTag
import MindFormal.Run.A695GamesRoles.RoleTimes

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeRoles
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Nonempty A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB)}
  {required : (a : A) → Finset (Fin (N a))} {H : ℝ≥0} (D : Bounds E required H)

/-- AS2.2's first-role distribution is bracketed by the complete lower
and upper reference-hit events, with AS1.10's common finite price.
The cue-only, finite-meaning and concurrent-recognition roles are separate;
time-zero hits and absence through H are included. -/
@[clause "23.7" 12]
theorem result_23_7_12_L697 (hH : 0 < H) (side everyone : Bool) (role : Role)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (t : ℝ≥0) (ht : t ≤ H) :
    max 0 (μ.real (roleBoundHit D false side everyone role cue meaning t) - price D) ≤
      μ.real {ω | first E required side everyone role cue meaning ω ≤ t} ∧
    μ.real {ω | first E required side everyone role cue meaning ω ≤ t} ≤
      min 1 (μ.real (roleBoundHit D true side everyone role cue meaning t) + price D) :=
  role_first_bracket D hH side everyone role cue meaning t ht

/-- MM1/MM2's absence projection uses targets/loadings from this same
coupled world and its common preparation/transmission/calibration event.
For scale chi its AS1 price is evaluated with those actual scaled loading
bounds; a sum of individual *isolated* absence probabilities is not used. -/
@[clause "23.7" 38]
theorem result_23_7_38_L697 (hH : 0 < H) (side : Bool)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (ceilings : ∀ ω ∈ D.enclosure, ∀ t ≤ H, ∀ a,
      margin .meaning (cue a) (meaning a) (upperMargin D side ω t a) < (0 : WithBot ℝ))
    (χ : ℝ) (hχ : 0 < χ) (unscaled : ReadCoordinate required → ℝ)
    (positive : ∀ k, 0 < unscaled k)
    (scaling : ∀ k, D.loading k = χ * unscaled k) :
    let K := fun k : ReadCoordinate required ↦ D.allowance k ^ 2 /
      (8 * A641Awareness.activityVariance (unscaled k)
        ((E k.1).observed.member k.2.1).activity.ν H)
    (∀ k, 0 < K k) ∧
      1 - min 1 (D.failure + ∑ k, 2 * Real.exp (-K k / χ ^ 2)) ≤
        μ.real {ω | (H : WithTop ℝ≥0) < first E required side false .meaning cue meaning ω} :=
  scaled_role_absence D hH side cue meaning ceilings χ hχ unscaled positive scaling

end
end MindFormal.A695GamesRoles
