import MindTag
import MindFormal.Tools.A640SharedReports.CommunicationGame

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.CommunicationGame
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A B:Type*}

/-- KM1.13. P: the declared complementary send/withhold game, with actual
benefit-minus-own-send-cost payoff on every profile. H: both named sender
roles exist and each positive cost is below the benefit. Steps: none. C:
the productive equilibrium and the exhaustive pure-equilibrium set. Own
Bool-menu deviations are exactly the insertion/withdrawal checks. This is
the declared comparison; native acquisition/payoff-fit is not inferred. -/
@[clause "19.28" 38]
theorem result_19_28_38_L642 {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB)
    (hbA:cA<b) (hbB:cB<b) (a:A) (d:B) :
    Nash b cA cB {a} {d} ∧
    (∀ s:Finset A,∀ t:Finset B,Nash b cA cB s t ↔
      (s=∅ ∧ t=∅) ∨ (∃ a,s={a}) ∧ ∃ d,t={d}) :=
  ⟨productive hcA hcB hbA hbB a d,pure_iff hcA hcB hbA hbB⟩

/-- The silent equilibrium is present even with both kinds. Each
unilateral sender receives no complementary benefit and pays its cost. -/
@[clause "19.28" 39]
theorem result_19_28_39_L642 {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB) :
    Nash b cA cB (∅:Finset A) (∅:Finset B) := silent hcA hcB

/-- The homogeneous A interface has no B label. The complete pure
own-menu Nash set is exactly all withholding; silence is not assumed. -/
@[clause "19.28" 40]
theorem result_19_28_40_L642 {b cA cB:ℝ} [IsEmpty B]
    (hcA:0<cA) (hcB:0<cB) (hbA:cA<b) (hbB:cB<b)
    (s:Finset A) (t:Finset B) : Nash b cA cB s t ↔ s=∅ ∧ t=∅ :=
  homogeneous_A hcA hcB hbA hbB s t

/-- The homogeneous B interface cannot supply the missing A label.
Its full pure equilibrium set is likewise exactly all withholding. -/
@[clause "19.28" 62]
theorem result_19_28_62_L642 {b cA cB:ℝ} [IsEmpty A]
    (hcA:0<cA) (hcB:0<cB) (hbA:cA<b) (hbB:cB<b)
    (s:Finset A) (t:Finset B) : Nash b cA cB s t ↔ s=∅ ∧ t=∅ :=
  homogeneous_B hcA hcB hbA hbB s t

/-- Mean actual task payoff: the productive equilibrium pays exactly two
send costs across all N members and is positive. Silent and homogeneous
equilibria have zero mean payoff. Changed crowding/reliability changes the
payoff interface and is not silently held fixed in a native comparison. -/
@[clause "19.28" 41]
theorem result_19_28_41_L642 [Fintype A] [Fintype B]
    {b cA cB:ℝ} (hcA:0<cA) (hcB:0<cB) (hbA:cA<b) (hbB:cB<b) (a:A) (d:B) :
    (meanPayoff b cA cB {a} {d}=b-(cA+cB)/(Fintype.card A+Fintype.card B:ℕ) ∧
      0 < meanPayoff b cA cB {a} {d}) ∧
    meanPayoff b cA cB (∅:Finset A) (∅:Finset B)=0 :=
  ⟨productive_mean hcA hcB hbA hbB a d,silent_mean b cA cB⟩

end
end MindFormal.A640SharedReports.CommunicationGame
