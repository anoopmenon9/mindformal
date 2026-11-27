import MindTag
import MindFormal.Run.A678NativeRoles.Roles

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise A678NativeRoles
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (required : (a : A) → Finset (Fin (N a))) (G : Finset A)
  (cue : (a : G) → required a.val) (meaning : (a : G) → Finset (required a.val))

/-- AS2.1 applies to each member's actual activity and own bar, with
concurrent recognition in that member. The last equivalence tests every
current meaning carrier; an empty list denotes missing representation. -/
@[clause "23.7" 18]
theorem result_23_7_18_L697 (side : Bool) (t : ℝ≥0) (ω : Ω) :
    ∀ a : G,
      (((0 : WithBot ℝ) ≤ margin .cue (cue a) (meaning a)
        (selectedMargin E required G side t ω a) ↔
          0 ≤ selectedMargin E required G side t ω a (cue a)) ∧
      ((0 : WithBot ℝ) ≤ margin .meaning (cue a) (meaning a)
        (selectedMargin E required G side t ω a) ↔
          ∃ i ∈ meaning a, 0 ≤ selectedMargin E required G side t ω a i) ∧
      ((0 : WithBot ℝ) ≤ margin .recognized (cue a) (meaning a)
        (selectedMargin E required G side t ω a) ↔
          0 ≤ selectedMargin E required G side t ω a (cue a) ∧
            ∃ i ∈ meaning a, 0 ≤ selectedMargin E required G side t ω a i)) ∧
      (margin .meaning (cue a) (meaning a)
        (selectedMargin E required G side t ω a) < (0 : WithBot ℝ) ↔
          ∀ i ∈ meaning a, selectedMargin E required G side t ω a i < 0) := by
  intro a
  exact ⟨signs _ _ _, carrierMargin_neg _ _⟩

/-- AS2.5: current presence in every selected mind is the current minimum,
for all three roles, including empty meaning lists. -/
@[clause "23.7" 19]
theorem result_23_7_19_L697 [Nonempty G] (role : Role) (side : Bool)
    (t : ℝ≥0) (ω : Ω) :
    (0 : WithBot ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun a : G ↦ margin role (cue a) (meaning a)
        (selectedMargin E required G side t ω a)) ↔
      ∀ a : G, (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a)
        (selectedMargin E required G side t ω a) :=
  (aligned_carrier_awareness _).1

/-- All absent requires a strictly negative maximum; equality is aware. -/
@[clause "23.7" 20]
theorem result_23_7_20_L697 [Nonempty G] (role : Role) (side : Bool)
    (t : ℝ≥0) (ω : Ω) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun a : G ↦ margin role (cue a) (meaning a)
        (selectedMargin E required G side t ω a)) < (0 : WithBot ℝ) ↔
      ∀ a : G, margin role (cue a) (meaning a)
        (selectedMargin E required G side t ω a) < (0 : WithBot ℝ) :=
  (aligned_carrier_awareness _).2.1

/-- AS2.5 on either side of the supplied native pair E: for the required
contents, nonempty finite group G, member-specific cue and meaning lists,
and current time/sample, the chosen role is present in some selected mind
iff the current maximum of its margins is nonnegative. This applies to cue,
meaning and concurrent recognition, retaining empty meaning lists as bottom
margins. Equality to the bar counts as presence. -/
@[clause "23.7" 21]
theorem result_23_7_21_L697 [Nonempty G] (role : Role) (side : Bool)
    (t : ℝ≥0) (ω : Ω) :
    (0 : WithBot ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun a : G ↦ margin role (cue a) (meaning a)
        (selectedMargin E required G side t ω a)) ↔
      ∃ a : G, (0 : WithBot ℝ) ≤ margin role (cue a) (meaning a)
        (selectedMargin E required G side t ω a) :=
  (aligned_carrier_awareness _).2.2

end
end MindFormal.A695GamesRoles
