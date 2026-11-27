import MindFormal.Run.A678NativeRoles.Roles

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

/-- One original-row event brackets every actual coordinate and therefore
the cue, meaning and within-member recognition margins simultaneously. -/
theorem role_enclosure (hH : 0 < H) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ D.enclosure ∧
      1 - price D ≤ μ.real good ∧
      (∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
          readMargin E required side t ω a i ≤ upperMargin D side ω t a i) ∧
      (∀ ω ∈ good, ∀ side (t : ℝ≥0), t ≤ H → ∀ a role cue meaning,
        margin role cue meaning (lowerMargin D side ω t a) ≤
          margin role cue meaning (readMargin E required side t ω a) ∧
        margin role cue meaning (readMargin E required side t ω a) ≤
          margin role cue meaning (upperMargin D side ω t a)) := by
  obtain ⟨good, hm, he, hp, hb⟩ := joint_certificate D hH
  refine ⟨good, hm, he, hp, hb, ?_⟩
  intro ω hω side t ht a role cue meaning
  exact ⟨margin_mono _ _ _ (fun i ↦ (hb ω hω side t ht a i).1),
    margin_mono _ _ _ (fun i ↦ (hb ω hω side t ht a i).2)⟩

theorem unrecognized_probability (hH : 0 < H) (G : Finset A)
    (cue : (a : G) → required a.val) (meaning : (a : G) → Finset (required a.val))
    (side : Bool) (a b : ℝ≥0) (hb : b ≤ H) :
    max 0 (μ.real (certainUnrecognized cue meaning D side a b) - price D) ≤
      μ.real (groupUnrecognized (E := E) cue meaning side a b) ∧
    μ.real (groupUnrecognized (E := E) cue meaning side a b) ≤
      min 1 (μ.real (possibleUnrecognized cue meaning D side a b) + price D) := by
  obtain ⟨good, hm, _, hp, hg⟩ := joint_certificate D hH
  have hs := unrecognized_inclusions cue meaning D good hg side a b hb
  exact ⟨branch_transfer μ good _ _ hm hp hs.1,
    upper_transfer μ good _ _ hm hp hs.2⟩

end
end MindFormal.A695GamesRoles
