import MindFormal.Run.A709HeldConcepts.PreparedRead
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A709HeldConcepts
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Additional native feature-preparation certificate. Its equations
refer to the actual prepared full state and its evaluated drives, traces
and learned rows; no raw-difference or boundary assertion is a field. -/
structure AffinePreparation
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (P : ∀ z, PreparedRead (E z) a) (D : Set ℝ) (L R : Fin (N a)) where
  features : Finset (Fin (N a))
  intercept : Fin (N a) → ℝ
  slope : Fin (N a) → ℝ
  drive : Fin (N a) → ℝ
  residue : Fin (N a) → ℝ
  learned : Fin (N a) → Fin (N a) → ℝ
  outside_features : ∀ j ∉ features, slope j = 0
  activity : ∀ z ∈ D, ∀ j,
    mindActivity (P z).state j = intercept j + slope j * z
  rows : ∀ z ∈ D, ∀ i, i = L ∨ i = R → ∀ j,
    mindRelation (P z).state i j = learned i j
  drives : ∀ z ∈ D, ∀ j, j = L ∨ j = R →
    ((E z).observed.member a).drift.drive ((P z).input j) ((P z).focus j)
      (mindValue (P z).state j) = drive j
  residues : ∀ z ∈ D, ∀ j, j = L ∨ j = R →
    ((E z).observed.member a).drift.residue (mindTrace (P z).state j) = residue j

namespace AffinePreparation
variable {E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {P : ∀ z, PreparedRead (E z) a} {D : Set ℝ} {L R : Fin (N a)}
  (Q : AffinePreparation E a P D L R)

def d0 : ℝ := Q.drive R - Q.drive L + Q.residue R - Q.residue L +
  ∑ j, (Q.learned R j - Q.learned L j) * Q.intercept j
def d1 : ℝ := ∑ j,
  (Q.learned R j - Q.learned L j) * Q.slope j

theorem raw_difference {z : ℝ} (hz : z ∈ D) :
    (P z).raw R - (P z).raw L = Q.d0 + Q.d1 * z := by
  simp only [PreparedRead.raw, rawInput]
  simp_rw [Q.drives z hz L (Or.inl rfl), Q.drives z hz R (Or.inr rfl),
    Q.residues z hz L (Or.inl rfl), Q.residues z hz R (Or.inr rfl),
    Q.rows z hz L (Or.inl rfl), Q.rows z hz R (Or.inr rfl), Q.activity z hz,
    mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  dsimp [d0, d1]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

end AffinePreparation
end
end MindFormal.A709HeldConcepts
