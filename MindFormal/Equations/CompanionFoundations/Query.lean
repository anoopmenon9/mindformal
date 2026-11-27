import MindFormal.Equations.CompanionFoundations.Coefficients
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

def raw (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) : C → ℝ :=
  rawInput (drive d u q s) (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s)

omit [Fintype Λ] in
theorem raw_attention (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    raw d u (Function.update q i 1) s i - raw d u (Function.update q i 0) s i =
      d.drive (u i) 1 (mindValue s i) - d.drive (u i) 0 (mindValue s i) := by
  simp only [raw, rawInput, drive, Function.update_self]
  ring

/-- Changing the one declared binary attention coordinate changes only its
raw input. If its transformed input changes by b, the full pool changes by
b; the numerator and denominator remain inside I's positive-part cutoff. -/
theorem attention_field (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    let J₀ := assembledInputs d u (Function.update q i 0) s
    let J₁ := assembledInputs d u (Function.update q i 1) s
    let b := J₁ i - J₀ i
    (∀ j, J₁ j = J₀ j + if j = i then b else 0) ∧
      pool d.activity.σ J₁ = pool d.activity.σ J₀ + b ∧
      ∀ j, assembledDrift d u (Function.update q i 1) s (.inr (.inl j)) =
        d.activity.ν *
          (max ((J₀ j + if j = i then b else 0) /
            (pool d.activity.σ J₀ + b) - d.activity.g) 0 - mindActivity s j) := by
  dsimp only
  let J₀ := assembledInputs d u (Function.update q i 0) s
  let J₁ := assembledInputs d u (Function.update q i 1) s
  have hsame (j : C) (hji : j ≠ i) : J₁ j = J₀ j := by
    simp only [J₀, J₁, assembledInputs, rawInput, Function.update_of_ne hji]
  have hj (j : C) : J₁ j = J₀ j + if j = i then J₁ i - J₀ i else 0 := by
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji, hsame j hji]
  have hs : pool d.activity.σ J₁ = pool d.activity.σ J₀ + (J₁ i - J₀ i) := by
    unfold pool
    have hh : (∑ j, J₁ j) - ∑ j, J₀ j = J₁ i - J₀ i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · intro j _ hji
        rw [hsame j hji, sub_self]
      · simp
    linarith
  refine ⟨hj,hs,?_⟩
  intro j
  change d.activity.ν * (normalizedTarget d.activity.σ d.activity.g J₁ j - _) = _
  rw [normalizedTarget, hs, hj]

end
end MindFormal.CompanionFoundations
