import MindFormal.Tools.A640ImaginedGoal.Pool
import MindFormal.Equations.AdmittedMind
import MindFormal.Run.PhysicalNativeReads
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C T Λ : Type*} {n : ℕ} [Fintype C]

/-- Only the pulse coefficient changes. Every other coefficient, including
the complete primary reward, both II terms and all III horizons, is retained. -/
def pulseData (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (strength : ℝ) : MindDriftData C n T Λ :=
  {d with drive := fun u q v ↦ (u + strength * q) * (1 + F v)}

theorem transform_monotone (ψ : InputTransform) : Monotone ψ.ψ := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [ψ.zero_of_nonpos x hx]
    exact ψ.nonneg y
  · exact ψ.increasing.monotoneOn (lt_of_not_ge hx)
      ((lt_of_not_ge hx).trans_le hxy) hxy

theorem unfocused_coefficients [Fintype Λ] (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (a b : ℝ) (u : C → ℝ) (s : MindState C n T Λ) :
    assembledDrift (pulseData d F a) u 0 s =
      assembledDrift (pulseData d F b) u 0 s := by
  have hi : assembledInputs (pulseData d F a) u 0 s =
      assembledInputs (pulseData d F b) u 0 s := by
    funext i
    change d.transform.ψ ((u i + a * 0) * (1 + F (mindValue s i)) +
      d.residue (mindTrace s i) + ∑ j, mindRelation s i j * mindActivity s j) =
      d.transform.ψ ((u i + b * 0) * (1 + F (mindValue s i)) +
      d.residue (mindTrace s i) + ∑ j, mindRelation s i j * mindActivity s j)
    simp
  funext c
  rcases c with ij | (i | (ikt | il))
  · change ((1 - d.β) * d.presence (mindTrace s ij.2) *
        ((u ij.1 + a * 0) * (1 + F (mindValue s ij.1)) -
          ∑ j, mindRelation s ij.1 j * mindActivity s j) +
        d.β * mindActivity s ij.1 * (d.presence (mindTrace s ij.2) - mindRelation s ij.1 ij.2)) *
        d.gain (fun t k ↦ |assembledResidual d u s t k|) = _
    simp only [assembledDrift, Sum.elim_inl, pulseData, Pi.zero_apply, mul_zero, add_zero]
    rfl
  · change d.activity.ν * (normalizedTarget d.activity.σ d.activity.g
        (assembledInputs (pulseData d F a) u 0 s) i - mindActivity s i) = _
    rw [hi]
    rfl
  · rfl
  · rfl

omit [Fintype C] in
theorem absent_drive (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (strength : ℝ) (v : Fin n → T → ℝ) :
    (pulseData d F strength).drive 0 0 v = 0 := by simp [pulseData]

omit [Fintype C] in
theorem pulse_increment (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (a b u : ℝ) (v : Fin n → T → ℝ) :
    (pulseData d F b).drive u 1 v - (pulseData d F a).drive u 1 v =
      (b - a) * (1 + F v) := by simp only [pulseData, mul_one]; ring

theorem matched_writer [Fintype Λ] (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (a b : ℝ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) :
    assembledDrift (pulseData d F b) u q s (.inl (i, j)) -
      assembledDrift (pulseData d F a) u q s (.inl (i, j)) =
        d.gain (fun t k ↦ |assembledResidual d u s t k|) * (1 - d.β) *
          d.presence (mindTrace s j) * ((b - a) * q i * (1 + F (mindValue s i))) := by
  simp only [assembledDrift, Sum.elim_inl, pulseData, assembledResidual,
    assembledPresenceRate]
  ring

theorem matched_value [Fintype Λ] (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (a b : ℝ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (k : Fin n) (t : T) :
    assembledDrift (pulseData d F b) u q s (.inr (.inr (.inl (i, k, t)))) =
      assembledDrift (pulseData d F a) u q s (.inr (.inr (.inl (i, k, t)))) := rfl

theorem matched_trace [Fintype Λ] (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (a b : ℝ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (l : Λ) :
    assembledDrift (pulseData d F b) u q s (.inr (.inr (.inr (i, l)))) =
      assembledDrift (pulseData d F a) u q s (.inr (.inr (.inr (i, l)))) := rfl

theorem transformed_increment (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (hF : ∀ v, 0 ≤ F v)
    {a b : ℝ} (hab : a ≤ b) (u : C → ℝ) (s : MindState C n T Λ) (i : C) :
    0 ≤ assembledInputs (pulseData d F b) u (fun j ↦ if j = i then 1 else 0) s i -
      assembledInputs (pulseData d F a) u (fun j ↦ if j = i then 1 else 0) s i := by
  apply sub_nonneg.mpr
  apply transform_monotone
  dsimp [assembledInputs, rawInput, pulseData]
  simp only [ite_true, mul_one]
  have hp := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 + F (mindValue s i) by
    linarith [hF (mindValue s i)])
  nlinarith

theorem other_input (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (a b : ℝ) (u : C → ℝ)
    (s : MindState C n T Λ) (i j : C) (hji : j ≠ i) :
    assembledInputs (pulseData d F b) u (fun k ↦ if k = i then 1 else 0) s j =
      assembledInputs (pulseData d F a) u (fun k ↦ if k = i then 1 else 0) s j := by
  simp [assembledInputs, rawInput, pulseData, hji]

theorem pool_increment (d : MindDriftData C n T Λ)
    (F : (Fin n → T → ℝ) → ℝ) (a b : ℝ) (u : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    pool d.activity.σ (assembledInputs (pulseData d F b) u
      (fun j ↦ if j = i then 1 else 0) s) =
    pool d.activity.σ (assembledInputs (pulseData d F a) u
      (fun j ↦ if j = i then 1 else 0) s) +
    (assembledInputs (pulseData d F b) u (fun j ↦ if j = i then 1 else 0) s i -
      assembledInputs (pulseData d F a) u (fun j ↦ if j = i then 1 else 0) s i) := by
  have hs := Finset.sum_sub_distrib (s := Finset.univ)
    (f := assembledInputs (pulseData d F b) u (fun j ↦ if j = i then 1 else 0) s)
    (g := assembledInputs (pulseData d F a) u (fun j ↦ if j = i then 1 else 0) s)
  have he : ∑ j : C, (assembledInputs (pulseData d F b) u
      (fun k ↦ if k = i then 1 else 0) s j - assembledInputs (pulseData d F a) u
      (fun k ↦ if k = i then 1 else 0) s j) =
      assembledInputs (pulseData d F b) u (fun k ↦ if k = i then 1 else 0) s i -
      assembledInputs (pulseData d F a) u (fun k ↦ if k = i then 1 else 0) s i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [other_input d F a b u s i j hji, sub_self]
    · simp
  dsimp only [pool]
  linarith

end
end MindFormal.A640ImaginedGoal
