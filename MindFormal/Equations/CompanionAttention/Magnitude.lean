/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.AdmittedMind

/-! A matched-state value comparison in the complete self-including pool.
This is instantaneous coefficient algebra; it assigns no later focus record. -/

namespace MindFormal.CompanionAttention
noncomputable section
open scoped BigOperators

theorem transform_monotone (ψ : InputTransform) : Monotone ψ.ψ := by
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [ψ.zero_of_nonpos a ha]
    exact ψ.nonneg b
  · have ha' : 0 < a := lt_of_not_ge ha
    rcases hab.eq_or_lt with h | h
    · rw [h]
    · exact (ψ.increasing ha' (ha'.trans h) h).le

theorem matched_target_advantage {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (I : EquationInstance N n T Λ J) (admitted : InstanceAdmission I)
    (u q : Fin N → ℝ) (sL sH : MindState (Fin N) n T Λ) (i : Fin N)
    (hu : ∀ j, 0 ≤ u j) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ))
    (hx : mindActivity sL = mindActivity sH)
    (hW : mindRelation sL = mindRelation sH)
    (hr : mindTrace sL = mindTrace sH)
    (hv : ∀ j, j ≠ i → mindValue sL j = mindValue sH j)
    (hi : ∀ b t, |mindValue sL i b t| ≤ |mindValue sH i b t|) :
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sL) i ≤
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sH) i ∧
    ∀ j, j ≠ i →
      normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sH) j ≤
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q sL) j := by
  classical
  let JL := assembledInputs I.drift u q sL
  let JH := assembledInputs I.drift u q sH
  have hm : JL i ≤ JH i := by
    apply transform_monotone I.transform
    change I.drive (u i) (q i) (mindValue sL i) + I.residue (mindTrace sL i) +
      ∑ j, mindRelation sL i j * mindActivity sL j ≤
        I.drive (u i) (q i) (mindValue sH i) + I.residue (mindTrace sH i) +
          ∑ j, mindRelation sH i j * mindActivity sH j
    rw [hx, hW, hr]
    linarith [admitted.drive_magnitude_monotone (u i) (hu i) (q i) (hq i) _ _ hi]
  have he (j) (hj : j ≠ i) : JH j = JL j := by
    dsimp [JH, JL, assembledInputs, rawInput, EquationInstance.drift]
    rw [hx, hW, hr, hv j hj]
  have hJL (j) : 0 ≤ JL j := I.transform.nonneg _
  have hJH (j) : 0 ≤ JH j := I.transform.nonneg _
  have hpL := pool_pos I.activity.σ JL I.activity.σ_pos hJL
  have hpH := pool_pos I.activity.σ JH I.activity.σ_pos hJH
  have hsum : (∑ j, (JH j - JL j)) = JH i - JL i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [he j hj, sub_self]
    · simp
  have hp : pool I.activity.σ JH = pool I.activity.σ JL + (JH i - JL i) := by
    simp only [Finset.sum_sub_distrib] at hsum
    dsimp [pool]
    linarith
  have hown : JL i ≤ pool I.activity.σ JL := by
    have hsingle : JL i ≤ ∑ j, JL j :=
      Finset.single_le_sum (fun j _ ↦ hJL j) (Finset.mem_univ i)
    dsimp [pool]
    linarith [I.activity.σ_pos]
  constructor
  · apply max_le_max _ le_rfl
    apply sub_le_sub_right
    apply (div_le_div_iff₀ hpL hpH).mpr
    rw [hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hown)]
  · intro j hj
    unfold normalizedTarget
    change max (JH j / pool I.activity.σ JH - I.activity.g) 0 ≤
      max (JL j / pool I.activity.σ JL - I.activity.g) 0
    rw [he j hj]
    apply max_le_max _ le_rfl
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_left (hJL j) hpL
    rw [hp]
    linarith

end
end MindFormal.CompanionAttention
