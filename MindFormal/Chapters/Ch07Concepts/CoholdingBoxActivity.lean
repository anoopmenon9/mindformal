import MindFormal.Chapters.Ch07Concepts.CoholdingBoxBounds
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

variable {N : ℕ}

/-- The complete normalized pool is compared before activity relaxation.
The source's printed coefficient allows an extra nonnegative N(X+K)/σ. -/
theorem formation_target_difference (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    {X K V : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) {s t : CoholdingExample.State N}
    (hs : InFormationBox X K V s) (ht : InFormationBox X K V t) (i : Fin N) :
    |normalizedTarget (17 / 1000) (1 / 10) (assembledInputs (coefficients N P e) U 0 s) i -
      normalizedTarget (17 / 1000) (1 / 10) (assembledInputs (coefficients N P e) U 0 t) i| ≤
        (((N : ℝ) + 1) * N * (X + K) / (17 / 1000)) * ‖s - t‖ := by
  have hnn (z : CoholdingExample.State N) (j : Fin N) :
      0 ≤ assembledInputs (coefficients N P e) U 0 z j := by
    rw [formation_inputs]; exact le_max_right _ _
  have hsum : ∑ j, |assembledInputs (coefficients N P e) U 0 s j -
      assembledInputs (coefficients N P e) U 0 t j| ≤
        (N : ℝ) * (N * (X + K) * ‖s - t‖) := by
    calc
      _ ≤ ∑ _ : Fin N, N * (X + K) * ‖s - t‖ :=
        Finset.sum_le_sum fun j _ ↦ formation_input_difference P e U hK hs ht j
      _ = _ := by simp
  calc
    _ ≤ (1 / (17 / 1000 : ℝ)) * ∑ j,
        |assembledInputs (coefficients N P e) U 0 s j -
          assembledInputs (coefficients N P e) U 0 t j| :=
      normalizedTarget_lipschitz (by norm_num) _ _ (hnn s) (hnn t) i
    _ ≤ (1 / (17 / 1000 : ℝ)) * ((N : ℝ) * (N * (X + K) * ‖s - t‖)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by
      have hp : 0 ≤ (N : ℝ) * (X + K) * ‖s - t‖ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hX hK)) (norm_nonneg _)
      nlinarith

theorem formation_activity_difference (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    {X K V : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) {s t : CoholdingExample.State N}
    (hs : InFormationBox X K V s) (ht : InFormationBox X K V t) (i : Fin N) :
    |assembledDrift (coefficients N P e) U 0 s (.inr (.inl i)) -
      assembledDrift (coefficients N P e) U 0 t (.inr (.inl i))| ≤
        sourceLx N P X K * ‖s - t‖ := by
  let Ts := normalizedTarget (17 / 1000) (1 / 10)
    (assembledInputs (coefficients N P e) U 0 s) i
  let Tt := normalizedTarget (17 / 1000) (1 / 10)
    (assembledInputs (coefficients N P e) U 0 t) i
  have hT : |Ts - Tt| ≤ (((N : ℝ) + 1) * N * (X + K) / (17 / 1000)) * ‖s - t‖ :=
    formation_target_difference P e U hX hK hs ht i
  have hx := coordinate_distance s t (.inr (.inl i))
  have hν : 0 ≤ (P.ν : ℝ) := by exact_mod_cast P.ν_pos.le
  have hcoef : (coefficients N P e).activity.ν = (P.ν : ℝ) ∧
      (coefficients N P e).activity.σ = (17 / 1000 : ℝ) ∧
      (coefficients N P e).activity.g = (1 / 10 : ℝ) := by
    norm_num [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
      EquationInstance.drift, rationalData]
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hcoef.1, hcoef.2.1, hcoef.2.2]
  change |(P.ν : ℝ) * (Ts - mindActivity s i) - (P.ν : ℝ) * (Tt - mindActivity t i)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hν]
  calc
    _ = (P.ν : ℝ) * |(Ts - Tt) - (mindActivity s i - mindActivity t i)| := by
      congr 2; ring
    _ ≤ (P.ν : ℝ) * (|Ts - Tt| + |mindActivity s i - mindActivity t i|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hν
    _ ≤ (P.ν : ℝ) * ((((N : ℝ) + 1) * N * (X + K) / (17 / 1000)) * ‖s - t‖ + ‖s - t‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hT hx) hν
    _ = _ := by dsimp only [sourceLx]; ring

theorem formation_trace_difference (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (s t : CoholdingExample.State N) (i : Fin N) :
    |assembledDrift (coefficients N P e) U 0 s (.inr (.inr (.inr (i, ())))) -
      assembledDrift (coefficients N P e) U 0 t (.inr (.inr (.inr (i, ()))))| ≤
        sourceLr P * ‖s - t‖ := by
  have hx := coordinate_distance s t (.inr (.inl i))
  have hr := coordinate_distance s t (.inr (.inr (.inr (i, ()))))
  have hrate : 0 ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
  rw [formation_trace, formation_trace, ← mul_sub, abs_mul, abs_of_nonneg hrate]
  calc
    _ = (P.rate : ℝ) * |(mindActivity s i - mindActivity t i) -
        (mindTrace s i () - mindTrace t i ())| := by congr 2; ring
    _ ≤ (P.rate : ℝ) * (|mindActivity s i - mindActivity t i| +
        |mindTrace s i () - mindTrace t i ()|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hrate
    _ ≤ (P.rate : ℝ) * (‖s - t‖ + ‖s - t‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hx hr) hrate
    _ = _ := by dsimp only [sourceLr]; ring

end
end MindFormal.ConceptPreparation
