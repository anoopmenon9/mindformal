import MindFormal.Chapters.Ch07Concepts.CoholdingReference
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false

/-! The rectangular constants printed in CT1 C6, for the declared
one-trace, identity-response formation subclass. These estimates use all
signed relation and value coordinates and the full normalized pool. -/

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

variable {N : ℕ}

/-- Physical source box: only I and D4 are constrained to the orthant. -/
def InFormationBox (X K V : ℝ) (s : CoholdingExample.State N) : Prop :=
  (∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ X) ∧
  (∀ i, 0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ X) ∧
  (∀ i j, |mindRelation s i j| ≤ K) ∧
  ∀ i, |mindValue s i 0 ()| ≤ V

theorem coordinate_distance (s t : CoholdingExample.State N)
    (c : CoordinateIndex (Fin N) 1 Unit Unit) :
    |s c - t c| ≤ ‖s - t‖ := norm_le_pi_norm (s - t) c

theorem product_difference (a b c d : ℝ) :
    |a * b - c * d| ≤ |a - c| * |b| + |c| * |b - d| := by
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]

theorem formation_prediction_bound {X K V : ℝ} (hK : 0 ≤ K)
    {s : CoholdingExample.State N} (hs : InFormationBox X K V s) (i : Fin N) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ N * K * X := by
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, K * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hs.1 j).1]
      exact mul_le_mul (hs.2.2.1 i j) (hs.1 j).2 (hs.1 j).1 hK
    _ = _ := by simp; ring

theorem formation_prediction_difference {X K V : ℝ} (hK : 0 ≤ K)
    {s t : CoholdingExample.State N} (hs : InFormationBox X K V s)
    (ht : InFormationBox X K V t) (i : Fin N) :
    |(∑ j, mindRelation s i j * mindActivity s j) -
      ∑ j, mindRelation t i j * mindActivity t j| ≤
        N * (X + K) * ‖s - t‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j -
        mindRelation t i j * mindActivity t j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, (X + K) * ‖s - t‖ := by
      apply Finset.sum_le_sum
      intro j hj
      apply (product_difference _ _ _ _).trans
      rw [abs_of_nonneg (hs.1 j).1]
      have hw := coordinate_distance s t (.inl (i, j))
      have hx := coordinate_distance s t (.inr (.inl j))
      change |mindRelation s i j - mindRelation t i j| ≤ ‖s - t‖ at hw
      change |mindActivity s j - mindActivity t j| ≤ ‖s - t‖ at hx
      calc
        _ ≤ ‖s - t‖ * X + K * ‖s - t‖ :=
          add_le_add (mul_le_mul hw (hs.1 j).2 (hs.1 j).1 (norm_nonneg _))
            (mul_le_mul (ht.2.2.1 i j) hx (abs_nonneg _) hK)
        _ = _ := by ring
    _ = _ := by simp; ring

/-- Exact native II formula, retaining its diagonal, prediction and
binding writers and permitting either sign of every carried relation. -/
theorem formation_relation (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (s : CoholdingExample.State N) (i j : Fin N) :
    assembledDrift (coefficients N P e) U 0 s (.inl (i, j)) =
      (P.m : ℝ) * ((1 / 10 : ℝ) * mindTrace s j () *
        (U i - ∑ l, mindRelation s i l * mindActivity s l) +
      (9 / 10 : ℝ) * mindActivity s i * (mindTrace s j () - mindRelation s i j)) := by
  simp only [assembledDrift, Sum.elim_inl, coefficients_gain,
    coefficients_presence, coefficients_drive, coefficients_beta,
    Pi.zero_apply, zero_div, add_zero]
  ring

/-- Exact D4 coefficient; its derivative is never supplied as an
independent learning primitive. -/
theorem formation_trace (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (s : CoholdingExample.State N) (i : Fin N) :
    assembledDrift (coefficients N P e) U 0 s (.inr (.inr (.inr (i, ())))) =
      (P.rate : ℝ) * (mindActivity s i - mindTrace s i ()) := rfl

/-- Complete native III, including presence velocity and every
contributor, with zero physical primary delivery during formation. -/
theorem formation_value (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (s : CoholdingExample.State N) (hs : ∀ i l, 0 ≤ mindTrace s i l) (i : Fin N) :
    assembledDrift (coefficients N P e) U 0 s (.inr (.inr (.inl (i, 0, ())))) =
      mindTrace s i () * ∑ j, ((P.rate : ℝ) *
        (mindActivity s j - mindTrace s j ()) - mindTrace s j ()) * mindValue s j 0 () := by
  change (coefficients N P e).presence _ * (coefficients N P e).η 0 *
    (coefficients N P e).response _ 0 = _
  rw [coefficients_presence, coefficients_response]
  have heta : (coefficients N P e).η 0 = 1 := by
    norm_num [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
      EquationInstance.drift, rationalData]
  have htau : (coefficients N P e).τ () = 1 := by
    norm_num [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
      EquationInstance.drift, rationalData]
  rw [heta]
  change mindTrace s i () * 1 * (assembledResidual (coefficients N P e) U s () 0) = _
  simp only [mul_one, assembledResidual, coefficients_reward, zero_add,
    coefficients_presence, assembledPresenceRate, Fintype.sum_unique,
    coefficients_presenceDerivative N P e _ (fun l ↦ hs _ l), coefficients_rate,
    one_mul, htau, div_one]

end
end MindFormal.ConceptPreparation
