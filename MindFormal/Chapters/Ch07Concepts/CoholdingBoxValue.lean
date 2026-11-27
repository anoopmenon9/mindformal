import MindFormal.Chapters.Ch07Concepts.CoholdingBoxActivity
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

variable {N : ℕ}

def valueCoefficient (P : Parameters) (s : CoholdingExample.State N) (j : Fin N) : ℝ :=
  (P.rate : ℝ) * (mindActivity s j - mindTrace s j ()) - mindTrace s j ()

theorem valueCoefficient_bound (P : Parameters) {X K V : ℝ}
    {s : CoholdingExample.State N} (hs : InFormationBox X K V s) (j : Fin N) :
    |valueCoefficient P s j| ≤ (2 * (P.rate : ℝ) + 1) * X := by
  have hr : 0 ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
  calc
    _ ≤ |(P.rate : ℝ) * (mindActivity s j - mindTrace s j ())| + |mindTrace s j ()| := abs_sub _ _
    _ = (P.rate : ℝ) * |mindActivity s j - mindTrace s j ()| + mindTrace s j () := by
      rw [abs_mul, abs_of_nonneg hr, abs_of_nonneg (hs.2.1 j).1]
    _ ≤ (P.rate : ℝ) * (|mindActivity s j| + |mindTrace s j ()|) + mindTrace s j () :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) hr) le_rfl
    _ ≤ (P.rate : ℝ) * (X + X) + X := by
      rw [abs_of_nonneg (hs.1 j).1, abs_of_nonneg (hs.2.1 j).1]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hs.1 j).2 (hs.2.1 j).2) hr)
        (hs.2.1 j).2
    _ = _ := by ring

theorem valueCoefficient_difference (P : Parameters) (s t : CoholdingExample.State N)
    (j : Fin N) :
    |valueCoefficient P s j - valueCoefficient P t j| ≤
      (2 * (P.rate : ℝ) + 1) * ‖s - t‖ := by
  have hr : 0 ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
  have hx := coordinate_distance s t (.inr (.inl j))
  have htrace := coordinate_distance s t (.inr (.inr (.inr (j, ()))))
  calc
    _ = |(P.rate : ℝ) * ((mindActivity s j - mindActivity t j) -
        (mindTrace s j () - mindTrace t j ())) -
        (mindTrace s j () - mindTrace t j ())| := by
      congr 1; dsimp only [valueCoefficient]; ring
    _ ≤ |(P.rate : ℝ) * ((mindActivity s j - mindActivity t j) -
        (mindTrace s j () - mindTrace t j ()))| +
        |mindTrace s j () - mindTrace t j ()| := abs_sub _ _
    _ ≤ (P.rate : ℝ) * (|mindActivity s j - mindActivity t j| +
        |mindTrace s j () - mindTrace t j ()|) + |mindTrace s j () - mindTrace t j ()| := by
      rw [abs_mul, abs_of_nonneg hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) hr) le_rfl
    _ ≤ (P.rate : ℝ) * (‖s - t‖ + ‖s - t‖) + ‖s - t‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx htrace) hr) htrace
    _ = _ := by ring

def formationResidual (P : Parameters) (s : CoholdingExample.State N) : ℝ :=
  ∑ j, valueCoefficient P s j * mindValue s j 0 ()

theorem formationResidual_bound (P : Parameters) {X K V : ℝ}
    (hX : 0 ≤ X) {s : CoholdingExample.State N}
    (hs : InFormationBox X K V s) :
    |formationResidual P s| ≤ N * (2 * (P.rate : ℝ) + 1) * X * V := by
  have hr : 0 ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
  calc
    _ ≤ ∑ j, |valueCoefficient P s j * mindValue s j 0 ()| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ((2 * (P.rate : ℝ) + 1) * X) * V :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (valueCoefficient_bound P hs j) (hs.2.2.2 j)
          (abs_nonneg _) (mul_nonneg (by positivity) hX)
    _ = _ := by simp; ring

theorem formationResidual_difference (P : Parameters) {X K V : ℝ}
    (hX : 0 ≤ X) {s t : CoholdingExample.State N}
    (hs : InFormationBox X K V s) (ht : InFormationBox X K V t) :
    |formationResidual P s - formationResidual P t| ≤
      N * (2 * (P.rate : ℝ) + 1) * (V + X) * ‖s - t‖ := by
  have hr : 0 ≤ (P.rate : ℝ) := by exact_mod_cast P.rate_pos.le
  unfold formationResidual
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |valueCoefficient P s j * mindValue s j 0 () -
        valueCoefficient P t j * mindValue t j 0 ()| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, (2 * (P.rate : ℝ) + 1) * (V + X) * ‖s - t‖ := by
      apply Finset.sum_le_sum
      intro j hj
      have hv := coordinate_distance s t (.inr (.inr (.inl (j, 0, ()))))
      calc
        _ ≤ |valueCoefficient P s j - valueCoefficient P t j| * |mindValue s j 0 ()| +
            |valueCoefficient P t j| * |mindValue s j 0 () - mindValue t j 0 ()| :=
          product_difference _ _ _ _
        _ ≤ ((2 * (P.rate : ℝ) + 1) * ‖s - t‖) * V +
            ((2 * (P.rate : ℝ) + 1) * X) * ‖s - t‖ :=
          add_le_add (mul_le_mul (valueCoefficient_difference P s t j) (hs.2.2.2 j)
            (abs_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))
            (mul_le_mul (valueCoefficient_bound P ht j) hv (abs_nonneg _)
              (mul_nonneg (by positivity) hX))
        _ = _ := by ring
    _ = _ := by simp; ring

/-- CT1's full L_v, with η=τ=1 and zero primary delivery. The first
summand pays change of receiver presence; the second pays every residual
coefficient and value, including its signed carried entry. -/
theorem formation_value_difference (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    {X K V : ℝ} (hX : 0 ≤ X) {s t : CoholdingExample.State N}
    (hs : InFormationBox X K V s) (ht : InFormationBox X K V t) (i : Fin N) :
    |assembledDrift (coefficients N P e) U 0 s (.inr (.inr (.inl (i, 0, ())))) -
      assembledDrift (coefficients N P e) U 0 t (.inr (.inr (.inl (i, 0, ()))))| ≤
        sourceLv N P X V * ‖s - t‖ := by
  have htrace := coordinate_distance s t (.inr (.inr (.inr (i, ()))))
  have htphys : ∀ j l, 0 ≤ mindTrace t j l := fun j l ↦ by
    cases l; exact (ht.2.1 j).1
  have hsphys : ∀ j l, 0 ≤ mindTrace s j l := fun j l ↦ by
    cases l; exact (hs.2.1 j).1
  rw [formation_value P e U s hsphys, formation_value P e U t htphys]
  change |mindTrace s i () * formationResidual P s - mindTrace t i () * formationResidual P t| ≤ _
  calc
    _ ≤ |mindTrace s i () - mindTrace t i ()| * |formationResidual P s| +
        |mindTrace t i ()| * |formationResidual P s - formationResidual P t| :=
      product_difference _ _ _ _
    _ ≤ ‖s - t‖ * (N * (2 * (P.rate : ℝ) + 1) * X * V) +
        X * (N * (2 * (P.rate : ℝ) + 1) * (V + X) * ‖s - t‖) := by
      apply add_le_add
      · exact mul_le_mul htrace (formationResidual_bound P hX hs) (abs_nonneg _) (norm_nonneg _)
      · have hrt : |mindTrace t i ()| ≤ X := by
          rw [abs_of_nonneg (ht.2.1 i).1]; exact (ht.2.1 i).2
        exact mul_le_mul hrt (formationResidual_difference P hX hs ht) (abs_nonneg _) hX
    _ = _ := by dsimp only [sourceLv]; ring

end
end MindFormal.ConceptPreparation
