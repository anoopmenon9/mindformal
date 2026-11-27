import MindFormal.Chapters.Ch07Concepts.CoholdingBox
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set
open scoped BigOperators
open CoholdingExample

variable {N : ℕ}

def sourceLx (N : ℕ) (P : Parameters) (X K : ℝ) : ℝ :=
  (P.ν : ℝ) * (1 + ((N : ℝ) + 1) * N * (X + K) / (17 / 1000))
def sourceLr (P : Parameters) : ℝ := 2 * (P.rate : ℝ)
def sourceLW (N : ℕ) (P : Parameters) (U X K : ℝ) : ℝ :=
  (P.m : ℝ) * ((1 / 10 : ℝ) * (U + 2 * N * K * X + N * X ^ 2) +
    (9 / 10 : ℝ) * (3 * X + K))
def sourceLv (N : ℕ) (P : Parameters) (X V : ℝ) : ℝ :=
  N * X * (2 * (P.rate : ℝ) + 1) * V +
    X * N * (2 * (P.rate : ℝ) + 1) * (V + X)
def sourceLK (N : ℕ) (P : Parameters) (U X K V : ℝ) : ℝ :=
  max (max (sourceLx N P X K) (sourceLr P))
    (max (sourceLW N P U X K) (sourceLv N P X V))

theorem formation_inputs (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    (s : CoholdingExample.State N) (i : Fin N) :
    assembledInputs (coefficients N P e) U 0 s i =
      max (U i + ∑ j, mindRelation s i j * mindActivity s j) 0 := by
  simp only [assembledInputs, rawInput, coefficients_transform, coefficients_drive,
    coefficients_residue, Pi.zero_apply, zero_div, add_zero]

theorem formation_input_difference (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    {X K V : ℝ} (hK : 0 ≤ K) {s t : CoholdingExample.State N}
    (hs : InFormationBox X K V s) (ht : InFormationBox X K V t) (i : Fin N) :
    |assembledInputs (coefficients N P e) U 0 s i -
      assembledInputs (coefficients N P e) U 0 t i| ≤ N * (X + K) * ‖s - t‖ := by
  rw [formation_inputs, formation_inputs]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  simpa only [add_sub_add_left_eq_sub] using formation_prediction_difference hK hs ht i

theorem formation_relation_difference (P : Parameters) (e : ℝ) (U : Fin N → ℝ)
    {Ub X K V : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (hU : ∀ i, |U i| ≤ Ub)
    {s t : CoholdingExample.State N} (hs : InFormationBox X K V s)
    (ht : InFormationBox X K V t) (i j : Fin N) :
    |assembledDrift (coefficients N P e) U 0 s (.inl (i, j)) -
      assembledDrift (coefficients N P e) U 0 t (.inl (i, j))| ≤
        sourceLW N P Ub X K * ‖s - t‖ := by
  let D := ‖s - t‖
  let ps := ∑ l, mindRelation s i l * mindActivity s l
  let pt := ∑ l, mindRelation t i l * mindActivity t l
  have hps : |ps| ≤ N * K * X := formation_prediction_bound hK hs i
  have hpd : |ps - pt| ≤ N * (X + K) * D :=
    formation_prediction_difference hK hs ht i
  have he : |U i - ps| ≤ Ub + N * K * X :=
    (abs_sub _ _).trans (add_le_add (hU i) hps)
  have her : |(U i - ps) - (U i - pt)| ≤ N * (X + K) * D := by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hpd
  have hr : |mindTrace s j () - mindTrace t j ()| ≤ D :=
    coordinate_distance s t (.inr (.inr (.inr (j, ()))))
  have hx : |mindActivity s i - mindActivity t i| ≤ D :=
    coordinate_distance s t (.inr (.inl i))
  have hw : |mindRelation s i j - mindRelation t i j| ≤ D :=
    coordinate_distance s t (.inl (i, j))
  have hrt : |mindTrace t j ()| ≤ X := by
    rw [abs_of_nonneg (ht.2.1 j).1]; exact (ht.2.1 j).2
  have hxt : |mindActivity t i| ≤ X := by
    rw [abs_of_nonneg (ht.1 i).1]; exact (ht.1 i).2
  have hpred : |mindTrace s j () * (U i - ps) -
      mindTrace t j () * (U i - pt)| ≤
        (Ub + 2 * N * K * X + N * X ^ 2) * D := by
    calc
      _ ≤ |mindTrace s j () - mindTrace t j ()| * |U i - ps| +
          |mindTrace t j ()| * |(U i - ps) - (U i - pt)| := product_difference _ _ _ _
      _ ≤ D * (Ub + N * K * X) + X * (N * (X + K) * D) :=
        add_le_add (mul_le_mul hr he (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hrt her (abs_nonneg _) hX)
      _ = _ := by ring
  have hdist : |(mindTrace s j () - mindRelation s i j) -
      (mindTrace t j () - mindRelation t i j)| ≤ 2 * D := by
    calc
      _ = |(mindTrace s j () - mindTrace t j ()) -
          (mindRelation s i j - mindRelation t i j)| := by congr 1; ring
      _ ≤ |mindTrace s j () - mindTrace t j ()| +
          |mindRelation s i j - mindRelation t i j| := abs_sub _ _
      _ ≤ D + D := add_le_add hr hw
      _ = _ := by ring
  have hdiff : |mindTrace s j () - mindRelation s i j| ≤ X + K := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (hs.2.1 j).1]
    exact add_le_add (hs.2.1 j).2 (hs.2.2.1 i j)
  have hbind : |mindActivity s i * (mindTrace s j () - mindRelation s i j) -
      mindActivity t i * (mindTrace t j () - mindRelation t i j)| ≤ (3 * X + K) * D := by
    calc
      _ ≤ |mindActivity s i - mindActivity t i| * |mindTrace s j () - mindRelation s i j| +
          |mindActivity t i| * |(mindTrace s j () - mindRelation s i j) -
            (mindTrace t j () - mindRelation t i j)| := product_difference _ _ _ _
      _ ≤ D * (X + K) + X * (2 * D) :=
        add_le_add (mul_le_mul hx hdiff (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hxt hdist (abs_nonneg _) hX)
      _ = _ := by ring
  have hm : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
  rw [formation_relation, formation_relation, ← mul_sub, abs_mul, abs_of_nonneg hm]
  calc
    _ ≤ (P.m : ℝ) * ((1 / 10 : ℝ) * ((Ub + 2 * N * K * X + N * X ^ 2) * D) +
        (9 / 10 : ℝ) * ((3 * X + K) * D)) := by
      apply mul_le_mul_of_nonneg_left _ hm
      calc
        _ = |(1 / 10 : ℝ) * (mindTrace s j () * (U i - ps) - mindTrace t j () * (U i - pt)) +
            (9 / 10 : ℝ) * (mindActivity s i * (mindTrace s j () - mindRelation s i j) -
              mindActivity t i * (mindTrace t j () - mindRelation t i j))| := by
          congr 1; dsimp only [ps, pt]; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add
          (by simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using
            mul_le_mul_of_nonneg_left hpred (by norm_num : (0 : ℝ) ≤ 1 / 10))
          (by simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)] using
            mul_le_mul_of_nonneg_left hbind (by norm_num : (0 : ℝ) ≤ 9 / 10)))
    _ = _ := by dsimp only [sourceLW, D]; ring

end
end MindFormal.ConceptPreparation
