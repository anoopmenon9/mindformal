import MindFormal.Example.A617Choice.TrainingCoefficients
import MindFormal.Example.A617Choice.Baseline
import MindFormal.Run.A617Choice.Saturation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Finset
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

theorem primary_card : (primarySet d).card = 2 := by
  simp [primarySet, primaryPort, Fin.ext_iff]

def trainInput (U : ℝ) (dose : Fin 2 → Fin d → ℝ) (e : Fin d) (i : Fin (d + 3)) : ℝ :=
  (if i = e.castAdd 3 then U else 0) +
    ∑ b : Fin 2, if i = primaryPort d b then P.dp * dose b e else 0

theorem option_not_primary (e : Fin d) : e.castAdd 3 ∉ primarySet d := by
  simp [primarySet, primaryPort, Fin.ext_iff]
  omega

theorem train_input_option (U : ℝ) (dose : Fin 2 → Fin d → ℝ) (e : Fin d) :
    trainInput P U dose e (e.castAdd 3) = U := by
  have hh (b : Fin 2) : e.castAdd 3 ≠ primaryPort d b := by
    intro h
    exact option_not_primary e (h.symm ▸ primary_mem d b)
  simp [trainInput, hh]

theorem train_input_primary (U : ℝ) (dose : Fin 2 → Fin d → ℝ) (e : Fin d) (b : Fin 2) :
    trainInput P U dose e (primaryPort d b) = P.dp * dose b e := by
  have hne : primaryPort d b ≠ e.castAdd 3 := by
    intro h
    exact option_not_primary e (h ▸ primary_mem d b)
  simp only [trainInput, ite_eq_right hne, zero_add]
  rw [Fin.sum_univ_two]
  fin_cases b <;> simp [primaryPort, Fin.ext_iff]

/-- The selected/rival load calculation of RT1.12, with every primary
and every positive pool term retained. The received-input inequalities
are primitive bounds on the actual delivered program and its return. -/
theorem training_target_bound {U D εA X K : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ εA) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hclear : (d + 3 : ℝ) * K * X < U * P.ε₀)
    (s : State d)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hW : ∀ i j, |mindRelation s i j| ≤ K)
    (u q : Fin (d + 3) → ℝ) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (e : Fin d)
    (hue : u (e.castAdd 3) = U)
    (hur : ∀ i, i ≠ e.castAdd 3 →
      u i ≤ εA + (if i ∈ primarySet d then P.dp * D else 0)) (i : Fin (d + 3)) :
    |normalizedTarget P.base.activity.σ P.base.activity.g
      (assembledInputs (driftData P) u q s) i -
      (if e.castAdd 3 = i then 1 - P.base.activity.g else 0)| ≤
      (P.base.activity.σ + (d + 3 : ℝ) * ((d + 3 : ℝ) * K * X) +
        2 * P.dp * D * (P.ε₀ + P.L) + (d + 3 : ℝ) * ((P.ε₀ + P.L) * εA + P.εF)) /
        (U * P.ε₀ - (d + 3 : ℝ) * K * X) := by
  let Z := assembledInputs (driftData P) u q s
  let V0 := (d + 3 : ℝ) * K * X
  let ED := (P.ε₀ + P.L) * εA + P.εF
  let C := P.dp * D * (P.ε₀ + P.L)
  have he0 := P.ε₀_pos.le
  have hL := P.L_pos.le
  have hF := P.εF_pos.le
  have hdp := P.dp_pos.le
  have hV : 0 ≤ V0 := by dsimp [V0]; positivity
  have hED : 0 ≤ ED := by dsimp [ED]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp (j : Fin (d + 3)) : |∑ k, mindRelation s j k * mindActivity s k| ≤ V0 :=
    prediction_bound s hx hW j
  have hd (j : Fin (d + 3)) := drive_bounds (ε₀ := P.ε₀) hL hF (hu j) (hq j) (mindValue s j)
  have hraw (j : Fin (d + 3)) : Z j =
      max (drive P.ε₀ P.L P.εF (u j) (q j) (mindValue s j) +
        ∑ k, mindRelation s j k * mindActivity s k) 0 := by
    simp [Z, assembledInputs, rawInput, driftData, canonicalPresenceData, EquationInstance.drift,
      mind, positivePartTransform, oneContentDriftData]
  have hZe : U * P.ε₀ - V0 ≤ Z (e.castAdd 3) := by
    rw [hraw, hue]
    have hh := (abs_le.mp (hp (e.castAdd 3))).1
    have hd' := (hd (e.castAdd 3)).1
    rw [hue] at hd'
    exact (by linarith : U * P.ε₀ - V0 ≤ _).trans (le_max_left _ _)
  have hZr (j : Fin (d + 3)) (hj : j ≠ e.castAdd 3) :
      Z j ≤ V0 + ED + (if j ∈ primarySet d then C else 0) := by
    rw [hraw]
    apply max_le
    · have hh := mul_le_mul_of_nonneg_right (hur j hj) (add_nonneg he0 hL)
      have hh' := (hd j).2
      have hh'' := (abs_le.mp (hp j)).2
      dsimp [ED, C]
      split_ifs at hh ⊢ <;> nlinarith
    · exact add_nonneg (add_nonneg hV hED) (by split_ifs <;> positivity)
  have hsump : (∑ j : Fin (d + 3), if j ∈ primarySet d then C else 0) = 2 * C := by
    rw [ ← Finset.sum_filter]
    simp [primary_card]
  have hsum : (∑ j ∈ univ.erase (e.castAdd 3), Z j) ≤ (d + 3 : ℝ) * (V0 + ED) + 2 * C := by
    calc
      _ ≤ ∑ j ∈ univ.erase (e.castAdd 3), (V0 + ED + (if j ∈ primarySet d then C else 0)) :=
        sum_le_sum fun j hj ↦ hZr j (ne_of_mem_erase hj)
      _ ≤ ∑ j : Fin (d + 3), (V0 + ED + (if j ∈ primarySet d then C else 0)) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ ↦
          add_nonneg (add_nonneg hV hED) (by split_ifs <;> positivity))
      _ = _ := by rw [sum_add_distrib, hsump]; simp; ring
  apply saturated_target P.base.activity.σ_pos P.base.activity.g_pos P.base.activity.g_lt_one
    (sub_pos.mpr hclear) Z (fun j ↦ by rw [hraw]; exact le_max_right _ _)
    (e.castAdd 3) hZe
  dsimp [V0, ED, C] at hsum ⊢
  linarith

end
end MindFormal.A617Choice.TrainingFamily
