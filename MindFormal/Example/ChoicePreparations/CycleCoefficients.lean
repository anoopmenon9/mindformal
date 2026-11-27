import MindFormal.Example.ChoicePreparations.CycleExperiment

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set
open scoped NNReal BigOperators

/-- The whole source II, with both predictive and binding terms. -/
theorem relation_drift (u q : Fin 6 → ℝ) (s : MindState (Fin 6) 2 Unit Unit) (i j : Fin 6) :
    assembledDrift mind.drift u q s (.inl (i,j)) =
      ((1/100) * mindTrace s j () *
        (drive (u i) (q i) (mindValue s i) - ∑ k, mindRelation s i k * mindActivity s k) +
        (99/100) * mindActivity s i * (mindTrace s j () - mindRelation s i j)) / 100 := by
  norm_num [assembledDrift, mind, EquationInstance.drift, data, RationalMind.toInstance]
  ring

theorem presence_rate (s : MindState (Fin 6) 2 Unit Unit)
    (hs : ∀ i, 0 ≤ mindTrace s i) (i : Fin 6) :
    assembledPresenceRate mind.drift s i = 10 * (mindActivity s i - mindTrace s i ()) := by
  have hp : mind.drift.presenceDerivative (mindTrace s i) () = 1 := by
    change (data.drift data_admissible).presenceDerivative (mindTrace s i) () = 1
    rw [data.presenceDerivative_eq data_admissible _ (hs i)]
    norm_num [data]
  simp only [assembledPresenceRate, Fintype.sum_unique, hp]
  norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance]

/-- Complete III includes both the trace derivative and its horizon loss.
The offered menus have no primary delivery, while every bank keeps learning. -/
theorem value_drift (m : Fin 3) (q : Fin 6 → ℝ) (s : MindState (Fin 6) 2 Unit Unit)
    (hs : ∀ i, 0 ≤ mindTrace s i) (i : Fin 6) (b : Fin 2) :
    assembledDrift mind.drift (input m) q s (.inr (.inr (.inl (i,b,())))) =
      mindTrace s i () / 1000000 *
        ∑ j, (10 * mindActivity s j - 11 * mindTrace s j ()) * mindValue s j b () := by
  have hr := congrFun (reward_zero m) b
  change mind.drift.presence (mindTrace s i) * mind.drift.η b *
    mind.drift.response (assembledResidual mind.drift (input m) s ()) b = _
  have hid (v : Fin 2 → ℝ) : mind.drift.response v b = v b := by
    fin_cases b <;> simp [mind, EquationInstance.drift, data, RationalMind.toInstance]
  rw [hid]
  unfold assembledResidual
  rw [hr]
  simp only [Pi.zero_apply, zero_add, presence_rate s hs]
  have hp (r : Unit → ℝ) : mind.drift.presence r = r () := by
    simp [mind, EquationInstance.drift, data, RationalMind.toInstance]
  simp only [hp]
  have hη : mind.drift.η b = 1/1000000 := by
    norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance]
  have hτ : mind.drift.τ () = 1 := by
    norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance]
  rw [hη, hτ]
  change mindTrace s i () * (1/1000000) *
    (∑ j, (10 * (mindActivity s j - mindTrace s j ()) - mindTrace s j () / 1) *
      mindValue s j b ()) = _
  simp only [div_one]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

theorem initialLink_bound (i j : Fin 6) : |(initialLink i j : ℝ)| ≤ 4 := by
  unfold initialLink
  split_ifs <;> norm_num

/-- A convenient primitive box for the short cycle experiment. It is
the existing OwnBox geometry; its closure is derived in CycleBox. -/
abbrev InBox (s : MindState (Fin 6) 2 Unit Unit) : Prop :=
  InCorridorBox start.val (901/1000) (901/1000) (1/50) (3/2000) s

theorem relation_bound {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s) (i j : Fin 6) :
    |mindRelation s i j| ≤ 201/50 := by
  have hd := hs.2.2.1 i j
  rw [start_arrays.2.2.2] at hd
  have hh := abs_add_le (mindRelation s i j - (initialLink i j : ℝ)) (initialLink i j : ℝ)
  rw [sub_add_cancel] at hh
  linarith [initialLink_bound i j]

theorem prediction_bound {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s) (i : Fin 6) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ 6 * (201/50) * (901/1000) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin 6, (201/50:ℝ) * (901/1000) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hs.1 j).1]
      exact mul_le_mul (relation_bound hs i j) (hs.1 j).2 (hs.1 j).1 (by norm_num)
    _ = _ := by norm_num

/-- Uniform complete II bound on the whole proposed box and every focus
mode. Initial inhibition, both writers and all six input coordinates remain. -/
theorem relation_cap {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s)
    (u q : Fin 6 → ℝ) (hu : 0 ≤ u) (hu1 : ∀ i, u i ≤ 1)
    (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) (i j : Fin 6) :
    |assembledDrift mind.drift u q s (.inl (i,j))| ≤ 1/20 := by
  have hd : |drive (u i) (q i) (mindValue s i)| ≤ 10201/10000 := by
    have hb := drive_bounds (u := u i) (hq i) (mindValue s i)
    rw [abs_of_nonneg ((hu i).trans hb.1)]
    linarith [hu1 i]
  have hp := prediction_bound hs i
  have hw := relation_bound hs i j
  have hx := hs.1 i
  have hr := hs.2.1 j ()
  rw [relation_drift, abs_div, abs_of_pos (by norm_num : (0:ℝ)<100)]
  apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)).trans
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<1/100),
    abs_of_pos (by norm_num : (0:ℝ)<99/100), abs_of_nonneg hr.1, abs_of_nonneg hx.1]
  have ha := abs_sub_le (drive (u i) (q i) (mindValue s i)) 0
    (∑ k, mindRelation s i k * mindActivity s k)
  have hb := abs_sub_le (mindTrace s j ()) 0 (mindRelation s i j)
  simp only [sub_zero, zero_sub, abs_neg] at ha hb
  rw [abs_of_nonneg hr.1] at hb
  have ha' := ha.trans (add_le_add hd hp)
  have hb' := hb.trans (add_le_add hr.2 hw)
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ)≤1/100))
    ha' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ (1/100)*(901/1000))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by norm_num : (0:ℝ)≤99/100))
    hb' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ (99/100)*(901/1000))
  linarith

/-- The full two-kind III bill stays far inside the .0015 bank box. -/
theorem value_cap {s : MindState (Fin 6) 2 Unit Unit} (hs : InBox s)
    (m : Fin 3) (q : Fin 6 → ℝ) (i : Fin 6) (b : Fin 2) :
    |assembledDrift mind.drift (input m) q s (.inr (.inr (.inl (i,b,()))))| ≤ 1/1000000 := by
  have hv (j : Fin 6) : |mindValue s j b ()| ≤ 3/2000 := by
    simpa only [start_arrays.2.2.1, sub_zero] using hs.2.2.2 j b ()
  have hdiff (j : Fin 6) : |10 * mindActivity s j - 11 * mindTrace s j ()| ≤ 11*(901/1000) := by
    rw [abs_le]
    have hx := hs.1 j
    have hr := hs.2.1 j ()
    constructor <;> linarith
  have hsum : |∑ j, (10 * mindActivity s j - 11 * mindTrace s j ()) * mindValue s j b ()| ≤
      6*(11*(901/1000))*(3/2000) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin 6, (11*(901/1000):ℝ)*(3/2000) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hdiff j) (hv j) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  rw [value_drift m q s (fun j l ↦ (hs.2.1 j l).1), abs_mul, abs_div,
    abs_of_nonneg (hs.2.1 i ()).1, abs_of_pos (by norm_num : (0:ℝ)<1000000)]
  have h := mul_le_mul (div_le_div_of_nonneg_right (hs.2.1 i ()).2 (by norm_num))
    hsum (abs_nonneg _) (by norm_num : (0:ℝ)≤(901/1000)/1000000)
  linarith

end
end MindFormal.ChoicePreparations.Cycle
