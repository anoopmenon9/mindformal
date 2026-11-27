import MindFormal.Example.A640ImaginedGoal.Field
import MindFormal.Run.A595Finite.Parameters
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped BigOperators

def box : Set State := {s | InCorridorBox 0 2 2 2 2 s}
def inputBox : Set (Fin 3 → ℝ) := {u | ∀ i, 0 ≤ u i ∧ u i ≤ 1}

theorem box_physical {s : State} (hs : s ∈ box) : PhysicalMindState s :=
  ⟨fun i ↦ (hs.1 i).1, fun i l ↦ (hs.2.1 i l).1⟩

theorem activity_bound {s : State} (hs : s ∈ box) (i : Fin 3) :
    |mindActivity s i| ≤ 2 :=
  (abs_of_nonneg (hs.1 i).1).le.trans (hs.1 i).2
theorem trace_bound {s : State} (hs : s ∈ box) (i : Fin 3) :
    |mindTrace s i ()| ≤ 2 :=
  (abs_of_nonneg (hs.2.1 i ()).1).le.trans (hs.2.1 i ()).2
theorem relation_bound {s : State} (hs : s ∈ box) (i j : Fin 3) :
    |mindRelation s i j| ≤ 2 := by simpa [mindRelation] using hs.2.2.1 i j
theorem value_bound {s : State} (hs : s ∈ box) (i : Fin 3) (b : Fin 2) :
    |mindValue s i b ()| ≤ 2 := by simpa [mindValue] using hs.2.2.2 i b ()

theorem prediction_bound {s : State} (hs : s ∈ box) (i : Fin 3) :
    |prediction s i| ≤ 12 := by
  calc
    _ ≤ ∑ j : Fin 3, |mindRelation s i j * mindActivity s j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (relation_bound hs i j) (activity_bound hs j)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    _ = _ := by norm_num

theorem residual_bound {u : Fin 3 → ℝ} (hu : u ∈ inputBox) {s : State}
    (hs : s ∈ box) (b : Fin 2) : |residual u s b| ≤ 25 := by
  have hc (j : Fin 3) : |mindActivity s j - 2 * mindTrace s j ()| ≤ 4 := by
    apply abs_le.mpr
    constructor <;> linarith [(hs.1 j).1, (hs.1 j).2,
      (hs.2.1 j ()).1, (hs.2.1 j ()).2]
  have hd : |if b = 0 then u 2 else u 2 / 2| ≤ 1 := by
    split_ifs
    · rw [abs_of_nonneg (hu 2).1]; exact (hu 2).2
    · rw [abs_of_nonneg (by linarith [(hu 2).1] : 0 ≤ u 2 / 2)]
      linarith [(hu 2).2]
  calc
    _ ≤ |if b = 0 then u 2 else u 2 / 2| +
        ∑ j : Fin 3, |(mindActivity s j - 2 * mindTrace s j ()) * mindValue s j b ()| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ 1 + ∑ _j : Fin 3, (8 : ℝ) := add_le_add hd (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hc j) (value_bound hs j b) (abs_nonneg _)
        (by norm_num)).trans (by norm_num))
    _ = _ := by norm_num

theorem gain_bound (u : Fin 3 → ℝ) (s : State) : 1 ≤ gainAt u s ∧ gainAt u s < 2 := by
  have hh := Saturation.ratio_bounds
    (add_nonneg (abs_nonneg (residual u s 0)) (abs_nonneg (residual u s 1)))
  dsimp only [gainAt]
  constructor <;> linarith

theorem field_relation_bound (access : Bool) {strength : ℝ}
    (hs0 : 0 ≤ strength) (hs3 : strength ≤ 3)
    {u q : Fin 3 → ℝ} (hu : u ∈ inputBox) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    {s : State} (hs : s ∈ box) (i j : Fin 3) :
    |field access strength u q s (.inl (i, j))| ≤ 48 := by
  have he := drive_bounds hs0 (hu i).1 (hq i) (mindValue s i)
  have he' : |drive strength (u i) (q i) (mindValue s i)| ≤ 8 := by
    rw [abs_of_nonneg he.1]
    linarith [(hu i).2]
  have hpred : |drive strength (u i) (q i) (mindValue s i) - prediction s i| ≤ 20 :=
    (abs_sub _ _).trans ((add_le_add he' (prediction_bound hs i)).trans (by norm_num))
  have hrow : |mindTrace s j () - mindRelation s i j| ≤ 4 :=
    (abs_sub _ _).trans ((add_le_add (trace_bound hs j) (relation_bound hs i j)).trans
      (by norm_num))
  have hfirst : |(1 / 2 : ℝ) * mindTrace s j () *
      (drive strength (u i) (q i) (mindValue s i) - prediction s i)| ≤ 20 := by
    rw [abs_mul, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [trace_bound hs j, mul_le_mul (trace_bound hs j) hpred
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hsecond : |(1 / 2 : ℝ) * mindActivity s i *
      (mindTrace s j () - mindRelation s i j)| ≤ 4 := by
    rw [abs_mul, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [mul_le_mul (activity_bound hs i) hrow
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  change |(_ + _) * gainAt u s| ≤ 48
  rw [abs_mul, abs_of_nonneg (by linarith [(gain_bound u s).1] : 0 ≤ gainAt u s)]
  exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond))
    (gain_bound u s).2.le (by linarith [(gain_bound u s).1])
    (by norm_num : (0 : ℝ) ≤ 20 + 4)).trans (by norm_num)

theorem field_value_bound (access : Bool) (strength : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ inputBox) (q : Fin 3 → ℝ) {s : State} (hs : s ∈ box)
    (i : Fin 3) (b : Fin 2) :
    |field access strength u q s (.inr (.inr (.inl (i, b, ()))))| ≤ 150 := by
  change |mindTrace s i () * (if b = 0 then 1 else 3) * residual u s b| ≤ 150
  rw [abs_mul, abs_mul]
  have he : |if b = 0 then (1 : ℝ) else 3| ≤ 3 := by split_ifs <;> norm_num
  exact (mul_le_mul (mul_le_mul (trace_bound hs i) he (abs_nonneg _) (by norm_num))
    (residual_bound hu hs b) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 3)).trans
    (by norm_num)

end
end MindFormal.A640ImaginedGoal
