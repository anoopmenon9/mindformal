import MindFormal.Example.A617Judgment.FiveParameters
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! J15's full-pool support allowance on the strict coefficient box. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set
open scoped BigOperators

def supportAllowance : ℝ := 195494459 / 10000000000

theorem support_bound {s : MindState (Fin 5) 2 Unit Unit}
    (hs : InCorridorBox 0 (101 / 100) (101 / 100) (3077118 / 1000000000)
      (1319051 / 100000000) s) (u q : Fin 5 → ℝ) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 5) :
    |assembledInputs mind.drift u q s i - u i| ≤ supportAllowance := by
  have hd := drive_bounds (hu i) (hq i) (mindValue s i)
  have hdrive : |drive (u i) (q i) (mindValue s i)-u i| ≤ 3 / 1000 := by
    apply abs_le.mpr
    constructor <;> linarith [hd.1,hd.2]
  have hresidue : |mind.drift.residue (mindTrace s i)| ≤ (1 / 1000:ℝ)*(101 / 100) := by
    have he : mind.drift.residue (mindTrace s i) = (1 / 1000:ℝ)*mindTrace s i () := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1 / 1000)]
    exact mul_le_mul_of_nonneg_left (box_trace (smaller_box hs) i) (by norm_num)
  have hprediction : |∑ j, mindRelation s i j*mindActivity s j| ≤
      5*(3077118 / 1000000000:ℝ)*(101 / 100) := by
    calc
      _ ≤ ∑ j, |mindRelation s i j*mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 5, (3077118 / 1000000000:ℝ)*(101 / 100) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (by simpa [mindRelation] using hs.2.2.1 i j)
          (box_activity (smaller_box hs) j)
          (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hraw : |(drive (u i) (q i) (mindValue s i) +
      mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j*mindActivity s j)-u i| ≤
      supportAllowance := by
    calc
      _ = |(drive (u i) (q i) (mindValue s i)-u i) +
          mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j*mindActivity s j| := by
            congr 1; ring
      _ ≤ |drive (u i) (q i) (mindValue s i)-u i| +
          |mind.drift.residue (mindTrace s i)| + |∑ j, mindRelation s i j*mindActivity s j| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        norm_num only [supportAllowance]
        linarith only [hdrive,hresidue,hprediction]
  change |max (drive (u i) (q i) (mindValue s i) +
    mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j*mindActivity s j) 0-u i| ≤ _
  have hh := abs_max_sub_max_le_abs
    (drive (u i) (q i) (mindValue s i) +
      mind.drift.residue (mindTrace s i) + ∑ j, mindRelation s i j*mindActivity s j) (u i) 0
  rw [max_eq_left (show (0:ℝ) ≤ u i from hu i)] at hh
  exact hh.trans hraw

def cellLoad (k : ℕ) : Fin 5 → ℝ := if k=0 then inputVector 1 else inputVector 2

theorem target_error_bound (k : ℕ) (hk : k < 2) (i : Fin 5) :
    comparisonTargetError 1 (cellLoad k) (fun _ ↦ supportAllowance) i < 14844 / 1000000 := by
  interval_cases k <;> fin_cases i <;>
    norm_num [comparisonTargetError,comparisonPool,pool,cellLoad,inputVector,
      supportAllowance,Fin.sum_univ_succ]

end
end MindFormal.A617Judgment.FiveContent
