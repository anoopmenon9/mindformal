import MindFormal.Example.A617PaperConsumers.FormationOutside

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (W : ConstructedWorld (mind ε noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld ε noise hε hs B hB horizon W) ω

/-- Both strong-pair loads include all six signed predictors. The quiet
columns are bounded by their actual small activities, rather than deleted. -/
theorem strong_load_band {t b X : ℝ} (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hx : ∀ i, 0 ≤ (G).x t i ∧ (G).x t i ≤ 901 / 1000)
    (hr : ∀ i, 0 ≤ (G).r t i () ∧ (G).r t i () ≤ 901 / 1000)
    (hABx : ∀ i : Fin 6, i.val < 2 → (G).x t i ≤ X)
    (hout : ∀ i : Fin 6, 2 ≤ i.val → (G).x t i ≤ 2 * b)
    (hv : ∀ i k, |(G).v t i k ()| ≤ ε)
    (hu : ∀ i : Fin 6, i.val < 2 → (G).input t i = 100)
    (hw : ∀ i j, |(G).W t i j| ≤ 401 / 100) :
    ∀ i : Fin 6, i.val < 2 →
      100 - (401 / 50) * X - (802 / 25) * b ≤ (G).J t i ∧
      (G).J t i ≤ 100 + 1 / 100 + ε / 40 + 901 / 10 ^ 6 + (401 / 50) * X + (802 / 25) * b := by
  intro i hi
  have hp := prediction_block ((G).W t i) ((G).x t) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun j ↦ (hx j).1) hout
    (fun j _ ↦ abs_le.mp (hw i j)) (fun j _ ↦ hw i j)
  have hd := drive_small_values hε.le ((G).input_nonneg t i)
    ((G).pulse_mem t i) ((G).v t i) (hv i)
  rw [hu i hi] at hd
  have hq : 0 ≤ (G).pulse t i ∧ (G).pulse t i ≤ 1 := by
    rcases (G).pulse_mem t i with h | h <;> rw [h] <;> norm_num
  have h0 := hABx 0 (by norm_num)
  have h1 := hABx 1 (by norm_num)
  rw [raw_formula ε noise hε hs B hB W ω, hu i hi]
  constructor
  · have hh : 100 - (401 / 50) * X - (802 / 25) * b ≤
        drive 100 ((G).pulse t i) ((G).v t i) + (G).r t i () / 1000 +
          ∑ j, (G).W t i j * (G).x t j := by
      nlinarith only [hp.1, hd.1, hq.1, (hr i).1, h0, h1]
    exact hh.trans (le_max_left _ _)
  · apply max_le
    · nlinarith only [hp.2, hd.2, hq.2, (hr i).2, h0, h1]
    · positivity

/-- Full normalization, including the four small outside loads. -/
theorem strong_target_from_loads {t L U lo hi : ℝ}
    (hL : ∀ i : Fin 6, i.val < 2 → L ≤ (G).J t i ∧ (G).J t i ≤ U)
    (hout : ∀ i : Fin 6, 2 ≤ i.val → (G).J t i ≤ 1 / 1000)
    (hl : 0 < lo) (hh : 0 ≤ hi) (hlo : 0 ≤ 9 / 10 - lo) (hhi : 0 ≤ 9 / 10 - hi)
    (hleft : (9 / 10 - lo) * L ≥ (1 / 10 + lo) * (1 + U + 1 / 200))
    (hright : (9 / 10 - hi) * U ≤ (1 / 10 + hi) * (1 + L)) :
    ∀ i : Fin 6, i.val < 2 → lo ≤ (G).target i t ∧ (G).target i t ≤ hi := by
  have hJ (j : Fin 6) : 0 ≤ (G).J t j := (G).data.transform.nonneg _
  have hsum : (G).J t 2 + (G).J t 3 + (G).J t 4 + (G).J t 5 ≤ 1 / 200 := by
    have h2 := hout 2 (by norm_num)
    have h3 := hout 3 (by norm_num)
    have h4 := hout 4 (by norm_num)
    have h5 := hout 5 (by norm_num)
    linarith only [h2, h3, h4, h5]
  have hpair := paired_target_band ((G).J t) hJ hl hh hlo hhi
    (fun i ↦ hL ⟨i.val, by omega⟩ i.isLt) hsum hleft hright
  intro i hi'
  change lo ≤ normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J t) i ∧
    normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J t) i ≤ hi
  rw [(physical_constants ε noise hε hs B hB W ω).2.1,
    (physical_constants ε noise hε hs B hB W ω).2.2.1]
  have he : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  rcases he with rfl | rfl
  · exact hpair 0
  · exact hpair 1

end
end MindFormal.A617PaperConsumers.Formation
