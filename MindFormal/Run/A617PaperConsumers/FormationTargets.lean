import MindFormal.Run.ActualWriting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set
open scoped BigOperators

/-- Both directions use the entire normalization pool, including every
unoffered content. The upper comparison also covers a clipped target. -/
theorem full_target_le {C : Type*} [Fintype C] {σ g z : ℝ} (J : C → ℝ)
    (hσ : 0 < σ) (hJ : 0 ≤ J) (hz : 0 ≤ z) (i : C) :
    normalizedTarget σ g J i ≤ z ↔ J i ≤ (g + z) * pool σ J := by
  have hp := pool_pos σ J hσ hJ
  change max (J i / pool σ J - g) 0 ≤ z ↔ _
  rw [max_le_iff]
  simp only [hz, and_true]
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  simp only [add_comm z g]

theorem full_target_ge {C : Type*} [Fintype C] {σ g z : ℝ} (J : C → ℝ)
    (hσ : 0 < σ) (hJ : 0 ≤ J) (hz : 0 < z) (i : C) :
    z ≤ normalizedTarget σ g J i ↔ (g + z) * pool σ J ≤ J i := by
  have hp := pool_pos σ J hσ hJ
  change z ≤ max (J i / pool σ J - g) 0 ↔ _
  rw [le_max_iff]
  simp only [not_le.mpr hz, or_false]
  rw [le_sub_iff_add_le, le_div_iff₀ hp]
  simp only [add_comm z g]

theorem pool_six (σ : ℝ) (J : Fin 6 → ℝ) :
    pool σ J = σ + J 0 + J 1 + J 2 + J 3 + J 4 + J 5 := by
  simp [pool, Fin.sum_univ_succ]
  ring

/-- The paired numerator bounds are crossed before division. This keeps
the lower bound sharp when the two presented inputs are both large. -/
theorem paired_target_band (J : Fin 6 → ℝ) (hJ : 0 ≤ J)
    {L U r lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hlo' : 0 ≤ 9 / 10 - lo) (hhi' : 0 ≤ 9 / 10 - hi)
    (hAB : ∀ i : Fin 2, L ≤ J ⟨i.val, by omega⟩ ∧ J ⟨i.val, by omega⟩ ≤ U)
    (hout : J 2 + J 3 + J 4 + J 5 ≤ r)
    (hlow : (9 / 10 - lo) * L ≥ (1 / 10 + lo) * (1 + U + r))
    (hhigh : (9 / 10 - hi) * U ≤ (1 / 10 + hi) * (1 + L)) (i : Fin 2) :
    lo ≤ normalizedTarget 1 (1 / 10) J ⟨i.val, by omega⟩ ∧
      normalizedTarget 1 (1 / 10) J ⟨i.val, by omega⟩ ≤ hi := by
  have h0 : L ≤ J 0 ∧ J 0 ≤ U := hAB 0
  have h1 : L ≤ J 1 ∧ J 1 ≤ U := hAB 1
  have hn : 0 ≤ J 2 + J 3 + J 4 + J 5 :=
    add_nonneg (add_nonneg (add_nonneg (hJ 2) (hJ 3)) (hJ 4)) (hJ 5)
  have hmulout := mul_le_mul_of_nonneg_left hout
    (show 0 ≤ 1 / 10 + lo by linarith)
  have hmul0 := mul_le_mul_of_nonneg_left h0.2
    (show 0 ≤ 1 / 10 + lo by linarith)
  have hmul1 := mul_le_mul_of_nonneg_left h1.2
    (show 0 ≤ 1 / 10 + lo by linarith)
  have hml0 := mul_le_mul_of_nonneg_left h0.1 hlo'
  have hml1 := mul_le_mul_of_nonneg_left h1.1 hlo'
  have hmu0 := mul_le_mul_of_nonneg_left h0.2 hhi'
  have hmu1 := mul_le_mul_of_nonneg_left h1.2 hhi'
  have hmh0 := mul_le_mul_of_nonneg_left h0.1
    (show 0 ≤ 1 / 10 + hi by linarith)
  have hmh1 := mul_le_mul_of_nonneg_left h1.1
    (show 0 ≤ 1 / 10 + hi by linarith)
  have hmhn := mul_nonneg (show 0 ≤ 1 / 10 + hi by linarith) hn
  constructor
  · apply (full_target_ge J (by norm_num) hJ hlo _).mpr
    rw [pool_six]
    fin_cases i <;> norm_num at * <;>
      nlinarith only [hlow, hmulout, hmul0, hmul1, hml0, hml1]
  · apply (full_target_le J (by norm_num) hJ hhi _).mpr
    rw [pool_six]
    fin_cases i <;> norm_num at * <;>
      nlinarith only [hhigh, hmu0, hmu1, hmh0, hmh1, hmhn]

end
end MindFormal.A617PaperConsumers
