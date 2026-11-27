import MindFormal.Run.CompanionNoisePilot.PoolCore
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set
open scoped BigOperators

/-- The associate's incoming relation and transmitted numerator remain
positive on the SAME full-pool native certificate. The unopposed target
calculation is a diagnostic of this numerator, not a separate live run. -/
theorem native_pool_support {G : PhysicalGlobalData 2 2 Unit Unit} {a : ℝ}
    (P : PoolSetup G a) (C : PoolCore G a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    499 / 500 < mindRelation (G.state t) 1 0 ∧
    let z := assembledInputs G.data (G.input t) (G.pulse t) (G.state t) 1
    359 / 500 < z ∧ z < 113 / 125 ∧ 31 / 100 < z / (1 + z) - 1 / 10 ∧
      G.target 1 t = 0 ∧ mindActivity (G.state t) 1 < 1 / 20 := by
  have hw0 := abs_lt.mp (C.receiver_weights t ht 0)
  have hw1 := abs_lt.mp (C.receiver_weights t ht 1)
  norm_num at hw0 hw1
  have hx0 := C.activity t ht 0
  have hx1 := C.activity t ht 1
  have hr1 := C.trace t ht 1
  have hr1' := C.receiver_trace t ht
  have hx1' := C.receiver t ht
  have hx0' := C.source t ht
  have hmul0 : 499 / 500 * (18 / 25 : ℝ) <
      mindRelation (G.state t) 1 0 * mindActivity (G.state t) 0 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ mindRelation (G.state t) 1 0 - 499 / 500)
      (by linarith : 0 ≤ mindActivity (G.state t) 0 - 18 / 25)]
  have hmul1 : -(1 / 500 : ℝ) * (1 / 500) ≤
      mindRelation (G.state t) 1 1 * mindActivity (G.state t) 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ mindRelation (G.state t) 1 1 + 1 / 500) hx1.1]
  have hu0 : mindRelation (G.state t) 1 0 * mindActivity (G.state t) 0 ≤
      (501 / 500 : ℝ) * (451 / 500) :=
    mul_le_mul (by linarith [hw0.2]) hx0.2 hx0.1 (by norm_num)
  have hu1 : mindRelation (G.state t) 1 1 * mindActivity (G.state t) 1 ≤
      (1 / 500 : ℝ) * (1 / 500) :=
    mul_le_mul hw1.2.le hx1' hx1.1 (by norm_num)
  let z := assembledInputs G.data (G.input t) (G.pulse t) (G.state t) 1
  have hz : z = max ((1 / 1000 : ℝ) * mindTrace (G.state t) 1 () +
      mindRelation (G.state t) 1 0 * mindActivity (G.state t) 0 +
      mindRelation (G.state t) 1 1 * mindActivity (G.state t) 1) 0 := by
    dsimp only [z]
    rw [P.data, P.input, pilot_raw_zero, (C.pulse t ht).2]
    simp only [mul_zero, zero_add, Fin.sum_univ_two, add_assoc]
  have hl : 359 / 500 < z := by
    rw [hz]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hu : z < 113 / 125 := by
    rw [hz]
    exact max_lt (by linarith) (by norm_num)
  exact ⟨(by linarith), hl, hu, unopposed_pool_diagnostic hl, (C.targets t ht).1,
    (by linarith)⟩

end
end MindFormal.CompanionNoisePilot
