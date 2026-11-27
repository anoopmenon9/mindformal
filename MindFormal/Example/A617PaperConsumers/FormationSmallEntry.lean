import MindFormal.Example.A617PaperConsumers.FormationSmallPrefix

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

structure SmallSeed (P : PhysicalGlobalData 6 2 Unit Unit) (a : ℝ) : Prop where
  global : BroadBox P a
  upper : ∀ i j : Fin 6, i.val < 2 → j.val < 2 → P.W a i j ≤ 331 / 1000
  lower : ∀ i j : Fin 6, i.val < 2 → j.val < 2 → -(4002 / 1000 : ℝ) ≤ P.W a i j
  total : P.x a 0 + P.x a 1 ≤ 6 / 10
  C : ∀ j : Fin 6, j.val < 2 → P.W a 2 j ≤ -(5 / 100 : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω}

theorem naive_seed : SmallSeed (fixedPath B hB 0 w ω) 0 := by
  let P := fixedPath B hB 0 w ω
  have hW (i j : Fin 6) : P.W 0 i j = (initialRelation i j : ℝ) :=
    initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω i j
  have hx (i : Fin 6) : P.x 0 i = 0 :=
    initial_x deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 0 w) ω i
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro r hr i j
    have he : r = 0 := by linarith only [hr.1, hr.2]
    rw [he, hW]
    unfold initialRelation
    split_ifs <;> norm_num
  · intro r hr i hi j
    have he : r = 0 := by linarith only [hr.1, hr.2]
    rw [he, hW]
    unfold initialRelation
    split_ifs <;> norm_num
  · intro r hr i hi
    have he : r = 0 := by linarith only [hr.1, hr.2]
    rw [he, hx]
    norm_num
  · intro i j hi hj
    rw [hW]
    unfold initialRelation
    split_ifs <;> norm_num
  · intro i j hi hj
    rw [hW]
    unfold initialRelation
    split_ifs <;> norm_num
  · rw [hx, hx]
    norm_num
  · intro j hj
    rw [hW]
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl | rfl <;> norm_num [initialRelation]

theorem rehearsed_seed (Q : Tube B hB 2 w ω) :
    SmallSeed (fixedPath B hB 2 w ω) 14000 := by
  have R := weak_preparation_box Q (show (14000 : ℝ) ∈ Icc (5000 : ℝ) 14000 by norm_num)
  refine ⟨R.global, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    exact (weak_endpoint Q i j hi hj).2.le.trans (by norm_num)
  · intro i j hi hj
    exact (by norm_num : -(4002 / 1000 : ℝ) ≤ -(1 / 1000)).trans
      (weak_endpoint Q i j hi hj).1.le
  · have h0 := (weak_late_filters Q (show (14000 : ℝ) ∈ Icc (10502 : ℝ) 14000 by norm_num)
      0 (by norm_num)).1.2
    have h1 := (weak_late_filters Q (show (14000 : ℝ) ∈ Icc (10502 : ℝ) 14000 by norm_num)
      1 (by norm_num)).1.2
    linarith only [h0, h1]
  · intro j hj
    exact (weak_C_upper Q (by norm_num) R j hj).le.trans (by norm_num)

end
end MindFormal.A617PaperConsumers.Formation
