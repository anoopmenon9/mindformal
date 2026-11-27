import MindFormal.Example.A617PaperConsumers.FormationFixed

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω}
local notation "G" => fixedPath B hB stage w ω

theorem relation_drift (t : ℝ) (i j : Fin 6) :
    assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (.inl (i, j)) =
      (G).gain t * ((1 / 100) * (G).r t j () *
        (drive ((G).input t i) ((G).pulse t i) ((G).v t i) -
          ∑ k, (G).W t i k * (G).x t k) +
        (99 / 100) * (G).x t i * ((G).r t j () - (G).W t i j)) := by
  change ((1 - (G).data.β) * (G).p t j *
    (drive ((G).input t i) ((G).pulse t i) ((G).v t i) -
      ∑ k, (G).W t i k * (G).x t k) +
    (G).data.β * (G).x t i * ((G).p t j - (G).W t i j)) * (G).gain t = _
  rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.2,
    presence_eq deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  ring

theorem gain_cap (t : ℝ) : 0 ≤ (G).gain t ∧ (G).gain t ≤ 101 / 10000 := by
  have hh := actual_gain_bounds deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω t
  norm_num [deliveryAmplitude] at hh
  constructor <;> linarith only [hh.1, hh.2]

abbrev QuietRows := Fin 3 × Fin 6

def quietRow (a : QuietRows) : Coord := .inl (⟨3 + a.1.val, by omega⟩, a.2)

variable (Q : Tube B hB stage w ω)
include Q

/-- Complete incoming rows of the two primary ports and the unused content
start at zero and remain small. The Gronwall bound includes all six signed
predictors and both II writers. -/
theorem quiet_rows_small {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (hxout : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 3 ≤ i.val → (G).x r i ≤ 2 * innovationAllowance)
    (hq : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 3 ≤ i.val → (G).pulse r i = 0) :
    ∀ i : Fin 6, 3 ≤ i.val → ∀ j, |(G).W t i j| ≤ 1 / 10 ^ 18 := by
  have hhor r (hr : r ∈ Icc 0 t) : r ∈ Icc (0 : ℝ) horizon := ⟨hr.1, hr.2.trans ht.2⟩
  have hexp : Real.exp ((1 / 1000) * t) ≤ (3 : ℝ) ^ 15 := by
    have hh : Real.exp (15 : ℝ) = (Real.exp 1) ^ 15 := by rw [ ← Real.exp_nat_mul]; norm_num
    calc
      _ ≤ Real.exp 15 := Real.exp_le_exp.mpr (by
        have htop : t ≤ 140183 / 10 := ht.2
        linarith only [htop])
      _ = _ := hh
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 15
  have hd r (hr : r ∈ Ioc 0 t) (a : QuietRows) :
      |assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (quietRow a)| ≤
        deliveryAmplitude + (1 / 1000) * ‖fun k : QuietRows ↦ (G).state r (quietRow k)‖ := by
    let i : Fin 6 := ⟨3 + a.1.val, by omega⟩
    let V := ‖fun k : QuietRows ↦ (G).state r (quietRow k)‖
    have hV : 0 ≤ V := norm_nonneg _
    have hw j : |(G).W r i j| ≤ V := norm_le_pi_norm
      (fun k : QuietRows ↦ (G).state r (quietRow k)) (a.1, j)
    have hD := drive_small_values delivery_pos.le ((G).input_nonneg r i)
      ((G).pulse_mem r i) ((G).v r i) (Q.values r (hhor r ⟨hr.1.le, hr.2⟩) i)
    rw [hq r ⟨hr.1.le, hr.2⟩ i (by dsimp [i]; omega)] at hD
    have hu := Q.outside_input r (hhor r ⟨hr.1.le, hr.2⟩) i (by dsimp [i]; omega)
    have hDabs : |drive ((G).input r i) ((G).pulse r i) ((G).v r i)| ≤ 3 * deliveryAmplitude := by
      rw [hq r ⟨hr.1.le, hr.2⟩ i (by dsimp [i]; omega)]
      have hu0 : (0 : ℝ) ≤ (G).input r i := (G).input_nonneg r i
      rw [abs_of_nonneg (by linarith only [hD.1, hu0])]
      linarith only [hD.2, hu, delivery_pos]
    have hp := prediction_abs ((G).W r i) ((G).x r)
      (fun j ↦ (Q.caps r (hhor r ⟨hr.1.le, hr.2⟩) j).1) hw
    change |assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, a.2))| ≤ _
    rw [relation_drift]
    exact quiet_row_drift_bound delivery_pos.le allowance_pos.le
      (by norm_num [innovationAllowance, deliveryAmplitude])
      (by norm_num [innovationAllowance, deliveryAmplitude]) hV (gain_cap r) hDabs
      (by dsimp [V] at hp ⊢; nlinarith only [hp])
      ⟨(Q.caps r (hhor r ⟨hr.1.le, hr.2⟩) i).1.1,
        hxout r ⟨hr.1.le, hr.2⟩ i (by dsimp [i]; omega)⟩
      (Q.caps r (hhor r ⟨hr.1.le, hr.2⟩) a.2).2 (hw a.2)
  have hbound (a : QuietRows) := (G).nonfloor_linear_from quietRow (fun _ ↦ rfl)
    le_rfl ht.1 (W := 0) (b := innovationAllowance) (F := deliveryAmplitude) (c := 1 / 1000)
    le_rfl allowance_pos.le delivery_pos.le (by norm_num)
    (by
      intro a
      change |mindRelation ((G).state 0) ⟨3 + a.1.val, by omega⟩ a.2| ≤ 0
      rw [initial_W deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
      rcases a with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> norm_num [initialRelation])
    (by
      intro r hr a
      simpa only [Real.toNNReal_zero, (G).driver_zero, Pi.zero_apply, sub_zero, billedRow, quietRow]
        using Q.noise r (hhor r hr) (.inl (⟨3 + a.1.val, by omega⟩, a.2))) hd a
  intro i hi j
  let a : QuietRows := (⟨i.val - 3, by omega⟩, j)
  have hi' : (⟨3 + a.1.val, by omega⟩ : Fin 6) = i := by apply Fin.ext; dsimp [a]; omega
  have hh := hbound a
  change |(G).W t ⟨3 + a.1.val, by omega⟩ j| ≤ _ at hh
  rw [hi'] at hh
  simp only [zero_add, sub_zero] at hh
  have h1 := mul_le_mul_of_nonneg_left hexp allowance_pos.le
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) delivery_pos.le
  have h3 := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 1000)).mpr h2
  norm_num [innovationAllowance, deliveryAmplitude] at h1 h3 hh
  linarith only [hh, h1, h3]

end
end MindFormal.A617PaperConsumers.Formation
