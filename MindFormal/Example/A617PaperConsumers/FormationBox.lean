import MindFormal.Example.A617PaperConsumers.FormationStrongEnd

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

structure BroadBox (P : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  absW : ∀ r ∈ Icc 0 t, ∀ i j, |P.W r i j| ≤ 401 / 100
  outsideW : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → ∀ j, P.W r i j ≤ 1 / 10 ^ 6
  quiet : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → P.x r i ≤ 1 / 100

namespace BroadBox
theorem lower {P : PhysicalGlobalData 6 2 Unit Unit} {t : ℝ} (R : BroadBox P t)
    (r : ℝ) (hr : r ∈ Icc 0 t) (i j : Fin 6) : -(401 / 100 : ℝ) ≤ P.W r i j :=
  (abs_le.mp (R.absW r hr i j)).1
end BroadBox

instance {P : PhysicalGlobalData 6 2 Unit Unit} {t : ℝ} :
    Coe (StrongBox P t) (BroadBox P t) where
  coe R := ⟨R.absW, R.outsideW, R.quiet⟩

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

/-- The outside comparison and native exclusion apply through every
preparation and query phase, using all original inputs and value writes. -/
theorem box_outside {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon) (R : BroadBox G t) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → (G).target i r = 0) ∧
      ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val →
        (G).x r i ≤ 2 * innovationAllowance ∧ (G).r r i () ≤ 2 * innovationAllowance := by
  exact outside_caps deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω ht
    (by norm_num [deliveryAmplitude]) allowance_pos.le
    (by norm_num [innovationAllowance, deliveryAmplitude])
    (fun r hr i ↦ Q.noise r ⟨hr.1, hr.2.trans ht.2⟩ (.inr (.inl i)))
    (fun r hr i k ↦ Q.values r ⟨hr.1, hr.2.trans ht.2⟩ i k)
    (fun r hr i hi ↦ Q.outside_input r ⟨hr.1, hr.2.trans ht.2⟩ i hi)
    R.quiet R.outsideW

theorem box_error_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (R : BroadBox G t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (i : Fin 6) :
    -(22 : ℝ) ≤ actualError G i r ∧ actualError G i r ≤ 123 := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨hr.1, hr.2.trans ht.2⟩
  have hp := prediction_abs ((G).W r i) ((G).x r) (fun j ↦ (Q.caps r hrH j).1)
    (R.absW r hr i)
  have hD := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hu : (G).input r i ≤ 100 + 3 * deliveryAmplitude := by
    rw [Q.input r hrH]
    exact (received_bounds delivery_pos.le (1 / 10000) stage w _ i).2
  have hu0 : (0 : ℝ) ≤ (G).input r i := (G).input_nonneg r i
  have hq : 0 ≤ (G).pulse r i ∧ (G).pulse r i ≤ 1 := by
    rcases (G).pulse_mem r i with he | he <;> (rw [he]; norm_num)
  rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  norm_num [deliveryAmplitude] at hD hu
  constructor <;> linarith only [hD.1, hD.2, hu, hu0, hq.1, hq.2, (abs_le.mp hp).1, (abs_le.mp
      hp).2]

theorem box_outside_error_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (R : BroadBox G t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t)
    (i : Fin 6) (hi : 2 ≤ i.val) : -(6 / 10 ^ 6 : ℝ) ≤ actualError G i r := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := ⟨hr.1, hr.2.trans ht.2⟩
  have hp := prediction_upper ((G).W r i) ((G).x r) (fun j ↦ (Q.caps r hrH j).1)
    (R.outsideW r hr i hi) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)
  have hD := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hrH i)
  have hu0 : (0 : ℝ) ≤ (G).input r i := (G).input_nonneg r i
  have hq : (0 : ℝ) ≤ (G).pulse r i := by
    have hpulse := (G).pulse_mem r i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpulse
    rcases hpulse with he | he <;> simp [he]
  rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  linarith only [hD.1, hp, hu0, hq]

end
end MindFormal.A617PaperConsumers.Formation
