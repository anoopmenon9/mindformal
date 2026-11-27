import MindFormal.Example.A617PaperConsumers.FormationFixed

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

/-- Outside loads are retained in the complete pool even when their
normalized targets are clipped. -/
theorem outside_load_small {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ i : Fin 6, 2 ≤ i.val → (G).pulse t i = 0)
    (hW : ∀ i : Fin 6, 2 ≤ i.val → ∀ j, (G).W t i j ≤ 1 / 10 ^ 6) :
    ∀ i : Fin 6, 2 ≤ i.val → (G).J t i ≤ 1 / 1000 := by
  intro i hi
  have hd := drive_small_values delivery_pos.le ((G).input_nonneg t i)
    ((G).pulse_mem t i) ((G).v t i) (Q.values t ht i)
  have hp := prediction_upper ((G).W t i) ((G).x t)
    (fun j ↦ (Q.caps t ht j).1) (hW i hi) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)
  have hu := Q.outside_input t ht i hi
  have hr := (Q.caps t ht i).2.2
  rw [raw_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω t i,
    hq i hi]
  rw [hq i hi] at hd
  apply max_le ?_ (by norm_num)
  norm_num [deliveryAmplitude] at hd hu
  nlinarith only [hd.2, hu, hp, hr]

/-- Coarse and then sharp full-pool target bounds on an actual strong
prefix. The provisional bounds will be discharged by continuity below. -/
theorem strong_prefix_targets {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0)
    (hquiet : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → (G).x r i ≤ 1 / 100)
    (hWout : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → ∀ j,
      (G).W r i j ≤ 1 / 10 ^ 6)
    (hW : ∀ r ∈ Icc 0 t, ∀ i j, |(G).W r i j| ≤ 401 / 100) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val →
      (G).x r i ≤ 2 * innovationAllowance ∧ (G).r r i () ≤ 2 * innovationAllowance) ∧
    (∀ r ∈ Icc 0 t, ∀ i, (G).x r i ≤ 45 / 100 ∧ (G).r r i () ≤ 45 / 100) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, i.val < 2 →
      379 / 1000 ≤ (G).target i r ∧ (G).target i r ≤ 416 / 1000) := by
  have hhor r (hr : r ∈ Icc 0 t) : r ∈ Icc (0 : ℝ) horizon :=
    ⟨hr.1, hr.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have hout := (outside_caps deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    (hhor t ⟨ht.1, le_rfl⟩) (by norm_num [deliveryAmplitude]) allowance_pos.le
    (by norm_num [innovationAllowance, deliveryAmplitude])
    (fun r hr i ↦ Q.noise r (hhor r hr) (.inr (.inl i)))
    (fun r hr i k ↦ Q.values r (hhor r hr) i k)
    (fun r hr i hi ↦ Q.outside_input r (hhor r hr) i hi) hquiet hWout).2
  have hq r (hr : r ∈ Icc 0 t) i (hi : 2 ≤ i.val) : (G).pulse r i = 0 :=
    outside_pulse_zero deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
      ht.1 hquiet hr i hi
  have hJout r (hr : r ∈ Icc 0 t) :
      ∀ i : Fin 6, 2 ≤ i.val → (G).J r i ≤ 1 / 1000 :=
    outside_load_small Q (hhor r hr) (hq r hr) (hWout r hr)
  have hrough r (hr : r ∈ Icc 0 t) i (hi : i.val < 2) :
      34 / 100 ≤ (G).target i r ∧ (G).target i r ≤ 44 / 100 := by
    have hl := strong_load_band deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
      allowance_pos.le (X := 901 / 1000) (by norm_num)
      (fun j ↦ (Q.caps r (hhor r hr) j).1) (fun j ↦ (Q.caps r (hhor r hr) j).2)
      (fun j _ ↦ (Q.caps r (hhor r hr) j).1.2) (fun j hj ↦ (hout r hr j hj).1)
      (Q.values r (hhor r hr))
      (Q.strong_input hstage r ⟨hr.1, hr.2.trans ht.2⟩) (hW r hr)
    apply strong_target_from_loads deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
      (L := 92) (U := 108) ?_ (hJout r hr)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i hi
    intro j hj
    have hh := hl j hj
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    constructor <;> linarith only [hh.1, hh.2]
  have hx r (hr : r ∈ Icc 0 t) i : (G).x r i ≤ 45 / 100 := by
    by_cases hi : i.val < 2
    · have hh := (G).activity_from_bounds i le_rfl hr.1
        (by norm_num : (0 : ℝ) ≤ 34 / 100) (by norm_num : (0 : ℝ) ≤ 44 / 100)
        (by norm_num : (34 / 100 : ℝ) ≤ 44 / 100) allowance_pos.le
        (fun s hs' ↦ hrough s ⟨hs'.1.le, hs'.2.trans hr.2⟩ i hi)
        (by
          intro s hs'
          simpa only [Real.toNNReal_zero, (G).driver_zero, Pi.zero_apply, sub_zero, billedRow]
            using Q.noise s (hhor s ⟨hs'.1, hs'.2.trans hr.2⟩) (.inr (.inl i)))
      rw [initial_x deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω i] at hh
      have he0 := Real.exp_pos (-(G).data.activity.ν * (r - 0))
      change mindActivity ((G).state r) i ≤ 45 / 100
      dsimp only [referenceActivity] at hh
      norm_num [innovationAllowance, deliveryAmplitude] at hh he0
      nlinarith only [hh.2, he0]
    · exact (hout r hr i (by omega)).1.trans (by norm_num [innovationAllowance, deliveryAmplitude])
  have hxr r (hr : r ∈ Icc 0 t) i : (G).x r i ≤ 45 / 100 ∧ (G).r r i () ≤ 45 / 100 := by
    refine ⟨hx r hr i, ?_⟩
    apply single_trace_cap (G) i () le_rfl hr.1 ?_
      (fun s hs' ↦ hx s ⟨hs'.1, hs'.2.trans hr.2⟩ i)
    rw [initial_r deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω i]
    norm_num
  refine ⟨hout, hxr, ?_⟩
  intro r hr i hi
  have hl := strong_load_band deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    allowance_pos.le (X := 45 / 100) (by norm_num)
    (fun j ↦ (Q.caps r (hhor r hr) j).1) (fun j ↦ (Q.caps r (hhor r hr) j).2)
    (fun j _ ↦ (hxr r hr j).1) (fun j hj ↦ (hout r hr j hj).1)
    (Q.values r (hhor r hr))
    (Q.strong_input hstage r ⟨hr.1, hr.2.trans ht.2⟩) (hW r hr)
  apply strong_target_from_loads deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    (L := 9638 / 100) (U := 10364 / 100) ?_ (hJout r hr)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) i hi
  intro j hj
  have hh := hl j hj
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  constructor <;> linarith only [hh.1, hh.2]

end
end MindFormal.A617PaperConsumers.Formation
