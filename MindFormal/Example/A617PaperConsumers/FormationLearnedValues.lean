import MindFormal.Example.A617PaperConsumers.FormationNativeEvents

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

theorem early_value_small (i : Fin 6) (b : Fin 2) :
    |(G).v (1 / 10000) i b ()| ≤ deliveryAmplitude / 10 ^ 6 := by
  apply early_value_caps deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
    (show (1 / 10000 : ℝ) ∈ Icc (0 : ℝ) (1 / 10000) by norm_num)
    allowance_pos.le (by norm_num [innovationAllowance, deliveryAmplitude])
    (by norm_num [innovationAllowance, deliveryAmplitude])
    (by
      intro r hr k
      rw [Q.primary r ⟨hr.1.le, hr.2.trans (by norm_num [horizon])⟩ k,
        ite_eq_left hr.2, abs_of_pos delivery_pos]
      linarith only [delivery_pos])
    (fun r hr k ↦ Q.noise r ⟨hr.1, hr.2.trans (by norm_num [horizon])⟩ (.inr (.inl k)))
    (fun r hr a ↦ Q.noise r ⟨hr.1, hr.2.trans (by norm_num [horizon])⟩ (.inr (.inr a))) i b

theorem early_surprise_positive (b : Fin 2) :
    0 < assembledResidual (G).data ((G).input (1 / 10000)) ((G).state (1 / 10000)) () b := by
  have ht : (1 / 10000 : ℝ) ∈ Icc (0 : ℝ) horizon := by norm_num [horizon]
  have hv := correction_bound ((G).state (1 / 10000))
    (div_nonneg delivery_pos.le (by norm_num) : 0 ≤ deliveryAmplitude / 10 ^ 6)
    (fun i ↦ (Q.caps (1 / 10000) ht i).1)
    (fun i ↦ (Q.caps (1 / 10000) ht i).2) (early_value_small Q) b
  change 0 < assembledResidual (canonicalPresenceData (mind deliveryAmplitude fixedNoise).drift)
    ((G).input (1 / 10000)) ((G).state (1 / 10000)) () b
  rw [residual_eq deliveryAmplitude fixedNoise ((G).input (1 / 10000))
    ((G).state (1 / 10000)) ((G).realPath (1 / 10000)).property,
    Q.primary (1 / 10000) ht b, ite_eq_left le_rfl]
  have hl := (abs_le.mp hv).1
  norm_num [deliveryAmplitude] at hl ⊢
  linarith only [hl]

theorem strong_early_trace_positive (hs : stage ≠ 0) (i : Fin 6) (hi : i.val < 2) :
    0 < (G).r (1 / 10000) i () := by
  have R := strong_preparation_box Q hs
  have hf := (strong_box_facts Q (show (4000 : ℝ) ∈ Icc (0 : ℝ) 4000 by norm_num) hs R).2.2
  have hν := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
  have hx {s : ℝ} (hsw : s ∈ Icc (1 / 20000 : ℝ) (1 / 10000)) :
      (1 / 1000 : ℝ) ≤ (G).x s i := by
    have hs0 : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1 / 20000).trans hsw.1
    have hh := activity_original_band G i le_rfl hs0
      (by norm_num : (0 : ℝ) ≤ 379 / 1000) (by norm_num : (0 : ℝ) ≤ 416 / 1000)
      (by norm_num : (379 / 1000 : ℝ) ≤ 416 / 1000) allowance_pos.le
      (fun r hr ↦ hf r ⟨hr.1.le, hr.2.trans (hsw.2.trans (by norm_num))⟩ i hi)
      (fun r hr ↦ Q.noise r ⟨hr.1, hr.2.trans (hsw.2.trans
        (by norm_num [horizon]))⟩ (.inr (.inl i)))
    rw [hν, initial_x deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
      (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω i] at hh
    have he : Real.exp (-100 * s) ≤ 200 / 201 := by
      apply (Real.exp_le_exp.mpr (show -100 * s ≤ -(1 / 200 : ℝ) by
        linarith only [hsw.1])).trans
      rw [Real.exp_neg]
      apply (inv_le_iff_one_le_mul₀ (Real.exp_pos (1 / 200 : ℝ))).mpr
      linarith only [Real.add_one_le_exp (1 / 200 : ℝ)]
    dsimp only [referenceActivity, PhysicalGlobalData.x] at hh ⊢
    norm_num [innovationAllowance, deliveryAmplitude] at hh
    norm_num at he
    linarith only [hh.1, he]
  have hr := trace_lower_from G i () (by norm_num : (0 : ℝ) ≤ 1 / 20000)
    (by norm_num : (1 / 20000 : ℝ) ≤ 1 / 10000) (c := 1 / 1000)
    (by
      rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.1]
      norm_num) (fun s hs' ↦ hx hs')
  rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.1] at hr
  have hr0 := (Q.caps (1 / 20000) (by norm_num [horizon]) i).2.1
  have he : Real.exp (-(1 / 2000 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he0 := (Real.exp_pos (-(1 / 2000 : ℝ))).le
  norm_num at hr
  dsimp only [PhysicalGlobalData.r] at hr0 ⊢
  nlinarith only [hr, hr0, he, he0]

omit Q in
theorem value_writer_formula (t : ℝ) (i : Fin 6) (b : Fin 2) :
    assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (valueRow (i, b, ())) =
      (G).r t i () * (if b = 0 then (1 / 10 ^ 6 : ℝ) else 2 / 10 ^ 6) *
        assembledResidual (G).data ((G).input t) ((G).state t) () b := by
  change (mind deliveryAmplitude fixedNoise).presence (mindTrace ((G).state t) i) *
    (mind deliveryAmplitude fixedNoise).η b *
      (mind deliveryAmplitude fixedNoise).response
        (assembledResidual (G).data ((G).input t) ((G).state t) ()) b = _
  fin_cases b <;> norm_num [mind, base, RationalMind.toInstance, PhysicalGlobalData.r]

/-- Both unequal III channels have positive complete learning writers
under the first underpredicted delivery, on each actual strong-training run. -/
theorem early_learned_writers (hs : stage ≠ 0) (i : Fin 6) (hi : i.val < 2) (b : Fin 2) :
    0 < assembledDrift (G).data ((G).input (1 / 10000)) ((G).pulse (1 / 10000))
      ((G).state (1 / 10000)) (valueRow (i, b, ())) := by
  rw [value_writer_formula]
  have hη : 0 < (if b = 0 then (1 / 10 ^ 6 : ℝ) else 2 / 10 ^ 6) := by
    split_ifs <;> norm_num
  exact mul_pos (mul_pos (strong_early_trace_positive Q hs i hi) hη)
    (early_surprise_positive Q b)

end
end MindFormal.A617PaperConsumers.Formation
