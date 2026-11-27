import MindFormal.Example.A617PaperConsumers.FormationValueCaps

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
    (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (W : ConstructedWorld (mind ε noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld ε noise hε hs B hB horizon W) ω

/-- The initial finite delivery step is early enough that the complete
value feedback is small compared with that delivery, uniformly over words
and preparations. Both unequal III rates and all value innovations remain. -/
theorem early_value_caps {t b : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10000))
    (hb : 0 ≤ b) (hbx : b ≤ 1 / 2000) (hbv : b ≤ ε / 10 ^ 12)
    (hu : ∀ r ∈ Ioc 0 t, ∀ k : Fin 2, |(G).input r (port k)| ≤ 2 * ε)
    (hξx : ∀ r ∈ Icc 0 t, ∀ i, |(G).driver r.toNNReal (.inr (.inl i))| ≤ b)
    (hξv : ∀ r ∈ Icc 0 t, ∀ a : ValueRows, |(G).driver r.toNNReal (valueRow a)| ≤ b) :
    ∀ i k, |mindValue ((G).state t) i k ()| ≤ ε / 10 ^ 6 := by
  have hcaps := activity_trace_caps ε noise hε hs B hB W ω hb
    (X := 901 / 1000) (by linarith) hξx
  have hd r (hr : r ∈ Ioc 0 t) a :
      |assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (valueRow a)| ≤
        ε / 250000 + (3 / 25000) * ‖fun k : ValueRows ↦ (G).state r (valueRow k)‖ :=
    value_drift_bound ε noise hε.le ((G).state r) ((G).input r) ((G).pulse r)
      ((G).realPath r).property
      (fun i ↦ (hcaps r ⟨hr.1.le, hr.2⟩ i).1.2)
      (fun i ↦ (hcaps r ⟨hr.1.le, hr.2⟩ i).2.2) (hu r hr) a
  have hexp : Real.exp ((3 / 25000) * t) ≤ 1 + 1 / 10 ^ 6 := by
    have h1 := Real.exp_le_exp.mpr
      (show (3 / 25000) * t ≤ (3 / 250000000 : ℝ) by linarith only [ht.2])
    have h2 := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 3 / 250000000)
      (by norm_num : (3 / 250000000 : ℝ) < 1)
    exact h1.trans (h2.trans (by norm_num))
  intro i k
  have hh := (G).nonfloor_linear_from valueRow (fun _ ↦ rfl) le_rfl ht.1
    (W := 0) (b := b) (F := ε / 250000) (c := 3 / 25000)
    le_rfl hb (by positivity) (by norm_num)
    (fun a ↦ by
      change |mindValue ((G).state 0) a.1 a.2.1 ()| ≤ 0
      rw [initial_v ε noise hε hs B hB W ω]
      norm_num)
    (fun r hr a ↦ by
      simpa only [Real.toNNReal_zero, (G).driver_zero, Pi.zero_apply, sub_zero]
        using hξv r hr a) hd (i, k, ())
  change |mindValue ((G).state t) i k ()| ≤ _ at hh
  simp only [zero_add, sub_zero] at hh
  have h1 := mul_le_mul_of_nonneg_left hexp hb
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1)
    (show 0 ≤ ε / 250000 by positivity)
  have h3 := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3 / 25000)).mpr h2
  nlinarith only [hh, h1, h3, hbv, hε]

end
end MindFormal.A617PaperConsumers.Formation
