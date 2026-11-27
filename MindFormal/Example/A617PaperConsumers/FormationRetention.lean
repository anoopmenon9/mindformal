import MindFormal.Example.A617PaperConsumers.FormationStrongClosure
import MindFormal.Example.A617PaperConsumers.FormationSettling

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω}
local notation "G" => fixedPath B hB stage w ω

def phaseRetention (P : PhysicalGlobalData 6 2 Unit Unit) (i : Fin 6) (a t : ℝ) : ℝ :=
  doseRetention (fun s ↦ ProjectedHistory.loss P i (a + s)) (t - a)

theorem phase_retention_bounds (i : Fin 6) {a t : ℝ} (hat : a ≤ t) :
    0 ≤ phaseRetention G i a t ∧
      phaseRetention G i a t ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  exact doseRetention_le_one (sub_nonneg.mpr hat) (fun s _ ↦ fixed_loss_nonneg (a + s) i)

variable (Q : Tube B hB stage w ω)
include Q

/-- The same F1 band on an arbitrary continuing phase. It pays both
original innovation endpoints, without any probabilistic restart. -/
theorem phase_receiving_band (i j : Fin 6) {a t lo hi : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (htH : t ≤ horizon)
    (hF : ∀ s ∈ Icc a t,
      ProjectedHistory.loss G i s * lo ≤ receivingForcing G i j s ∧
        receivingForcing G i j s ≤ ProjectedHistory.loss G i s * hi) :
    lo + ((G).W a i j - lo) * phaseRetention G i a t - 4 * innovationAllowance ≤ (G).W t i j ∧
      (G).W t i j ≤ hi + ((G).W a i j - hi) * phaseRetention G i a t + 4 * innovationAllowance := by
  have hh := receiving_band (G) i j (a := a) (t := t - a)
    (b := 2 * innovationAllowance) (lo := lo) (hi := hi) ha (sub_nonneg.mpr hat)
    (by
      rw [(physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.2]
      norm_num)
    (fun s _ ↦ (gain_cap (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω) s).1)
    (by
      intro s hs'
      have hs0 : 0 ≤ s := ha.trans hs'.1
      have hst : s ≤ t := by linarith only [hs'.2]
      have h1 := Q.noise s ⟨hs0, hst.trans htH⟩ (.inl (i, j))
      have h2 := Q.noise a ⟨ha, hat.trans htH⟩ (.inl (i, j))
      simp only [billedRow] at h1 h2
      exact (abs_sub _ _).trans (by linarith only [h1, h2]))
    (fun s hs' ↦ (hF s ⟨hs'.1, by linarith only [hs'.2]⟩).1)
    (fun s hs' ↦ (hF s ⟨hs'.1, by linarith only [hs'.2]⟩).2)
  rw [show a + (t - a) = t by ring] at hh
  change lo + ((G).W a i j - lo) * phaseRetention G i a t - 2 * (2 * innovationAllowance) ≤ (G).W
      t i j ∧
    (G).W t i j ≤ hi + ((G).W a i j - hi) * phaseRetention G i a t + 2 * (2 * innovationAllowance)
        at hh
  constructor <;> linarith only [hh.1, hh.2]

omit Q in
/-- Positive actual receiving activity supplies a lower loss rate. -/
theorem phase_retention_exp (i : Fin 6) {a t c : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hc : 0 ≤ c)
    (hx : ∀ s ∈ Icc a t, c ≤ (G).x s i) :
    phaseRetention G i a t ≤
      Real.exp (-(99 / 10000) * c * (t - a)) := by
  unfold phaseRetention
  rw [show - (99 / 10000 : ℝ) * c * (t - a) = -((99 / 10000) * c) * (t - a) by ring]
  apply retention_le_exp (c := (99 / 10000) * c) (sub_nonneg.mpr hat)
    (shifted_integrable ha (sub_nonneg.mpr hat) _
      (ProjectedHistory.loss_integrable (G) i (by linarith only [ha, hat])))
  intro s hs'
  have hxs := hx (a + s) ⟨by linarith only [hs'.1], by linarith only [hs'.2]⟩
  have hm := actual_gain_bounds deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω (a + s)
  have hprod := mul_le_mul hm.1 hxs hc
    ((by norm_num : (0 : ℝ) ≤ 1 / 100).trans hm.1)
  rw [receiving_loss_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω]
  nlinarith only [hprod]

end
end MindFormal.A617PaperConsumers.Formation
