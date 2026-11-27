import MindFormal.Example.A617PaperConsumers.FormationActionReturn
import MindFormal.Example.A617PaperConsumers.FormationSigned

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem drive_return_strict (q : ℝ) (v : Values) :
    0 < drive deliveryAmplitude q v - drive 0 q v := by
  have hr := (Saturation.ratio_bounds delivery_pos.le).1
  have hp := mul_nonneg hr (value_effect_bounds v).1
  unfold drive
  rw [show Saturation.ratio (0 : ℝ) = 0 by norm_num [Saturation.ratio]]
  nlinarith only [hp, delivery_pos]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem offered_trace_positive (j : Fin w.1.val) {t : ℝ}
    (ht : t ∈ Ioc (aperture j.val + 1 / 20) (aperture j.val + 3 / 10)) :
    0 < (G).r t (letter (w.2 j)) () := by
  have hab := aperture_bounds w j
  have ha : 0 ≤ aperture j.val + 1 / 20 :=
    add_nonneg ((by norm_num [ready] : (0 : ℝ) ≤ ready).trans hab.1) (by norm_num)
  have hrate := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.1
  have hr := trace_lower_from G (letter (w.2 j)) () ha ht.1.le (c := 1 / 5)
    (by rw [hrate]; norm_num) (fun s hs ↦
      (by norm_num : (1 / 5 : ℝ) ≤ 209 / 1000).trans
        (offered_active Q j ⟨hs.1, hs.2.trans ht.2⟩).le)
  rw [hrate] at hr
  have hr0 := (Q.caps (aperture j.val + 1 / 20)
    ⟨ha, (by linarith only [hab.2])⟩ (letter (w.2 j))).2.1
  have he : Real.exp (-10 * (t - (aperture j.val + 1 / 20))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [ht.1])
  have he0 := (Real.exp_pos (-10 * (t - (aperture j.val + 1 / 20)))).le
  dsimp only [PhysicalGlobalData.r] at hr0 ⊢
  nlinarith only [hr, hr0, he, he0]

/-- The full II writer with the C delivery suppressed at the same state,
value, pulse and gain; the binding contribution is explicitly retained. -/
def noReturnWriter (P : PhysicalGlobalData 6 2 Unit Unit) (j : Fin 6) (t : ℝ) : ℝ :=
  P.gain t * ((1 / 100) * P.r t j () *
    (drive 0 (P.pulse t 2) (P.v t 2) - ∑ k, P.W t 2 k * P.x t k)) + bindingWriter P 2 j t

omit Q in
theorem return_writer_difference {t : ℝ} (hu : (G).input t 2 = deliveryAmplitude)
    (j : Fin 6) :
    assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) (.inl (2, j)) -
        noReturnWriter G j t = (G).gain t / 100 * (G).r t j () *
          (drive deliveryAmplitude ((G).pulse t 2) ((G).v t 2) -
            drive 0 ((G).pulse t 2) ((G).v t 2)) := by
  rw [actual_writer_split]
  unfold errorWriter noReturnWriter
  rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω, hu]
  ring

theorem aperture_return_changes_writer (j : Fin w.1.val) :
    ∃ t ∈ Ioo (aperture j.val + 1 / 20) (aperture j.val + 3 / 10),
      (G).input t 2 = deliveryAmplitude ∧
      noReturnWriter G (letter (w.2 j)) t <
        assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t)
          (.inl (2, letter (w.2 j))) := by
  obtain ⟨k, s, i, t, hs, _, ht, _, hu⟩ := aperture_return Q j
  have htime : t ∈ Ioo (aperture j.val + 1 / 20) (aperture j.val + 3 / 10) :=
    ⟨hs.1.trans_lt ht.1, ht.2⟩
  have hm : 0 < (G).gain t / 100 := div_pos
    ((by norm_num : (0 : ℝ) < 1 / 100).trans_le
      (actual_gain_bounds deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
        (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω t).1)
    (by norm_num)
  have hh := mul_pos (mul_pos hm (offered_trace_positive Q j ⟨htime.1, htime.2.le⟩))
    (drive_return_strict ((G).pulse t 2) ((G).v t 2))
  rw [← return_writer_difference hu] at hh
  exact ⟨t, htime, hu, by linarith only [hh]⟩

end
end MindFormal.A617PaperConsumers.Formation
