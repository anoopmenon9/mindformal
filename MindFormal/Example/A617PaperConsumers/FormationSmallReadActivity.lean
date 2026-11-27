import MindFormal.Example.A617PaperConsumers.FormationSmallReadLoads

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

theorem small_aperture_upper (hs : stage ≠ 1) (j : Fin w.1.val) (i : Fin 2)
    {t z : ℝ} (ht : t ∈ Icc (aperture j.val) (aperture j.val + 3 / 10)) (hz : 0 ≤ z)
    (hT : ∀ s ∈ Ioc (aperture j.val) t, (G).target (letter i) s ≤ z) :
    (G).x t (letter i) ≤ z + 1 / 10 ^ 9 := by
  have hab := aperture_bounds w j
  have ha : 0 ≤ aperture j.val :=
    (by norm_num [ready] : (0 : ℝ) ≤ ready).trans hab.1
  have hh := activity_original_band G (letter i) ha ht.1 le_rfl hz hz allowance_pos.le
    (fun s hs' ↦ ⟨((G).target_bounds _ _).1, hT s hs'⟩)
    (fun s hs' ↦ Q.noise s ⟨ha.trans hs'.1, hs'.2.trans (ht.2.trans hab.2)⟩
      (.inr (.inl (letter i))))
  have hentry := small_before_aperture Q hs j
    (show aperture j.val ∈ Icc (aperture j.val - 1 / 5) (aperture j.val) by
      constructor <;> linarith) (letter i) i.isLt
  have he0 := (Real.exp_pos (-(G).data.activity.ν * (t - aperture j.val))).le
  have he1 : Real.exp (-(G).data.activity.ν * (t - aperture j.val)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ((G).data.activity.ν_pos.le)) (sub_nonneg.mpr ht.1))
  have hp := mul_le_mul_of_nonneg_right hentry he0
  have hp' := mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 10)
  dsimp only [referenceActivity] at hh
  change mindActivity ((G).state t) (letter i) ≤ z + 1 / 10 ^ 9
  change mindActivity ((G).state (aperture j.val)) (letter i) ≤ _ at hentry
  change mindActivity ((G).state (aperture j.val)) (letter i) * _ ≤ _ at hp
  simp only [neg_mul] at hp hp' he0
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  nlinarith only [hh.2, hp, hp', hz, he0]

theorem aperture_lower (j : Fin w.1.val) (i : Fin 2) {c t z : ℝ}
    (hc : aperture j.val ≤ c)
    (ht : t ∈ Icc (c + 1 / 20) (aperture j.val + 3 / 10))
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hT : ∀ s ∈ Ioc c t, z ≤ (G).target (letter i) s) :
    3973 / 4000 * z - 4 * innovationAllowance ≤ (G).x t (letter i) := by
  have hab := aperture_bounds w j
  have hc0 : 0 ≤ c :=
    (by norm_num [ready] : (0 : ℝ) ≤ ready).trans (hab.1.trans hc)
  have hct : c ≤ t := by linarith only [ht.1]
  have hh := activity_original_band G (letter i) hc0 hct hz
    (by norm_num : (0 : ℝ) ≤ 1) hz1 allowance_pos.le
    (fun s hs' ↦ ⟨hT s hs', ((G).target_bounds _ _).2.le.trans
      (by linarith only [(G).data.activity.g_pos])⟩)
    (fun s hs' ↦ Q.noise s ⟨hc0.trans hs'.1, hs'.2.trans (ht.2.trans hab.2)⟩
      (.inr (.inl (letter i))))
  have hν := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).1
  rw [hν] at hh
  have he : Real.exp (-100 * (t - c)) ≤ 27 / 4000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans exp_neg_five.le
  have hx := (Q.caps c ⟨hc0, hct.trans (ht.2.trans hab.2)⟩ (letter i)).1.1
  have he0 := (Real.exp_pos (-100 * (t - c))).le
  dsimp only [referenceActivity, PhysicalGlobalData.x] at hh hx ⊢
  nlinarith only [hh.1, he, he0, hx, hz]

end
end MindFormal.A617PaperConsumers.Formation
