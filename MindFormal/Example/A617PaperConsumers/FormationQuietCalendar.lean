import MindFormal.Example.A617PaperConsumers.FormationQuietClosure

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

theorem QuietBox.restrict {P : PhysicalGlobalData 6 2 Unit Unit} {a t s : ℝ}
    (R : QuietBox P a t) (hst : s ≤ t) : QuietBox P a s :=
  ⟨R.global.restrict hst,
    fun r hr i j hi hj ↦ R.block r ⟨hr.1, hr.2.trans hst⟩ i j hi hj,
    fun r hr ↦ R.total r ⟨hr.1, hr.2.trans hst⟩⟩

theorem exp_neg_thirty : Real.exp (-30) < (1 / 10 ^ 12 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le PageBank.exp_neg_one_bound.le 30
  have he : Real.exp (-30) = Real.exp (-1) ^ 30 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

/-- Before the word, each blank interval has zero actual A/B delivery.
Primary deliveries and the strictly past C return remain in the world. -/
theorem blank_input {a t : ℝ} (_hat : a ≤ t) (ht : t ≤ ready)
    (ha : 4000 ≤ a) (hw : stage ≠ 2 ∨ t ≤ 5000)
    {r : ℝ} (hr : r ∈ Ioo a t) (i : Fin 6) (hi : i.val < 2) :
    (G).input r i = 0 := by
  have hrH : r ∈ Icc (0 : ℝ) horizon := by
    constructor
    · linarith only [ha, hr.1]
    · exact hr.2.le.trans (ht.trans (by norm_num [ready, horizon]))
  rw [Q.input r hrH]
  apply received_quiet deliveryAmplitude (1 / 10000) stage w _
    (hr.2.trans_le ht) (Or.inr ?_) ?_ i hi
  · intro hh
    linarith only [ha, hr.1, hh.2]
  · rcases hw with hw | hw
    · exact Or.inl hw
    · right
      intro hh
      linarith only [hr.2, hw, hh.1]

/-- The retained blank and the pre-rehearsal blank are derived from the
calendar and original tube, rather than supplied as relation enclosures. -/
theorem initial_quiet_box {t : ℝ} (ht : t ∈ Icc (4000 : ℝ) ready)
    (hstage : stage ≠ 0) (hw : stage ≠ 2 ∨ t ≤ 5000) : QuietBox G 4000 t := by
  apply quiet_preparation_box Q
    ⟨ht.1, ht.2.trans (by norm_num [ready, horizon])⟩ hstage
  intro r hr i hi
  exact blank_input Q ht.1 ht.2 le_rfl hw hr i hi

/-- Twenty blank units suffice for both actual activities and D4 traces
to be small. Neither state nor innovation is reset at the phase boundary. -/
theorem quiet_late_filters {a t : ℝ} (ha : 0 ≤ a) (hat : a + 20 ≤ t)
    (ht : t ≤ horizon) (R : QuietBox G a t)
    (hu : ∀ r ∈ Ioo a t, ∀ i : Fin 6, i.val < 2 → (G).input r i = 0)
    (hstart : (G).x a 0 + (G).x a 1 ≤ 8022 / 10000)
    (i : Fin 6) (hi : i.val < 2) :
    (G).x t i ≤ 1 / 10 ^ 10 ∧ (G).r t i () ≤ 1 / 10 ^ 8 := by
  have hx {s : ℝ} (hs : s ∈ Icc (a + 10) t) : (G).x s i ≤ 1 / 10 ^ 10 := by
    have has : a ≤ s := by linarith only [hs.1]
    have hh := quiet_prefix_decay Q ha has (hs.2.trans ht) (R.restrict hs.2)
      (fun r hr j hj ↦ hu r ⟨hr.1, hr.2.trans_le hs.2⟩ j hj)
    have he : Real.exp (-3 * (s - a)) ≤ 1 / 10 ^ 12 :=
      (Real.exp_le_exp.mpr (by linarith only [hs.1])).trans exp_neg_thirty.le
    have hentry : 0 ≤ (G).x a 0 + (G).x a 1 + 4 * innovationAllowance := by
      have h0 := (Q.caps a ⟨ha, has.trans (hs.2.trans ht)⟩ 0).1.1
      have h1 := (Q.caps a ⟨ha, has.trans (hs.2.trans ht)⟩ 1).1.1
      have hb := allowance_pos.le
      linarith only [h0, h1, hb]
    have hp := mul_le_mul_of_nonneg_left he hentry
    have hcap : (G).x a 0 + (G).x a 1 + 4 * innovationAllowance ≤ 1 := by
      norm_num [innovationAllowance, deliveryAmplitude] at hstart ⊢
      linarith only [hstart]
    have hp' := mul_le_mul_of_nonneg_right hcap (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 12)
    have hsum : (G).x s i ≤ (G).x s 0 + (G).x s 1 := by
      have h0 := (Q.caps s ⟨ha.trans has, hs.2.trans ht⟩ 0).1.1
      have h1 := (Q.caps s ⟨ha.trans has, hs.2.trans ht⟩ 1).1.1
      have hcases : i = 0 ∨ i = 1 := by omega
      rcases hcases with rfl | rfl <;> linarith only [h0, h1]
    norm_num [innovationAllowance, deliveryAmplitude] at hh hp hp'
    linarith only [hh, hp, hp', hsum]
  have hxT := hx ⟨by linarith only [hat], le_rfl⟩
  refine ⟨hxT, ?_⟩
  have hrate := (physical_constants deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω).2.2.2.1
  have hh := trace_upper_from G i ()
    (by linarith only [ha] : 0 ≤ a + 10) (by linarith only [hat] : a + 10 ≤ t)
    (by rw [hrate]; norm_num) (fun s hs ↦ hx hs)
  rw [hrate] at hh
  have he : Real.exp (-10 * (t - (a + 10))) ≤ 1 / 10 ^ 12 :=
    (Real.exp_le_exp.mpr (by linarith only [hat])).trans exp_neg_thirty.le
  have he0 := (Real.exp_pos (-10 * (t - (a + 10)))).le
  have hr := (Q.caps (a + 10)
    ⟨by linarith only [ha], by linarith only [hat, ht]⟩ i).2.2
  change (G).r t i () ≤ 1 / 10 ^ 10 +
    ((G).r (a + 10) i () - 1 / 10 ^ 10) * Real.exp (-10 * (t - (a + 10))) at hh
  have hp := mul_le_mul_of_nonneg_right hr he0
  change (G).r t i () ≤ _
  nlinarith only [hh, he, he0, hp]

end
end MindFormal.A617PaperConsumers.Formation
