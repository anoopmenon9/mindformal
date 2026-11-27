import MindFormal.Example.A617PaperConsumers.FormationFilters
import MindFormal.Example.A617PaperConsumers.FormationGain
import MindFormal.Example.A617PaperConsumers.FormationInput

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def deliveryAmplitude : ℝ := 1 / 10 ^ 30
def innovationAllowance : ℝ := deliveryAmplitude / 10 ^ 12
def historyError : ℝ := 1 / 10000
def fixedNoise : ℝ := noiseScale innovationAllowance historyError

theorem delivery_pos : 0 < deliveryAmplitude := by norm_num [deliveryAmplitude]
theorem allowance_pos : 0 < innovationAllowance := by
  unfold innovationAllowance
  exact div_pos delivery_pos (by norm_num)
theorem fixed_noise_pos : 0 < fixedNoise :=
  noiseScale_pos allowance_pos (by norm_num [historyError]) (by norm_num [historyError])

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev fixedExperiment (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (w : Word) : StateExperiment Ω 6 2 Unit Unit Coord :=
  experimentWorld deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB horizon
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w)

abbrev fixedPath (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (w : Word) (ω : Ω) := (fixedExperiment B hB stage w).supportHistory ω

/-- Only the original construction event and original innovations occur in
this hypothesis. Every preparation and read enclosure is proved from it. -/
structure Tube (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (w : Word) (ω : Ω) : Prop where
  good : (fixedExperiment B hB stage w).own.data.toPhysicalNoiseData.Good ω
  noise : ∀ r ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
    |(fixedPath B hB stage w ω).driver r.toNNReal (billedRow d)| ≤ innovationAllowance

namespace Tube
variable {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem input (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) :
    (G).input t = received deliveryAmplitude (1 / 10000) stage w
      (t, actionPast t (nativeActionHistory ((G).native horizon false))) :=
  input_from_record deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (1 / 10000) stage w ω Q.good t ht

theorem primary (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (k : Fin 2) :
    (G).input t (port k) = if t ≤ 1 / 10000 then deliveryAmplitude else 2 * deliveryAmplitude := by
  rw [Q.input t ht]
  exact received_primary deliveryAmplitude (1 / 10000) stage w _ k

theorem outside_input (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon)
    (i : Fin 6) (hi : 2 ≤ i.val) : (G).input t i ≤ 2 * deliveryAmplitude := by
  rw [Q.input t ht]
  exact received_outside delivery_pos.le (1 / 10000) stage w _ i hi

theorem strong_input (hstage : stage ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 4000)
    (i : Fin 6) (hi : i.val < 2) : (G).input t i = 100 := by
  rw [Q.input t ⟨ht.1, ht.2.trans (by norm_num [horizon])⟩]
  exact received_strong deliveryAmplitude (1 / 10000) stage hstage w _ ht i hi

theorem caps (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Fin 6) :
    (0 ≤ (G).x t i ∧ (G).x t i ≤ 901 / 1000) ∧
      (0 ≤ (G).r t i () ∧ (G).r t i () ≤ 901 / 1000) := by
  have hh := activity_trace_caps deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω allowance_pos.le
    (t := (horizon : ℝ)) (X := 901 / 1000)
    (by norm_num [innovationAllowance, deliveryAmplitude])
    (fun r hr j ↦ Q.noise r hr (.inr (.inl j))) t ht i
  exact hh

theorem values (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Fin 6) (k : Fin 2) :
    |(G).v t i k ()| ≤ deliveryAmplitude := by
  apply value_caps deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω ht
    allowance_pos.le (by norm_num [innovationAllowance, deliveryAmplitude])
    (by norm_num [innovationAllowance, deliveryAmplitude])
    (by
      intro r hr k
      change |(G).input r (port k)| ≤ 2 * deliveryAmplitude
      rw [Q.primary r ⟨hr.1.le, hr.2.trans ht.2⟩ k]
      split_ifs <;> norm_num [deliveryAmplitude])
    (fun r hr j ↦ Q.noise r ⟨hr.1, hr.2.trans ht.2⟩ (.inr (.inl j)))
    (fun r hr a ↦ Q.noise r ⟨hr.1, hr.2.trans ht.2⟩ (.inr (.inr a))) i k

theorem gain_moves : ∃ t ∈ Ioc (1 / 10000 : ℝ) horizon,
    (G).gain (1 / 10000) < (G).gain t :=
  actual_gain_step deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB stage w ω
    Q.good allowance_pos.le (by norm_num [innovationAllowance, deliveryAmplitude])
    (by norm_num [innovationAllowance, deliveryAmplitude]) Q.noise

end Tube

/-- One fixed positive native loading works jointly on the original
Brownian ground; the forty-five histories need no independence assumption. -/
theorem joint_original_tube (B : EquationGround Ω Coord) (hB : CompletedEquationGround B) :
    ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < 1 / 100 ∧
      ∀ ω ∈ good, ∀ stage w, Tube B hB stage w ω := by
  classical
  have := B.probability
  choose A hm hb hc using fun a : Fin 3 × Word ↦ original_budget_event
    deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) a.1 a.2) allowance_pos
  have hprice a : B.μ.real (A a)ᶜ ≤ historyError := by
    have hh := hb a
    rw [show fixedNoise = noiseScale innovationAllowance historyError from rfl,
      exact_noise_bill allowance_pos
        (by norm_num [historyError]) (by norm_num [historyError])] at hh
    exact hh
  let good := ⋂ a, A a
  have hbad : goodᶜ = ⋃ a, (A a)ᶜ := by ext ω; simp only [good, compl_iInter]
  refine ⟨good, MeasurableSet.iInter hm, ?_, ?_⟩
  · rw [hbad]
    have hh := (measureReal_iUnion_fintype_le (fun a ↦ (A a)ᶜ)).trans
      (Finset.sum_le_sum (fun a _ ↦ hprice a))
    have hcard := history_count
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hh
    exact hh.trans_lt (by norm_num [historyError])
  · intro ω hω stage w
    have hh := hc (stage, w) ω (mem_iInter.mp hω (stage, w))
    exact ⟨hh.1, hh.2⟩

end
end MindFormal.A617PaperConsumers.Formation
