import MindFormal.Example.A617PaperConsumers.FormationStrongPrefix
import MindFormal.Example.A617PaperConsumers.FormationDrift

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The first-exit box is an estimate, not a physical regulator. -/
def strongCap (i j : Fin 6) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then 401 / 100
  else if i = 2 ∧ j.val < 2 then - 1 else 1 / 10 ^ 6

structure StrongBox (G : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) : Prop where
  lower : ∀ r ∈ Icc 0 t, ∀ i j, -(401 / 100 : ℝ) ≤ G.W r i j
  upper : ∀ r ∈ Icc 0 t, ∀ i j, G.W r i j ≤ strongCap i j
  quiet : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → G.x r i ≤ 1 / 100

namespace StrongBox
variable {G : PhysicalGlobalData 6 2 Unit Unit} {t : ℝ} (R : StrongBox G t)
include R

theorem absW (r : ℝ) (hr : r ∈ Icc 0 t) (i j : Fin 6) : |G.W r i j| ≤ 401 / 100 := by
  apply abs_le.mpr
  refine ⟨R.lower r hr i j, (R.upper r hr i j).trans ?_⟩
  unfold strongCap
  split_ifs <;> norm_num

theorem outsideW (r : ℝ) (hr : r ∈ Icc 0 t) (i : Fin 6) (hi : 2 ≤ i.val) (j : Fin 6) :
    G.W r i j ≤ 1 / 10 ^ 6 := by
  have hh := R.upper r hr i j
  have hn : ¬ (i.val < 2 ∧ j.val < 2) := by omega
  simp only [strongCap, hn, ite_false] at hh
  split_ifs at hh <;> linarith only [hh]

end StrongBox

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem strong_box_facts {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val →
      (G).x r i ≤ 2 * innovationAllowance ∧ (G).r r i () ≤ 2 * innovationAllowance) ∧
    (∀ r ∈ Icc 0 t, ∀ i, (G).x r i ≤ 45 / 100 ∧ (G).r r i () ≤ 45 / 100) ∧
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, i.val < 2 →
      379 / 1000 ≤ (G).target i r ∧ (G).target i r ≤ 416 / 1000) :=
  strong_prefix_targets Q ht hstage R.quiet R.outsideW R.absW

theorem strong_error_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t)
    {r : ℝ} (hr : r ∈ Icc 0 t) (i : Fin 6) (hi : i.val < 2) :
    9639 / 100 ≤ actualError G i r ∧ actualError G i r ≤ 10362 / 100 := by
  have hf := strong_box_facts Q ht hstage R
  have hhor : r ∈ Icc (0 : ℝ) horizon := ⟨hr.1, hr.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have hp := prediction_block ((G).W r i) ((G).x r) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun j ↦ (Q.caps r hhor j).1.1) (fun j hj ↦ (hf.1 r hr j hj).1)
    (fun j _ ↦ abs_le.mp (R.absW r hr i j)) (fun j _ ↦ R.absW r hr i j)
  have hD := drive_small_values delivery_pos.le ((G).input_nonneg r i)
    ((G).pulse_mem r i) ((G).v r i) (Q.values r hhor i)
  rw [Q.strong_input hstage r ⟨hr.1, hr.2.trans ht.2⟩ i hi] at hD
  have hq : 0 ≤ (G).pulse r i ∧ (G).pulse r i ≤ 1 := by
    rcases (G).pulse_mem r i with he | he <;> (rw [he]; norm_num)
  have hx0 := (hf.2.1 r hr 0).1
  have hx1 := (hf.2.1 r hr 1).1
  change (9639 / 100 : ℝ) ≤ drive ((G).input r i) ((G).pulse r i) ((G).v r i) -
    (∑ k, (G).W r i k * (G).x r k) ∧
    drive ((G).input r i) ((G).pulse r i) ((G).v r i) -
      (∑ k, (G).W r i k * (G).x r k) ≤ 10362 / 100
  rw [Q.strong_input hstage r ⟨hr.1, hr.2.trans ht.2⟩ i hi]
  norm_num [innovationAllowance, deliveryAmplitude] at hp hD
  constructor <;> nlinarith only [hp.1, hp.2, hD.1, hD.2, hq.1, hq.2, hx0, hx1]

/-- The undivided actual forcing bounds imply the source F1 interval
without dividing by the receiving activity at onset. -/
theorem strong_forcing_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4000)
    (hstage : stage ≠ 0) (R : StrongBox G t)
    {r : ℝ} (hr : r ∈ Icc (1 : ℝ) t) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    ProjectedHistory.loss G i r * (119 / 100) ≤ receivingForcing G i j r ∧
      receivingForcing G i j r ≤ ProjectedHistory.loss G i r * (170 / 100) := by
  have hf := strong_box_facts Q ht hstage R
  have hhor : r ∈ Icc (0 : ℝ) horizon :=
    ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hr.1, hr.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have hstart := strong_filter_startup deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B
      hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω hr.1
    allowance_pos.le (by norm_num [innovationAllowance, deliveryAmplitude])
    (fun s hs' k ↦ Q.noise s ⟨hs'.1, hs'.2.trans hhor.2⟩ (.inr (.inl k)))
    (fun s hs' k hk ↦ hf.2.2 s ⟨hs'.1, hs'.2.trans hr.2⟩ k hk)
  have he := strong_error_band Q ht hstage R ⟨hhor.1, hr.2⟩ i hi
  have hxi := hstart i hi
  have hrj := hstart j hj
  have hx0 : 0 ≤ (G).x r i := (Q.caps r hhor i).1.1
  have hE0 : 0 ≤ actualError G i r := (by norm_num : (0 : ℝ) ≤ 9639 / 100).trans he.1
  have hUxi := (hf.2.1 r ⟨hhor.1, hr.2⟩ i).1
  have hUrj := (hf.2.1 r ⟨hhor.1, hr.2⟩ j).2
  have hEl := mul_le_mul he.1 hrj.2 (by norm_num : (0 : ℝ) ≤ 378 / 1000) hE0
  have hEu := mul_le_mul he.2 hUrj (Q.caps r hhor j).2.1 (by norm_num : (0 : ℝ) ≤ 10362 / 100)
  have hxl := mul_le_mul_of_nonneg_left hrj.2 hx0
  have hxu := mul_le_mul_of_nonneg_left hUrj hx0
  apply forcing_band deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) stage w) ω
  · nlinarith only [hEl, hxl, hUxi]
  · nlinarith only [hEu, hxu, hxi.1]

end
end MindFormal.A617PaperConsumers.Formation
