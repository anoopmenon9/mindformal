import MindFormal.Example.A617PaperConsumers.FormationWeakFilters

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {w : Word} {ω : Ω} (Q : Tube B hB 2 w ω)
local notation "G" => fixedPath B hB 2 w ω
include Q

theorem weak_upper_drift {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc (5000 : ℝ) t)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2)
    (hw : 1432 / 1000 ≤ (G).W r i j) :
    assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, j)) ≤
      1 / 10000 := by
  have hrH : r ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [hr.1], hr.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have he := (weak_prefix_loads Q ht R hr i hi).2.2
  have hR := (weak_filter_upper Q ht R hr j hj).2
  have hr0 := (Q.caps r hrH j).2.1
  have hx0 := (Q.caps r hrH i).1.1
  have hA := mul_le_mul he hR hr0 (by norm_num : (0 : ℝ) ≤ 511 / 1000)
  have hbinding := mul_nonpos_of_nonneg_of_nonpos hx0
    (show (G).r r j () - (G).W r i j ≤ 0 by linarith only [hR, hw])
  have hm := gain_cap (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω) r
  have hsum : (1 / 100) * (G).r r j () * actualError G i r +
      (99 / 100) * (G).x r i * ((G).r r j () - (G).W r i j) ≤ 3 / 1000 := by
    nlinarith only [hA, hbinding]
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  rw [relation_drift]
  change (G).gain r * ((1 / 100) * (G).r r j () * actualError G i r +
    (99 / 100) * (G).x r i * ((G).r r j () - (G).W r i j)) ≤ _
  nlinarith only [hh, hm.2]

theorem weak_lower_drift {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc (5000 : ℝ) t)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2)
    (hw : (G).W r i j ≤ 1364 / 1000) :
    -(1 / 100 : ℝ) ≤
      assembledDrift (G).data ((G).input r) ((G).pulse r) ((G).state r) (.inl (i, j)) := by
  have hrH : r ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [hr.1], hr.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have he := (weak_prefix_loads Q ht R hr i hi).2.1
  have hR := (weak_filter_upper Q ht R hr j hj).2
  have hX := (weak_filter_upper Q ht R hr i hi).1
  have hr0 := (Q.caps r hrH j).2.1
  have hx0 := (Q.caps r hrH i).1.1
  have hA := mul_le_mul_of_nonneg_left he hr0
  have hWR := mul_le_mul_of_nonneg_left hw hx0
  have hXR := mul_nonneg hx0 hr0
  have hm := gain_cap (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω) r
  have hsum : -(3 / 5 : ℝ) ≤ (1 / 100) * (G).r r j () * actualError G i r +
      (99 / 100) * (G).x r i * ((G).r r j () - (G).W r i j) := by
    nlinarith only [hA, hR, hWR, hXR, hX]
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  rw [relation_drift]
  change _ ≤ (G).gain r * ((1 / 100) * (G).r r j () * actualError G i r +
    (99 / 100) * (G).x r i * ((G).r r j () - (G).W r i j))
  nlinarith only [hh, hm.2]

/-- The first weak unit uses the complete undivided II equation. -/
theorem weak_relation_onset {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 5001)
    (R : WeakBox G t) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    135 / 100 < (G).W t i j ∧ (G).W t i j < 1433 / 1000 := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hstart := weak_start_relations Q i j hi hj
  have hn (s : ℝ) (hs : s ∈ Icc (5000 : ℝ) t) :=
    Q.noise s ⟨by linarith only [hs.1], hs.2.trans (htW.2.trans (by norm_num [horizon]))⟩
      (.inl (i, j))
  have hl := coordinate_lower_face G (.inl (i, j)) rfl (by norm_num) ht.1 hstart.1.le hn
    (fun _ ↦ 1 / 100) intervalIntegrable_const (fun _ _ ↦ by norm_num)
    (fun s hs hf ↦ weak_lower_drift Q htW R hs i j hi hj hf.le)
  have hu := coordinate_upper_face G (.inl (i, j)) rfl (by norm_num) ht.1 hstart.2.le hn
    (fun _ ↦ 1 / 10000) intervalIntegrable_const (fun _ _ ↦ by norm_num)
    (fun s hs hf ↦ weak_upper_drift Q htW R hs i j hi hj hf.le)
  change 1364 / 1000 - _ - _ ≤ (G).W t i j at hl
  change (G).W t i j ≤ 1432 / 1000 + _ + _ at hu
  norm_num [intervalIntegral.integral_const, smul_eq_mul, innovationAllowance,
    deliveryAmplitude] at hl hu
  constructor <;> linarith only [hl, hu, ht.2]

/-- After startup, the exact full forcing ratio lies between zero and
.65; this comparison includes the error writer. -/
theorem weak_forcing_band {t : ℝ} (ht : t ∈ Icc (5001 : ℝ) 14000)
    (R : WeakBox G t) {r : ℝ} (hr : r ∈ Icc (5001 : ℝ) t)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    ProjectedHistory.loss G i r * 0 ≤ receivingForcing G i j r ∧
      receivingForcing G i j r ≤ ProjectedHistory.loss G i r * (65 / 100) := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have hrW : r ∈ Icc (5000 : ℝ) t := ⟨by linarith only [hr.1], hr.2⟩
  have hrH : r ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [hr.1], hr.2.trans (ht.2.trans (by norm_num [horizon]))⟩
  have he := (weak_prefix_loads Q htW R hrW i hi).2
  have hxi := (weak_filter_lower Q ⟨hr.1, hr.2.trans ht.2⟩ (R.restrict hr.2) i hi).1
  have hrj := (weak_filter_upper Q htW R hrW j hj).2
  have hx0 := (Q.caps r hrH i).1.1
  have hr0 := (Q.caps r hrH j).2.1
  have hl := mul_nonneg
    (show 0 ≤ actualError G i r + 99 * (G).x r i by linarith only [he.1, hxi]) hr0
  have hE := mul_le_mul he.2 hrj hr0 (by norm_num : (0 : ℝ) ≤ 511 / 1000)
  have hxr := mul_le_mul_of_nonneg_left hrj hx0
  apply forcing_band deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω
  · simpa only [mul_zero] using hl
  · nlinarith only [hE, hxr, hxi]

theorem weak_AB_improved {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (R : WeakBox G t) (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    -(1 / 1000 : ℝ) < (G).W t i j ∧ (G).W t i j < 145 / 100 := by
  by_cases ht1 : t ≤ 5001
  · have hh := weak_relation_onset Q ⟨ht.1, ht1⟩ R i j hi hj
    constructor <;> linarith only [hh.1, hh.2]
  have h1t : 5001 ≤ t := (not_le.mp ht1).le
  have hstart := weak_relation_onset Q (show (5001 : ℝ) ∈ Icc (5000 : ℝ) 5001 by norm_num)
    (R.restrict h1t) i j hi hj
  have hh := phase_receiving_band Q i j (by norm_num) h1t
    (ht.2.trans (by norm_num [horizon]))
    (fun s hs ↦ weak_forcing_band Q ⟨h1t, ht.2⟩ R hs i j hi hj)
  have hr := phase_retention_bounds (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω) i h1t
  have hp0 := mul_nonneg (show 0 ≤ (G).W 5001 i j by linarith only [hstart.1]) hr.1
  have hp1 := mul_le_mul_of_nonneg_left hr.2
    (show 0 ≤ (G).W 5001 i j - 65 / 100 by linarith only [hstart.1])
  norm_num [innovationAllowance, deliveryAmplitude] at hh
  constructor <;> linarith only [hh.1, hh.2, hp0, hp1, hstart.2]

end
end MindFormal.A617PaperConsumers.Formation
