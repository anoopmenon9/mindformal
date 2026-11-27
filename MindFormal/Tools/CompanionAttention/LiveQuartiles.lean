/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionAttention.Psychophysical
import MindFormal.Tools.CompanionAttention.UniformResponse
import Mathlib.Topology.Order.IntermediateValue

/-! Attainment and confinement of the live quartiles. Continuity is an
explicit hypothesis; uniform closeness alone never supplies it. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set

theorem comparison_increment_mono {K k J q r : ℝ} (hK : 0 < K) (hk : 0 < k)
    (hJ : 0 < J) (hqr : q ≤ r) (hr : r < 1) :
    comparisonIncrement K k J q ≤ comparisonIncrement K k J r := by
  have hbase : 0 < K / k + 2 * J := by positivity
  unfold comparisonIncrement
  apply (div_le_div_iff₀ (by linarith : 0 < 1 - q) (by linarith : 0 < 1 - r)).mpr
  nlinarith [mul_nonneg hbase.le (sub_nonneg.mpr hqr)]

theorem comparison_increment_continuous {K k J c : ℝ} (hc : c < 1) :
    ContinuousOn (comparisonIncrement K k J) (Icc (-c) c) := by
  unfold comparisonIncrement
  exact (continuous_const.mul continuous_id).continuousOn.div
    (continuous_const.sub continuous_id).continuousOn
    (fun q hq ↦ by linarith [hq.2])

theorem first_level_on_compact {P : ℝ → ℝ} {a b v : ℝ}
    (hP : ContinuousOn P (Icc a b))
    (hne : {q | q ∈ Icc a b ∧ P q = v}.Nonempty) :
    ∃ q, IsLeast {q | q ∈ Icc a b ∧ P q = v} q := by
  have hclosed : IsClosed {q | q ∈ Icc a b ∧ P q = v} := by
    have heq : {q | q ∈ Icc a b ∧ P q = v} = Icc a b ∩ P ⁻¹' {v} := by
      ext q
      simp
    rw [heq]
    exact hP.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact (isCompact_Icc.of_isClosed_subset hclosed (fun _ h ↦ h.1)).exists_isLeast hne

theorem live_quartiles_q {P : ℝ → ℝ} {c ζ : ℝ}
    (hc : 0 < c) (hζ : 0 ≤ ζ) (hζmax : ζ < 1 / 4)
    (hcontinuous : ContinuousOn P (Icc (-(c * (1 + 4 * ζ))) (c * (1 + 4 * ζ))))
    (hclose : ∀ q ∈ Icc (-(c * (1 + 4 * ζ))) (c * (1 + 4 * ζ)),
      |P q - clip01 (1 / 2 + q / (4 * c))| ≤ ζ) :
    (∃ q ∈ Icc (-(c * (1 + 4 * ζ))) (-(c * (1 - 4 * ζ))), P q = 1 / 4) ∧
    (∃ q ∈ Icc (c * (1 - 4 * ζ)) (c * (1 + 4 * ζ)), P q = 3 / 4) ∧
    (∀ q ∈ Icc (-(c * (1 + 4 * ζ))) (c * (1 + 4 * ζ)),
      P q = 1 / 4 → q ∈ Icc (-(c * (1 + 4 * ζ))) (-(c * (1 - 4 * ζ)))) ∧
    (∀ q ∈ Icc (-(c * (1 + 4 * ζ))) (c * (1 + 4 * ζ)),
      P q = 3 / 4 → q ∈ Icc (c * (1 - 4 * ζ)) (c * (1 + 4 * ζ))) := by
  let cm := c * (1 - 4 * ζ)
  let cp := c * (1 + 4 * ζ)
  have hcm : 0 < cm := mul_pos hc (by linarith)
  have hcp : 0 < cp := by dsimp [cp]; positivity
  have hmp : cm ≤ cp := by dsimp [cm, cp]; nlinarith
  have h4c : 0 < 4 * c := by positivity
  have hlin (q : ℝ) (hq : q ∈ Icc (-cp) cp) :
      |P q - (1 / 2 + q / (4 * c))| ≤ ζ := by
    have hqmul : q / (4 * c) * (4 * c) = q := div_mul_cancel₀ _ h4c.ne'
    have hx : (1 / 2 : ℝ) + q / (4 * c) ∈ Icc (0 : ℝ) 1 := by
      dsimp [cp] at hq
      constructor <;> nlinarith [hq.1, hq.2]
    simpa only [clip01_eq hx] using hclose q hq
  have hp₁ : P (-cp) ≤ 1 / 4 := by
    have hh := (abs_le.mp (hlin (-cp) ⟨le_rfl, by linarith⟩)).2
    have he : (1 / 2 : ℝ) + (-cp) / (4 * c) + ζ = 1 / 4 := by
      dsimp [cp]
      field_simp
      ring
    linarith
  have hp₂ : 1 / 4 ≤ P (-cm) := by
    have hh := (abs_le.mp (hlin (-cm) ⟨by linarith, by linarith⟩)).1
    have he : (1 / 2 : ℝ) + (-cm) / (4 * c) - ζ = 1 / 4 := by
      dsimp [cm]
      field_simp
      ring
    linarith
  have hp₃ : P cm ≤ 3 / 4 := by
    have hh := (abs_le.mp (hlin cm ⟨by linarith, hmp⟩)).2
    have he : (1 / 2 : ℝ) + cm / (4 * c) + ζ = 3 / 4 := by
      dsimp [cm]
      field_simp
      ring
    linarith
  have hp₄ : 3 / 4 ≤ P cp := by
    have hh := (abs_le.mp (hlin cp ⟨by linarith, le_rfl⟩)).1
    have he : (1 / 2 : ℝ) + cp / (4 * c) - ζ = 3 / 4 := by
      dsimp [cp]
      field_simp
      ring
    linarith
  have hlow := intermediate_value_Icc (show -cp ≤ -cm by linarith)
    (hcontinuous.mono (Icc_subset_Icc le_rfl (by linarith : -cm ≤ cp)))
    (show (1 / 4 : ℝ) ∈ Icc (P (-cp)) (P (-cm)) from ⟨hp₁, hp₂⟩)
  have hhigh := intermediate_value_Icc hmp
    (hcontinuous.mono (Icc_subset_Icc (by linarith : -cp ≤ cm) le_rfl))
    (show (3 / 4 : ℝ) ∈ Icc (P cm) (P cp) from ⟨hp₃, hp₄⟩)
  refine ⟨hlow, hhigh, ?_, ?_⟩
  · intro q hq hp
    have hh := abs_le.mp (hlin q hq)
    rw [hp] at hh
    have hmul := div_mul_cancel₀ q h4c.ne'
    constructor <;> nlinarith [mul_nonneg h4c.le (sub_nonneg.mpr hh.1),
      mul_nonneg h4c.le (sub_nonneg.mpr hh.2)]
  · intro q hq hp
    have hh := abs_le.mp (hlin q hq)
    rw [hp] at hh
    have hmul := div_mul_cancel₀ q h4c.ne'
    constructor <;> nlinarith [mul_nonneg h4c.le (sub_nonneg.mpr hh.1),
      mul_nonneg h4c.le (sub_nonneg.mpr hh.2)]

theorem jnd_from_quartile_brackets {K k J cm cp q₂₅ q₇₅ : ℝ}
    (hK : 0 < K) (hk : 0 < k) (hJ : 0 < J)
    (hm : 0 < cm) (hmp : cm ≤ cp) (hp : cp < 1)
    (h25 : q₂₅ ∈ Icc (-cp) (-cm)) (h75 : q₇₅ ∈ Icc cm cp) :
    comparisonJND K k J cm ≤
      (comparisonIncrement K k J q₇₅ - comparisonIncrement K k J q₂₅) / 2 ∧
    (comparisonIncrement K k J q₇₅ - comparisonIncrement K k J q₂₅) / 2 ≤
      comparisonJND K k J cp := by
  have hcm : cm < 1 := hmp.trans_lt hp
  have hcp : 0 < cp := hm.trans_le hmp
  have h₁ := comparison_increment_mono hK hk hJ h75.1 (h75.2.trans_lt hp)
  have h₂ := comparison_increment_mono hK hk hJ h25.2 (by linarith : -cm < 1)
  have h₃ := comparison_increment_mono hK hk hJ h75.2 hp
  have h₄ := comparison_increment_mono hK hk hJ h25.1 (by linarith [h25.2] : q₂₅ < 1)
  have hhm := comparison_half_distance (K := K) (k := k) (J := J) hm hcm
  have hhp := comparison_half_distance (K := K) (k := k) (J := J) hcp hp
  constructor <;> linarith

def AttainedJND (P : ℝ → ℝ) (K k J cm cp : ℝ) : Prop :=
  let I := Icc (comparisonIncrement K k J (-cp)) (comparisonIncrement K k J cp)
  ∃ Δ₂₅ Δ₇₅,
    IsLeast {Δ | Δ ∈ I ∧ P Δ = 1 / 4} Δ₂₅ ∧
    IsLeast {Δ | Δ ∈ I ∧ P Δ = 3 / 4} Δ₇₅ ∧
    Δ₂₅ ∈ Icc (comparisonIncrement K k J (-cp)) (comparisonIncrement K k J (-cm)) ∧
    Δ₇₅ ∈ Icc (comparisonIncrement K k J cm) (comparisonIncrement K k J cp) ∧
    comparisonJND K k J cm ≤ (Δ₇₅ - Δ₂₅) / 2 ∧
    (Δ₇₅ - Δ₂₅) / 2 ≤ comparisonJND K k J cp ∧
    ∀ Δ ∈ I,
      (P Δ = 1 / 4 → Δ ∈
        Icc (comparisonIncrement K k J (-cp)) (comparisonIncrement K k J (-cm))) ∧
      (P Δ = 3 / 4 → Δ ∈
        Icc (comparisonIncrement K k J cm) (comparisonIncrement K k J cp))

def firstQuartile (P : ℝ → ℝ) (K k J cp v : ℝ) : ℝ :=
  sInf {Δ | Δ ∈ Icc (comparisonIncrement K k J (-cp)) (comparisonIncrement K k J cp) ∧
    P Δ = v}

def attainedHalfDistance (P : ℝ → ℝ) (K k J cp : ℝ) : ℝ :=
  (firstQuartile P K k J cp (3 / 4) - firstQuartile P K k J cp (1 / 4)) / 2

theorem attained_half_distance_bounds {P : ℝ → ℝ} {K k J cm cp : ℝ}
    (h : AttainedJND P K k J cm cp) :
    comparisonJND K k J cm ≤ attainedHalfDistance P K k J cp ∧
      attainedHalfDistance P K k J cp ≤ comparisonJND K k J cp := by
  obtain ⟨Δ25, Δ75, h25, h75, _, _, hlo, hhi, _⟩ := h
  have he25 : firstQuartile P K k J cp (1 / 4) = Δ25 := h25.csInf_eq
  have he75 : firstQuartile P K k J cp (3 / 4) = Δ75 := h75.csInf_eq
  rw [attainedHalfDistance, he25, he75]
  exact ⟨hlo, hhi⟩

theorem attained_comparison_jnd {P : ℝ → ℝ} {K k J c ζ : ℝ}
    (hK : 0 < K) (hk : 0 < k) (hJ : 0 < J) (hc : 0 < c)
    (hζ : 0 ≤ ζ) (hζmax : ζ < 1 / 4) (hcp : c * (1 + 4 * ζ) < 1)
    (hcontinuous : ContinuousOn P
      (Icc (comparisonIncrement K k J (-(c * (1 + 4 * ζ))))
        (comparisonIncrement K k J (c * (1 + 4 * ζ)))))
    (hclose : ∀ q ∈ Icc (-(c * (1 + 4 * ζ))) (c * (1 + 4 * ζ)),
      |P (comparisonIncrement K k J q) - clip01 (1 / 2 + q / (4 * c))| ≤ ζ) :
    AttainedJND P K k J (c * (1 - 4 * ζ)) (c * (1 + 4 * ζ)) := by
  let cm := c * (1 - 4 * ζ)
  let cp := c * (1 + 4 * ζ)
  let D := comparisonIncrement K k J
  let I := Icc (D (-cp)) (D cp)
  have hm : 0 < cm := mul_pos hc (by linarith)
  have hp : 0 < cp := mul_pos hc (by positivity)
  have hmp : cm ≤ cp := by dsimp [cm, cp]; nlinarith
  have hmaps (q : ℝ) (hq : q ∈ Icc (-cp) cp) : D q ∈ I :=
    ⟨comparison_increment_mono hK hk hJ hq.1 (hq.2.trans_lt hcp),
      comparison_increment_mono hK hk hJ hq.2 hcp⟩
  have hDc := comparison_increment_continuous (K := K) (k := k) (J := J) hcp
  have hPc : ContinuousOn (fun q ↦ P (D q)) (Icc (-cp) cp) :=
    hcontinuous.comp hDc hmaps
  obtain ⟨h25, h75, h25all, h75all⟩ := live_quartiles_q hc hζ hζmax hPc hclose
  have hsurj (Δ : ℝ) (hΔ : Δ ∈ I) : ∃ q ∈ Icc (-cp) cp, D q = Δ :=
    intermediate_value_Icc (by linarith : -cp ≤ cp) hDc hΔ
  have hconf (Δ : ℝ) (hΔ : Δ ∈ I) :
      (P Δ = 1 / 4 → Δ ∈ Icc (D (-cp)) (D (-cm))) ∧
      (P Δ = 3 / 4 → Δ ∈ Icc (D cm) (D cp)) := by
    obtain ⟨q, hq, rfl⟩ := hsurj Δ hΔ
    constructor
    · intro hv
      have hb := h25all q hq hv
      exact ⟨comparison_increment_mono hK hk hJ hb.1 (hq.2.trans_lt hcp),
        comparison_increment_mono hK hk hJ hb.2 (by linarith : -cm < 1)⟩
    · intro hv
      have hb := h75all q hq hv
      exact ⟨comparison_increment_mono hK hk hJ hb.1 (hq.2.trans_lt hcp),
        comparison_increment_mono hK hk hJ hb.2 hcp⟩
  have hne25 : {Δ | Δ ∈ I ∧ P Δ = 1 / 4}.Nonempty := by
    obtain ⟨q, hq, hv⟩ := h25
    exact ⟨D q, hmaps q ⟨hq.1, by linarith [hq.2]⟩, hv⟩
  have hne75 : {Δ | Δ ∈ I ∧ P Δ = 3 / 4}.Nonempty := by
    obtain ⟨q, hq, hv⟩ := h75
    exact ⟨D q, hmaps q ⟨by linarith [hq.1], hq.2⟩, hv⟩
  obtain ⟨Δ25, hfirst25⟩ := first_level_on_compact hcontinuous hne25
  obtain ⟨Δ75, hfirst75⟩ := first_level_on_compact hcontinuous hne75
  obtain ⟨q25, hq25, hD25⟩ := hsurj Δ25 hfirst25.1.1
  obtain ⟨q75, hq75, hD75⟩ := hsurj Δ75 hfirst75.1.1
  have hb25 := h25all q25 hq25 (hD25 ▸ hfirst25.1.2)
  have hb75 := h75all q75 hq75 (hD75 ▸ hfirst75.1.2)
  have hJND := jnd_from_quartile_brackets hK hk hJ hm hmp hcp hb25 hb75
  change comparisonJND K k J cm ≤ (D q75 - D q25) / 2 ∧
    (D q75 - D q25) / 2 ≤ comparisonJND K k J cp at hJND
  rw [hD25, hD75] at hJND
  exact ⟨Δ25, Δ75, hfirst25, hfirst75,
    (hconf Δ25 hfirst25.1.1).1 hfirst25.1.2,
    (hconf Δ75 hfirst75.1.1).2 hfirst75.1.2, hJND.1, hJND.2, hconf⟩

end
end MindFormal.CompanionAttention
