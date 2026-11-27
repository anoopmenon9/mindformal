import MindFormal.Example.A617PaperConsumers.NORAdmission
import MindFormal.Run.RestartedBounds

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem prediction_bound {N : ℕ} (z : MindState (Fin N) 2 (Fin 2) Unit) {W : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (i : Fin N) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ N * W := by
  have hW0 := (abs_nonneg _).trans (hW i i)
  calc
    _ ≤ ∑ j, |mindRelation z i j * mindActivity z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, W * 1 := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hz.1 j)]
      exact mul_le_mul (hW i j) (hx j) (hz.1 j) hW0
    _ = _ := by simp

/-- The entire original II coefficient, including prediction, self-link,
both writers, arbitrary four value coordinates per content and every pulse.
The compact caps below are used only in an estimate, never as regulators. -/
theorem relation_drift_bound {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
    (z : MindState (Fin N) 2 (Fin 2) Unit) (u q : Fin N → ℝ) {U W : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hr : ∀ i, mindTrace z i () ≤ 1) (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ U) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin N) :
    |assembledDrift (canonicalPresenceData (mind hN s).drift) u q z (.inl (i, j))| ≤
      (1 / 100 : ℝ) / N ^ 2 * ((1 / 100) * (U + 2 / 10000 + N * W) + (99 / 100) * (1 + W)) := by
  let d := canonicalPresenceData (mind hN s).drift
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW i j)
  have hU0 : 0 ≤ U := (hu i).1.trans (hu i).2
  have hβ : d.β = (99 / 100 : ℝ) := by
    norm_num [d, mind, base, RationalMind.toInstance, EquationInstance.drift, canonicalPresenceData]
  have hC : |d.presence (mindTrace z j)| ≤ 1 := by
    simpa [d, mind, base, RationalMind.toInstance, EquationInstance.drift, canonicalPresenceData]
      using (abs_le.mpr ⟨by linarith [hz.2 j ()], hr j⟩ : |mindTrace z j ()| ≤ 1)
  have hp := prediction_bound z hz hx hW i
  have hd := drive_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10000) (hu i).1 (hq i) (mindValue z i)
  have he : |d.drive (u i) (q i) (mindValue z i)| ≤ U + 2 / 10000 := by
    change |drive (1 / 10000) (u i) (q i) (mindValue z i)| ≤ _
    exact abs_le.mpr ⟨by linarith [hd.1, (hu i).1], by linarith [hd.2, (hu i).2]⟩
  have hgain := gain_bounds (base_gain_pos hN) (by norm_num : (0 : ℝ) ≤ 1)
    (fun a b ↦ |assembledResidual d u z a b|)
  have hM : |d.gain (fun a b ↦ |assembledResidual d u z a b|)| ≤ (1 / 100 : ℝ) / N ^ 2 := by
    change |gain ((1 / 100 : ℝ) / (2 * N ^ 2)) 1 _| ≤ _
    rw [abs_of_pos ((base_gain_pos hN).trans_le hgain.1)]
    convert hgain.2 using 1
    ring
  have hfirst : |(1 - d.β) * d.presence (mindTrace z j) *
      (d.drive (u i) (q i) (mindValue z i) - ∑ l, mindRelation z i l * mindActivity z l)| ≤
      (1 / 100 : ℝ) * (U + 2 / 10000 + N * W) := by
    rw [hβ]
    rw [abs_mul, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 - 99 / 100)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 1 - 99 / 100))
      ((abs_sub _ _).trans (add_le_add he hp)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ (1 - 99 / 100) * 1)
    convert hh using 1 <;> ring
  have hsecond : |d.β * mindActivity z i * (d.presence (mindTrace z j) - mindRelation z i j)| ≤
      (99 / 100 : ℝ) * (1 + W) := by
    rw [hβ]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 99 / 100), abs_of_nonneg (hz.1 i)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left (hx i) (by norm_num : (0 : ℝ) ≤ 99 / 100))
      ((abs_sub _ _).trans (add_le_add hC (hW i j))) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ (99 / 100) * 1)
    simpa only [mul_one] using hh
  change |(_ + _) * d.gain _| ≤ _
  rw [abs_mul]
  have hh := mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hM
    (abs_nonneg _) (by positivity)
  exact hh.trans_eq (by ring)

/-- ReLU preserves the bound against the entire received comparison
display; the two primary ports are charged by the unit return allowance. -/
theorem input_perturbation {N : ℕ} (hN : 5 ≤ N) (s : ℝ)
    (z : MindState (Fin N) 2 (Fin 2) Unit) (u u₀ q : Fin N → ℝ) {W : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W)
    (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) (hret : ∀ i, |u i - u₀ i| ≤ 1)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin N) :
    |assembledInputs (canonicalPresenceData (mind hN s).drift) u q z i - u₀ i| ≤
      N * W + 1 + 2 / 10000 := by
  have hp := prediction_bound z hz hx hW i
  have hd := drive_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10000) (hu i) (hq i) (mindValue z i)
  have he : |drive (1 / 10000) (u i) (q i) (mindValue z i) - u i| ≤ 2 / 10000 :=
    abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
  let p := ∑ j, mindRelation z i j * mindActivity z j
  have hraw : |drive (1 / 10000) (u i) (q i) (mindValue z i) + p - u₀ i| ≤
      N * W + 1 + 2 / 10000 := by
    rw [show drive (1 / 10000) (u i) (q i) (mindValue z i) + p - u₀ i =
      (drive (1 / 10000) (u i) (q i) (mindValue z i) - u i) + p + (u i - u₀ i) by ring]
    exact ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add he hp)) (hret i))).trans_eq (by ring)
  have hh := abs_max_sub_max_le_abs
    (drive (1 / 10000) (u i) (q i) (mindValue z i) + p) (u₀ i) 0
  rw [max_eq_left (show (0 : ℝ) ≤ u₀ i from hu₀ i)] at hh
  simpa [assembledInputs, canonicalPresenceData, mind, base, RationalMind.toInstance,
    EquationInstance.drift, positivePartTransform, oneContentDriftData, rawInput, p]
    using hh.trans hraw

/-- A global affine bound on the complete relation row vector. It proves
the stopped-box estimate without introducing a physical stop or regulator. -/
theorem relation_linear_bound {N : ℕ} (hN : 5 ≤ N) {B W : ℝ}
    (hW : 0 ≤ W) :
    (1 / 100 : ℝ) / N ^ 2 * ((1 / 100) * (N ^ 2 * B + 2 / 10000 + N * W) +
      (99 / 100) * (1 + W)) ≤ (1 / 10000) * B + 4 / 10000 + (1 / 1000) * W := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hc : (990002 / 100000000 : ℝ) ≤ (4 / 10000) * N ^ 2 := by
    nlinarith [sq_nonneg ((N : ℝ) - 5)]
  have hs : (1 / 10000 : ℝ) * N + 99 / 10000 ≤ (1 / 1000) * N ^ 2 := by
    nlinarith [sq_nonneg ((N : ℝ) - 5)]
  have hm := mul_le_mul_of_nonneg_right hs hW
  rw [show (1 / 100 : ℝ) / N ^ 2 * ((1 / 100) * (N ^ 2 * B + 2 / 10000 + N * W) +
      (99 / 100) * (1 + W)) = (1 / 10000) * B +
      (990002 / 100000000 + ((1 / 10000) * N + 99 / 10000) * W) / N ^ 2 by
        field_simp [hn0.ne']; ring]
  rw [add_assoc]
  apply add_le_add le_rfl
  apply (div_le_iff₀ (sq_pos_of_pos hn0)).mpr
  nlinarith

end
end MindFormal.A617PaperConsumers.Moving.NOR
