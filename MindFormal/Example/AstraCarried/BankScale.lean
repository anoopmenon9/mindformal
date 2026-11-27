import MindFormal.Example.AstraCarried.GainParameters
import MindFormal.Example.AstraCarried.CalendarMeasurable
import MindFormal.Tools.AstraCarried.TimeScale

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

theorem calendarRelation_rescale (P : Parameters) (m : ℚ) (hm : 0 < m)
    (x r U : ℝ → Fin N → ℝ) (t : ℝ) (W : RelationBank N) :
    calendarRelation (P.withGain m hm) (fun s ↦ x (m * s)) (fun s ↦ r (m * s))
      (fun s ↦ U (m * s)) t W =
      (m : ℝ) • calendarRelation (P.withGain 1 (by norm_num)) x r U (m * t) W := by
  ext ij
  simp [calendarRelation, Parameters.withGain]

/-- Gain and calendar time scale together. The step bank is constructed
once at unit dose; the same complete bank is reached at physical time T/m.
This keeps its finite bound independent of the later positive-gain choice. -/
theorem bank_time_scale (P : Parameters) (m : ℚ) (hm : 0 < m) {T : ℝ}
    (a : ℝ → Fin N → ℝ) (Z : ℝ → RelationBank N) (hZ : Continuous Z)
    (hi : IntervalIntegrable
      (fun t ↦ calendarRelation (P.withGain 1 (by norm_num)) a a (fun _ ↦ 0) t (Z t))
      volume 0 T)
    (he : ∀ t ∈ Icc 0 T, Z t = Z 0 + ∫ s in (0 : ℝ)..t,
      calendarRelation (P.withGain 1 (by norm_num)) a a (fun _ ↦ 0) s (Z s)) :
    let W := fun t ↦ Z (m * t)
    let b := fun t ↦ a (m * t)
    Continuous W ∧
      (∀ t ∈ Icc 0 (T / m), W t = W 0 + ∫ s in (0 : ℝ)..t,
        calendarRelation (P.withGain m hm) b b (fun _ ↦ 0) s (W s)) ∧
      IntervalIntegrable
        (fun t ↦ calendarRelation (P.withGain m hm) b b (fun _ ↦ 0) t (W t))
        volume 0 (T / m) ∧ W (T / m) = Z T := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let f := fun t ↦ calendarRelation (P.withGain 1 (by norm_num)) a a (fun _ ↦ 0) t (Z t)
  have hf (t : ℝ) : calendarRelation (P.withGain m hm)
      (fun s ↦ a (m * s)) (fun s ↦ a (m * s)) (fun _ ↦ 0) t (Z (m * t)) =
      (m : ℝ) • f (m * t) := calendarRelation_rescale P m hm a a (fun _ ↦ 0) t _
  refine ⟨hZ.comp (continuous_const.mul continuous_id), ?_, ?_, ?_⟩
  · intro t ht
    simp only [hf, mul_zero]
    rw [scaled_integral]
    apply he
    exact ⟨mul_nonneg hmR.le ht.1, by simpa only [mul_comm] using (le_div_iff₀ hmR).mp ht.2⟩
  · simpa only [hf] using scaled_integrable (m := (m : ℝ)) hi
  · field_simp

end
end MindFormal.AstraCarried
