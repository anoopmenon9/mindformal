import MindFormal.Run.A617Settling.TimedLimits
import MindFormal.Run.ResidualNative
set_option linter.style.header false

/-! The original half-open attention windows converge away from event
and expiry times. The unfinished entering pulse is retained separately. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable

theorem timedHistory_pulse_formula {H : ℝ} {L : ℕ} (e : Fin L → ℝ)
    (p t : ℝ) (ht : t ≤ H) :
    historyPulse p (timedHistory H e) t 0 =
      if ∃ k : Fin L, e k ≤ t ∧ t < e k+p then 1 else 0 := by
  have he : (∃ k, ((timedHistory H e).val k).2 = Sum.inl 0 ∧
      ((timedHistory H e).val k).1 ≤ t ∧
      t < ((timedHistory H e).val k).1+p) ↔
      ∃ k : Fin L, e k ≤ t ∧ t < e k+p := by
    constructor
    · rintro ⟨k,hk,hkt,hkp⟩
      obtain ⟨hkl,hkH⟩ := (timedHistory_inl H e k 0).mp hk
      rw [timedHistory_present H e ⟨k,hkl⟩ hkH] at hkt hkp
      exact ⟨⟨k,hkl⟩,hkt,hkp⟩
    · rintro ⟨k,hkt,hkp⟩
      refine ⟨k,?_⟩
      rw [timedHistory_present H e k (hkt.trans ht)]
      exact ⟨rfl,hkt,hkp⟩
  simp only [historyPulse,he]

theorem real_comparisons_eventually {e : ℕ → ℝ} {z t : ℝ}
    (he : Tendsto e atTop (𝓝 z)) (hne : z ≠ t) :
    ∀ᶠ n in atTop, (e n ≤ t ↔ z ≤ t) ∧ (e n < t ↔ z < t) := by
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [he.eventually (gt_mem_nhds h)] with n hn
    exact ⟨iff_of_true hn.le h.le,iff_of_true hn h⟩
  · filter_upwards [he.eventually (lt_mem_nhds h)] with n hn
    exact ⟨iff_of_false (not_le.mpr hn) (not_le.mpr h),
      iff_of_false (not_lt.mpr hn.le) (not_lt.mpr h.le)⟩

theorem timedHistory_pulse_eventually {H : ℝ} {L : ℕ}
    (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ) (he : Tendsto e atTop (𝓝 z))
    (p t : ℝ) (ht : t ≤ H) (hne : ∀ k, z k ≠ t ∧ z k + p ≠ t) :
    ∀ᶠ n in atTop, historyPulse p (timedHistory H (e n)) t 0 =
      historyPulse p (timedHistory H z) t 0 := by
  have hc (k : Fin L) : ∀ᶠ n in atTop,
      (e n k ≤ t ∧ t < e n k+p ↔ z k ≤ t ∧ t < z k+p) := by
    have hk := (continuous_apply k).tendsto z |>.comp he
    filter_upwards [real_comparisons_eventually hk (hne k).1,
      real_comparisons_eventually (hk.add_const p) (hne k).2] with n hn hm
    exact and_congr hn.1 (by simpa only [not_le,Function.comp_apply] using not_congr hm.1)
  filter_upwards [Filter.eventually_all.mpr hc] with n hn
  rw [timedHistory_pulse_formula _ p t ht,timedHistory_pulse_formula _ p t ht]
  simp only [exists_congr hn]

theorem timedHistory_residualPulse_eventually {H : ℝ} {L : ℕ}
    (e : ℕ → Fin L → ℝ) (z : Fin L → ℝ) (he : Tendsto e atTop (𝓝 z))
    (r : ℕ → Fin 1 → ℝ≥0) (r₀ : Fin 1 → ℝ≥0) (hr : Tendsto r atTop (𝓝 r₀))
    (p t : ℝ) (ht : t ≤ H) (hne : ∀ k, z k ≠ t ∧ z k + p ≠ t)
    (hrt : (r₀ 0 : ℝ) ≠ t) :
    ∀ᶠ n in atTop, residualPulse (r n) p (timedHistory H (e n)) t =
      residualPulse r₀ p (timedHistory H z) t := by
  have hr' := (continuous_subtype_val.comp (continuous_apply (0 : Fin 1))).tendsto r₀
    |>.comp hr
  filter_upwards [timedHistory_pulse_eventually e z he p t ht hne,
    real_comparisons_eventually hr' hrt] with n hn hm
  change ((r n 0 : ℝ) ≤ t ↔ (r₀ 0 : ℝ) ≤ t) ∧
    ((r n 0 : ℝ) < t ↔ (r₀ 0 : ℝ) < t) at hm
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [residualPulse,hn,show (t < (r n 0 : ℝ) ↔ t < (r₀ 0 : ℝ)) from
    by simpa only [not_le] using not_congr hm.1]

end
end MindFormal.A617Settling
