import MindFormal.Chapters.Ch07Concepts.CoholdingTraceFormula
set_option linter.style.header false

namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory

/-- The carried D4 tail after a finite ramp. The trace at the switching
instant is carried from the preceding ramp, rather than reset to activity. -/
theorem rampTrace_after_from_entry {lam t₀ t : ℝ} (ht₀ : 0 < t₀) (htt₀ : t₀ ≤ t) :
    rampTrace lam t₀ t = 1 - (1 - rampTrace lam t₀ t₀) * Real.exp (-lam * (t - t₀)) := by
  have hw (s : ℝ) : HasDerivAt
      (fun s ↦ Real.exp (lam * s) * rampTrace lam t₀ s)
      (lam * Real.exp (lam * s) * ramp t₀ s) s := by
    have h := (((hasDerivAt_id s).const_mul lam).exp).mul (rampTrace_hasDerivAt lam t₀ s)
    exact h.congr_deriv (by dsimp only [id]; ring)
  have hi : (∫ s in t₀..t, lam * Real.exp (lam * s) * ramp t₀ s) =
      Real.exp (lam * t) * rampTrace lam t₀ t -
        Real.exp (lam * t₀) * rampTrace lam t₀ t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw s)
      ((by fun_prop : Continuous fun s : ℝ ↦
        lam * Real.exp (lam * s) * ramp t₀ s).intervalIntegrable t₀ t)
  have he : (∫ s in t₀..t, lam * Real.exp (lam * s) * ramp t₀ s) =
      Real.exp (lam * t) - Real.exp (lam * t₀) := by
    have hsplit : (∫ s in t₀..t, lam * Real.exp (lam * s) * ramp t₀ s) =
        ∫ s in t₀..t, lam * Real.exp (lam * s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [uIcc_of_le htt₀] at hs
      rw [ramp_settled ht₀ hs.1, mul_one]
    rw [hsplit]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ by
        convert ((hasDerivAt_id s).const_mul lam).exp using 1
        simp [id, mul_comm])
      ((by fun_prop : Continuous fun s : ℝ ↦ lam * Real.exp (lam * s)).intervalIntegrable t₀ t)
  have hratio : Real.exp (-lam * (t - t₀)) = Real.exp (lam * t₀) / Real.exp (lam * t) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hratio]
  have hcalc := hi.symm.trans he
  field_simp [Real.exp_ne_zero]
  nlinarith [hcalc]

/-- CT1 C5's complete elementary trace formula, including the real
finite trace tail after the ramp ends. -/
theorem rampTrace_after {lam t₀ t : ℝ} (hlam : 0 < lam) (ht₀ : 0 < t₀) (htt₀ : t₀ ≤ t) :
    rampTrace lam t₀ t = 1 -
      (1 - Real.exp (-lam * t₀)) * Real.exp (-lam * (t - t₀)) / (lam * t₀) := by
  rw [rampTrace_after_from_entry ht₀ htt₀, rampTrace_before hlam ht₀ ht₀.le le_rfl,
    div_self ht₀.ne']
  ring

end
end MindFormal.ConceptPreparation
