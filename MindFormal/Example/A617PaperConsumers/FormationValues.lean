import MindFormal.Example.A617PaperConsumers.FormationCaps

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

abbrev ValueRows := Fin 6 × Fin 2 × Unit

def valueRow (a : ValueRows) : Coord := .inr (.inr (.inl a))

def valueCorrection (z : MindState (Fin 6) 2 Unit Unit) (b : Fin 2) : ℝ :=
  ∑ j, (10 * (mindActivity z j - mindTrace z j ()) - mindTrace z j ()) * mindValue z j b ()

theorem residual_eq (ε noise : ℝ) (u : Fin 6 → ℝ)
    (z : MindState (Fin 6) 2 Unit Unit) (hz : PhysicalMindState z) (b : Fin 2) :
    assembledResidual (canonicalPresenceData (mind ε noise).drift) u z () b =
      u (port b) + valueCorrection z b := by
  have hg (j : Fin 6) : canonicalPresenceGradient (mind ε noise).presence
      (mindTrace z j) () = 1 := by
    change (base.drift base_admissible).presenceDerivative (mindTrace z j) () = 1
    simpa only [base, Rat.cast_one] using
      base.presenceDerivative_eq base_admissible (mindTrace z j) (hz.2 j) ()
  have hr : (mind ε noise).drift.reward u b = u (port b) := by
    change (∑ i : {i // i ∈ base.primary}, (base.delivery b i.val : ℝ) * u i.val) = _
    rw [Finset.sum_coe_sort base.primary (fun i ↦ (base.delivery b i : ℝ) * u i)]
    fin_cases b <;> norm_num [base, port]
  change (mind ε noise).drift.reward u b + _ = _
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hrate : (mind ε noise).rate () = 10 := by
    norm_num [mind, RationalMind.toInstance, base]
  have hτ : (mind ε noise).τ () = 1 := by
    norm_num [mind, RationalMind.toInstance, base]
  have hp : (mind ε noise).presence (mindTrace z j) = mindTrace z j () := by
    simp [mind, RationalMind.toInstance, base]
  simp only [assembledPresenceRate, canonicalPresenceData, EquationInstance.drift,
    Finset.univ_unique, Finset.sum_singleton, hg, one_mul, hrate, hτ, hp, div_one]

/-- The complete III feedback is bounded using its signed coefficient,
rather than separately charging the two parts of the D4 derivative. -/
theorem correction_bound (z : MindState (Fin 6) 2 Unit Unit) {V : ℝ}
    (_hV : 0 ≤ V) (hx : ∀ i, 0 ≤ mindActivity z i ∧ mindActivity z i ≤ 901 / 1000)
    (hr : ∀ i, 0 ≤ mindTrace z i () ∧ mindTrace z i () ≤ 901 / 1000)
    (hv : ∀ i b, |mindValue z i b ()| ≤ V) (b : Fin 2) :
    |valueCorrection z b| ≤ 60 * V := by
  have hc (j : Fin 6) : |10 * (mindActivity z j - mindTrace z j ()) - mindTrace z j ()| ≤ 10 := by
    exact abs_le.mpr ⟨by linarith [(hx j).1, (hr j).2],
      by linarith [(hx j).2, (hr j).1]⟩
  calc
    _ ≤ ∑ j, |(10 * (mindActivity z j - mindTrace z j ()) - mindTrace z j ()) *
        mindValue z j b ()| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 6, 10 * V := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hc j) (hv j b) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

theorem value_drift_bound (ε noise : ℝ) (_hε : 0 ≤ ε)
    (z : MindState (Fin 6) 2 Unit Unit) (u q : Fin 6 → ℝ)
    (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ 901 / 1000)
    (hr : ∀ i, mindTrace z i () ≤ 901 / 1000)
    (hu : ∀ b, |u (port b)| ≤ 2 * ε) (a : ValueRows) :
    |assembledDrift (canonicalPresenceData (mind ε noise).drift) u q z (valueRow a)| ≤
      ε / 250000 + (3 / 25000) * ‖fun k : ValueRows ↦ z (valueRow k)‖ := by
  let V := ‖fun k : ValueRows ↦ z (valueRow k)‖
  have hV : 0 ≤ V := norm_nonneg _
  have hv (i : Fin 6) (b : Fin 2) : |mindValue z i b ()| ≤ V :=
    norm_le_pi_norm (fun k : ValueRows ↦ z (valueRow k)) (i, b, ())
  have hc := correction_bound z hV (fun i ↦ ⟨hz.1 i, hx i⟩)
    (fun i ↦ ⟨hz.2 i (), hr i⟩) hv a.2.1
  have hd : |assembledResidual (canonicalPresenceData (mind ε noise).drift) u z () a.2.1| ≤
      2 * ε + 60 * V := by
    rw [residual_eq ε noise u z hz]
    exact (abs_add_le _ _).trans (add_le_add (hu a.2.1) hc)
  have hη : |(mind ε noise).η a.2.1| ≤ 2 / 10 ^ 6 := by
    rcases a with ⟨i, b, t⟩
    fin_cases b <;> norm_num [mind, base, RationalMind.toInstance]
  have hr' : |mindTrace z a.1 ()| ≤ 1 := by
    rw [abs_of_nonneg (hz.2 a.1 ())]
    linarith [hr a.1]
  have hdrow : assembledDrift (canonicalPresenceData (mind ε noise).drift) u q z (valueRow a) =
      mindTrace z a.1 () * (mind ε noise).η a.2.1 *
        assembledResidual (canonicalPresenceData (mind ε noise).drift) u z () a.2.1 := by
    change (mind ε noise).presence (mindTrace z a.1) * (mind ε noise).η a.2.1 *
      (mind ε noise).response (assembledResidual (canonicalPresenceData (mind ε noise).drift)
        u z ()) a.2.1 = _
    have hp : (mind ε noise).presence (mindTrace z a.1) = mindTrace z a.1 () := by
      simp [mind, RationalMind.toInstance, base]
    rw [hp]
    congr 1
    rcases a with ⟨i, b, t⟩
    fin_cases b <;> simp [mind, RationalMind.toInstance, base]
  rw [hdrow]
  rw [abs_mul, abs_mul]
  have hp := mul_le_mul hr' hη (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hh := mul_le_mul hp hd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * (2 / 10 ^ 6))
  exact hh.trans_eq (by dsimp [V]; ring)

end
end MindFormal.A617PaperConsumers.Formation
