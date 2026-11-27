import MindFormal.Example.A705SupportPrograms.SharedRun

set_option linter.style.header false
set_option linter.style.longLine false

/-! On the original tube every activity and trace of the shared completion stays below `.9 + 2b`,
and with no primary delivery every value stays within a small multiple of its innovation. -/
namespace MindFormal.A705SupportPrograms.Shared
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

open A617PaperConsumers.Formation (valueRow ValueRows valueCorrection correction_bound port)

theorem residual_eq (u : Fin 6 → ℝ) (z : MindState (Fin 6) 2 Unit Unit) (hz : PhysicalMindState z)
    (b : Fin 2) :
    assembledResidual (canonicalPresenceData (mind amplitude).drift) u z () b =
      u (port b) + valueCorrection z b := by
  have hg (j : Fin 6) : canonicalPresenceGradient (mind amplitude).presence
      (mindTrace z j) () = 1 := by
    change (base.drift base_admissible).presenceDerivative (mindTrace z j) () = 1
    simpa only [base, A617PaperConsumers.Formation.base, Rat.cast_one] using
      base.presenceDerivative_eq base_admissible (mindTrace z j) (hz.2 j) ()
  have hr : (mind amplitude).drift.reward u b = u (port b) := by
    change (∑ i : {i // i ∈ base.primary}, (base.delivery b i.val : ℝ) * u i.val) = _
    rw [Finset.sum_coe_sort base.primary (fun i ↦ (base.delivery b i : ℝ) * u i)]
    fin_cases b <;> norm_num [base, A617PaperConsumers.Formation.base, port]
  change (mind amplitude).drift.reward u b + _ = _
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hrate : (mind amplitude).rate () = 10 := by
    norm_num [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base]
  have hτ : (mind amplitude).τ () = 1 := by
    norm_num [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base]
  have hp : (mind amplitude).presence (mindTrace z j) = mindTrace z j () := by
    simp [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base]
  simp only [assembledPresenceRate, canonicalPresenceData, EquationInstance.drift,
    Finset.univ_unique, Finset.sum_singleton, hg, one_mul, hrate, hτ, hp, div_one]

theorem value_drift_bound (z : MindState (Fin 6) 2 Unit Unit) (u q : Fin 6 → ℝ)
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 901 / 1000)
    (hr : ∀ i, mindTrace z i () ≤ 901 / 1000) (hu : ∀ b, u (port b) = 0) (a : ValueRows) :
    |assembledDrift (canonicalPresenceData (mind amplitude).drift) u q z (valueRow a)| ≤
      0 + (6 / 100000) * ‖fun k : ValueRows ↦ z (valueRow k)‖ := by
  let V := ‖fun k : ValueRows ↦ z (valueRow k)‖
  have hV : 0 ≤ V := norm_nonneg _
  have hv (i : Fin 6) (b : Fin 2) : |mindValue z i b ()| ≤ V :=
    norm_le_pi_norm (fun k : ValueRows ↦ z (valueRow k)) (i, b, ())
  have hc := correction_bound z hV (fun i ↦ ⟨hz.1 i, hx i⟩)
    (fun i ↦ ⟨hz.2 i (), hr i⟩) hv a.2.1
  have hd : |assembledResidual (canonicalPresenceData (mind amplitude).drift) u z () a.2.1| ≤
      60 * V := by
    rw [residual_eq u z hz, hu a.2.1, zero_add]
    exact hc
  have hη : |(mind amplitude).η a.2.1| ≤ 1 / 10 ^ 6 := by
    norm_num [mind, base, RationalMind.toInstance]
  have hr' : |mindTrace z a.1 ()| ≤ 1 := by
    rw [abs_of_nonneg (hz.2 a.1 ())]
    linarith [hr a.1]
  have hdrow : assembledDrift (canonicalPresenceData (mind amplitude).drift) u q z (valueRow a) =
      mindTrace z a.1 () * (mind amplitude).η a.2.1 *
        assembledResidual (canonicalPresenceData (mind amplitude).drift) u z () a.2.1 := by
    change (mind amplitude).presence (mindTrace z a.1) * (mind amplitude).η a.2.1 *
      (mind amplitude).response (assembledResidual (canonicalPresenceData (mind amplitude).drift)
        u z ()) a.2.1 = _
    have hp : (mind amplitude).presence (mindTrace z a.1) = mindTrace z a.1 () := by
      simp [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base]
    rw [hp]
    congr 1
    rcases a with ⟨i, b, t⟩
    fin_cases b <;> simp [mind, RationalMind.toInstance, base, A617PaperConsumers.Formation.base]
  rw [hdrow, abs_mul, abs_mul]
  have hp := mul_le_mul hr' hη (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hh := mul_le_mul hp hd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * (1 / 10 ^ 6))
  refine hh.trans ?_
  dsimp [V]
  nlinarith

variable (G : PhysicalGlobalData 6 2 Unit Unit)
  (hdata : G.data = canonicalPresenceData (mind amplitude).drift)
  (hstart : G.state 0 = (A617PaperConsumers.Formation.start : PhysicalState 6 2 Unit Unit).val)

include hdata hstart in
/-- On the original tube every actual activity and D4 trace stays below `.9 + 2b`. -/
theorem activity_trace_caps {t b X : ℝ} (hb : 0 ≤ b) (hX : 9 / 10 + 2 * b ≤ X)
    (hnoise : ∀ r ∈ Icc 0 t, ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ r ∈ Icc 0 t, ∀ i,
      (0 ≤ G.x r i ∧ G.x r i ≤ X) ∧ (0 ≤ G.r r i () ∧ G.r r i () ≤ X) := by
  have hX0 : 0 ≤ X := by linarith
  have hx : ∀ r ∈ Icc 0 t, ∀ i, mindActivity (G.state r) i ≤ X := by
    intro r hr i
    have hn := G.activity_near_targetConv i (fun s hsr ↦ hnoise s hsr i) r hr
    have hc := G.targetConv_le i hr.1
    rw [(physical_constants G hdata).2.2.1] at hc
    have h0 : mindActivity (G.state 0) i = 0 := start_activity G hstart i
    rw [h0] at hc
    norm_num at hc
    linarith [(abs_le.mp hn).2]
  intro r hr i
  exact ⟨⟨(G.realPath r).property.1 i, hx r hr i⟩,
    ⟨(G.realPath r).property.2 i (), G.trace_le hr.1 le_rfl
      (fun j l ↦ by cases l; rw [show mindTrace (G.state 0) j () = G.r 0 j () from rfl,
        start_trace G hstart j]; exact hX0)
      (fun s hsr ↦ hx s ⟨hsr.1, hsr.2.trans hr.2⟩) i ()⟩⟩

include hdata hstart in
/-- With no primary delivery and the tube on activities and values through `t ≤ 49.25`, every
value stays within `.001`. -/
theorem value_caps {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ 197 / 4)
    (hu : ∀ r ∈ Ioc 0 t, ∀ b, G.input r (port b) = 0)
    (hξx : ∀ r ∈ Icc 0 t, ∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ 1 / 2000)
    (hξv : ∀ r ∈ Icc 0 t, ∀ a : ValueRows, |G.driver r.toNNReal (valueRow a)| ≤ 1 / 2000) :
    ∀ i b, |G.v t i b ()| ≤ 1 / 1000 := by
  have hcaps := activity_trace_caps G hdata hstart (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    (X := 901 / 1000) (by norm_num) hξx
  have hd r (hr : r ∈ Ioc 0 t) a :
      |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) (valueRow a)| ≤
        0 + (6 / 100000) * ‖fun k : ValueRows ↦ G.state r (valueRow k)‖ := by
    rw [hdata]
    exact value_drift_bound (G.state r) (G.input r) (G.pulse r) (G.realPath r).property
      (fun i ↦ (hcaps r ⟨hr.1.le, hr.2⟩ i).1.2) (fun i ↦ (hcaps r ⟨hr.1.le, hr.2⟩ i).2.2)
      (hu r hr) a
  have hexp : Real.exp ((6 / 100000) * t) ≤ 2 := by
    have he := Real.exp_le_exp.mpr (show (6 / 100000) * t ≤ (1 / 2 : ℝ) by nlinarith)
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at this; linarith
    exact he.trans he2
  intro i k
  have hh := G.nonfloor_linear_from valueRow (fun _ ↦ rfl) le_rfl ht
    (W := 0) (b := 1 / 2000) (F := 0) (c := 6 / 100000)
    le_rfl (by norm_num) le_rfl (by norm_num)
    (fun a ↦ by
      change |G.v 0 a.1 a.2.1 ()| ≤ 0
      rw [start_value G hstart]
      norm_num)
    (fun r hr a ↦ by
      simpa only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero]
        using hξv r hr a) hd (i, k, ())
  change |G.v t i k ()| ≤ _ at hh
  simp only [zero_add, sub_zero, zero_mul, zero_div, add_zero] at hh
  have h1 := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  linarith

end
end MindFormal.A705SupportPrograms.Shared
