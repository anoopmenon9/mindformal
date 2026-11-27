import MindFormal.Chapters.Ch20.CaptureBounds
import MindFormal.Chapters.Ch12.Stationary
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal.Capture
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- CA1's complete credit integral. The residual retains every moving
presence derivative, all contents, value kinds and horizons. -/
def creditIntegral (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (p : Fin N) (b : Fin n) (a : T) : ℝ :=
  let G := E.supportHistory ω
  ∫ s in (0 : ℝ)..t, G.data.presence (mindTrace (G.state s) p) * G.data.η b *
    G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b

/-- Positive systematic endpoint change is exactly positive integrated
credit, with the actual native innovation subtracted, never discarded. -/
theorem systematic_endpoint_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin N) (b : Fin n) (a : T) :
    0 < (E.supportHistory ω).v t p b a - (E.supportHistory ω).v 0 p b a -
      (E.supportHistory ω).driver t.toNNReal (.inr (.inr (.inl (p,b,a)))) ↔
      0 < creditIntegral E ω t p b a := by
  have h := actual_value_accounting (E.supportHistory ω) t ht p b a
  change (E.supportHistory ω).v t p b a - (E.supportHistory ω).v 0 p b a =
    creditIntegral E ω t p b a + _ at h
  change 0 < _ - _ - _ ↔ _
  rw [show (E.supportHistory ω).v t p b a - (E.supportHistory ω).v 0 p b a -
      (E.supportHistory ω).driver t.toNNReal (.inr (.inr (.inl (p,b,a)))) =
      creditIntegral E ω t p b a by linarith]

/-- CA1's sufficient reliable endpoint margin on the same native loading
certificate. The chance that certified credit exceeds the allowance but
the endpoint does not rise is at most the coordinate innovation price. -/
theorem positive_endpoint_price (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (p : Fin N) (b : Fin n) (a : T)
    {allowance σ : ℝ} (ha : 0 < allowance) :
    E.ground.μ.real {ω | E.LinearLoadingBound
      (coordinateWeight (.inr (.inr (.inl (p,b,a))))) H σ ω ∧
      allowance < creditIntegral E ω H p b a ∧
      (E.supportHistory ω).v H p b a ≤ (E.supportHistory ω).v 0 p b a} ≤
      projectedNoisePrice allowance σ H := by
  have := E.ground.probability
  let c : CoordinateIndex (Fin N) n T Λ := .inr (.inr (.inl (p,b,a)))
  have hid : ∀ᵐ ω ∂E.ground.μ,
      (E.supportHistory ω).driver H c = E.ownPath H ω c := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hg
    exact E.own_driver_eq hg H c
  apply le_trans _ (coordinate_noise_price E c hH ha)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hid] with ω hi hω
  refine ⟨⟨H,le_rfl,?_⟩,hω.1⟩
  have h := actual_value_accounting (E.supportHistory ω) H H.coe_nonneg p b a
  change (E.supportHistory ω).v H p b a - (E.supportHistory ω).v 0 p b a =
    creditIntegral E ω H p b a + _ at h
  rw [Real.toNNReal_coe, hi] at h
  have hn : E.ownPath H ω c < -allowance := by linarith [hω.2.1,hω.2.2]
  exact le_of_lt (lt_of_lt_of_le (by linarith : allowance < -E.ownPath H ω c)
    (neg_le_abs _))

/-- At a matched state only the coordinate magnitudes enter the admitted
drive order. Its weak conclusion includes saturated and flat branches. -/
theorem magnitude_drive_order {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : ℝ) (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v w : Fin n → T → ℝ) (hm : ∀ b t, |v b t| ≤ |w b t|) :
    I.drive u q v ≤ I.drive u q w :=
  A.drive_magnitude_monotone u hu q hq v w hm

/-- Value alone supplies no deterministic self-start when external input,
focus and the entire other raw support stay absent. The native innovation
is explicitly zero only for this deterministic comparison; values and all
other coordinates may move. Noise-driven starts are not excluded. -/
theorem no_value_self_start (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (p : Fin N) (hstart : (E.supportHistory ω).x 0 p = 0)
    (hinput : ∀ s ∈ Icc (0 : ℝ) H, (E.supportHistory ω).input s p = 0)
    (hfocus : ∀ s ∈ Icc (0 : ℝ) H, (E.supportHistory ω).pulse s p = 0)
    (hsupport : ∀ s ∈ Icc (0 : ℝ) H,
      (E.supportHistory ω).residue s p +
        ∑ j, (E.supportHistory ω).W s p j * (E.supportHistory ω).x s j ≤ 0)
    (hnoise : ∀ s : ℝ≥0, s ≤ H →
      (E.supportHistory ω).driver s (.inr (.inl p)) = 0) :
    ∀ t ∈ Icc (0 : ℝ) H, (E.supportHistory ω).x t p = 0 := by
  let G := E.supportHistory ω
  have htarget : ∀ s ∈ Icc (0 : ℝ) H, G.target p s = 0 := by
    intro s hs
    have he : G.e s p = 0 := by
      change E.mind.drive (G.input s p) (G.pulse s p) (G.v s p) = 0
      rw [hinput s hs, hfocus s hs]
      exact E.admission.drive_zero _
    have hj : G.J s p = 0 := by
      change E.mind.transform.ψ (rawInput (G.e s) (G.residue s) (G.W s) (G.x s) p) = 0
      apply E.mind.transform.zero_of_nonpos
      simpa only [rawInput,he,zero_add] using hsupport s hs
    change max (G.J s p / pool E.mind.activity.σ (G.J s) - E.mind.activity.g) 0 = 0
    rw [hj,zero_div,zero_sub,max_eq_right (by linarith [E.mind.activity.g_pos])]
  have hb := activity_envelope_own E ω H p (lo := 0) (hi := 0) (b := 0) le_rfl
    (fun s hs ↦ by rw [htarget s hs]; exact ⟨le_rfl,le_rfl⟩)
    (fun s hs ↦ by rw [hnoise s hs]; simp)
  intro t ht
  have h := hb t ht
  rw [hstart] at h
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at h
  exact le_antisymm h.2 h.1

/-- CA5's separately named zero-innovation constant-target comparison is
exact. Both upward and downward crossing times retain their direction
conditions and the finite horizon; this is not a noisy waiting-time claim. -/
theorem constant_target_exact (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (p : Fin N) (target bar : ℝ)
    (h_target : ∀ s ∈ Icc (0 : ℝ) H, (E.supportHistory ω).target p s = target)
    (h_noise : ∀ s : ℝ≥0, s ≤ H →
      (E.supportHistory ω).driver s (.inr (.inl p)) = 0) :
    (∀ t ∈ Icc (0 : ℝ) H, (E.supportHistory ω).x t p =
      referenceActivity E.mind.activity.ν target ((E.supportHistory ω).x 0 p) t) ∧
    ((E.supportHistory ω).x 0 p < bar → bar < target →
      ∀ t ∈ Icc (0 : ℝ) H,
        bar ≤ (E.supportHistory ω).x t p ↔
          passageTime E.mind.activity.ν target ((E.supportHistory ω).x 0 p) bar ≤ t) ∧
    (target < bar → bar < (E.supportHistory ω).x 0 p →
      ∀ t ∈ Icc (0 : ℝ) H,
        (E.supportHistory ω).x t p ≤ bar ↔
          Real.log (((E.supportHistory ω).x 0 p-target)/(bar-target)) /
            E.mind.activity.ν ≤ t) := by
  have hb := activity_envelope_own E ω H p (lo := target) (hi := target) (b := 0)
    le_rfl (fun s hs ↦ by rw [h_target s hs]; exact ⟨le_rfl,le_rfl⟩)
    (fun s hs ↦ by rw [h_noise s hs]; simp)
  simp only [mul_zero,sub_zero,add_zero] at hb
  have he : ∀ t ∈ Icc (0 : ℝ) H, (E.supportHistory ω).x t p =
      referenceActivity E.mind.activity.ν target ((E.supportHistory ω).x 0 p) t := by
    intro t ht
    have hh := le_antisymm (hb t ht).2 (hb t ht).1
    simpa [referenceActivity] using hh
  refine ⟨he,fun hs ht t htm ↦ ?_,fun ht hs t htm ↦ ?_⟩
  · rw [he t htm]
    exact qualification_iff E.mind.activity.ν_pos hs ht
  · rw [he t htm]
    change target + (((E.supportHistory ω).x 0 p)-target) *
      Real.exp (-E.mind.activity.ν*t) ≤ bar ↔ _
    have h := exponential_deadline_le (A := (E.supportHistory ω).x 0 p-target)
      (B := bar-target) (ν := E.mind.activity.ν) (t := t)
      (by linarith) (by linarith) E.mind.activity.ν_pos
    constructor
    · intro hh
      exact h.mp (by linarith)
    · intro hh
      have hh' := h.mpr hh
      linarith

/-- Under the entry's invariant-occupation moments and zero-mean native
innovation, the complete II bracket has zero expectation. The hypotheses
are the stationary regime, not an assumed balance or an existence claim. -/
theorem stationary_relation_balance (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (ht : 0 < t) (i j : Fin N)
    (h0 : Integrable (fun ω ↦ (E.supportHistory ω).state 0 (.inl (i, j))) E.ground.μ)
    (hdrift : Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
      ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
      ((E.supportHistory p.1).state p.2) (.inl (i, j)))
      (E.ground.μ.prod (volume.restrict (Ioc 0 t))))
    (hmean : Judgment.OwnInnovationMeanZero E t (.inl (i, j)))
    (hstationary : IdentDistrib (fun ω ↦ (E.supportHistory ω).state t (.inl (i, j)))
      (fun ω ↦ (E.supportHistory ω).state 0 (.inl (i, j))) E.ground.μ E.ground.μ)
    (hstationaryDrift : ∀ s ∈ Ioc (0 : ℝ) t, IdentDistrib
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i, j)))
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inl (i, j)))
      E.ground.μ E.ground.μ) :
    (∫ ω, currentGain (E.supportHistory ω).data ((E.supportHistory ω).input 0)
      ((E.supportHistory ω).state 0) *
      structuralBracket (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) i j ∂E.ground.μ) = 0 := by
  have := E.ground.probability
  have h := Judgment.stationary_drift_balance_own E t ht (.inl (i, j)) h0 hdrift
    (integrable_const 0) hmean hstationary hstationaryDrift
  simpa only [relation_drift_eq,integral_zero,zero_div,add_zero] using h

/-- The same invariant-occupation step for every III value coordinate.
The mean-zero innovation is explicitly part of this clause's regime. -/
theorem stationary_value_balance (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (ht : 0 < t) (i : Fin N) (b : Fin n) (a : T)
    (h0 : Integrable (fun ω ↦ (E.supportHistory ω).state 0
      (.inr (.inr (.inl (i, b, a))))) E.ground.μ)
    (hdrift : Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
      ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
      ((E.supportHistory p.1).state p.2) (.inr (.inr (.inl (i, b, a)))))
      (E.ground.μ.prod (volume.restrict (Ioc 0 t))))
    (hmean : Judgment.OwnInnovationMeanZero E t (.inr (.inr (.inl (i, b, a)))))
    (hstationary : IdentDistrib
      (fun ω ↦ (E.supportHistory ω).state t (.inr (.inr (.inl (i, b, a)))))
      (fun ω ↦ (E.supportHistory ω).state 0 (.inr (.inr (.inl (i, b, a))))) E.ground.μ E.ground.μ)
    (hstationaryDrift : ∀ s ∈ Ioc (0 : ℝ) t, IdentDistrib
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s)
        (.inr (.inr (.inl (i, b, a)))))
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0)
        (.inr (.inr (.inl (i, b, a)))))
      E.ground.μ E.ground.μ) :
    (∫ ω, (E.supportHistory ω).data.presence
      (mindTrace ((E.supportHistory ω).state 0) i) * (E.supportHistory ω).data.η b *
      (E.supportHistory ω).data.response (assembledResidual (E.supportHistory ω).data
        ((E.supportHistory ω).input 0) ((E.supportHistory ω).state 0) a) b ∂E.ground.μ) = 0 := by
  have := E.ground.probability
  have h := Judgment.stationary_drift_balance_own E t ht (.inr (.inr (.inl (i, b, a)))) h0 hdrift
    (integrable_const 0) hmean hstationary hstationaryDrift
  simpa only [valueDrift_eq,integral_zero,zero_div,add_zero] using h
end
end MindFormal.Capture
