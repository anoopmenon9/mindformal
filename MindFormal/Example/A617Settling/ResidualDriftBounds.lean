import MindFormal.Example.A617Settling.ResidualDrift
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Each original drift path is bounded on compact time intervals. The
bound is path dependent; no physical state is stopped or truncated. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem nativeDrift_locally_bounded (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (ω : Ω) (H : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ H, ‖nativeDrift ε hε G complete s a t ω‖ ≤ K := by
  let R := native ε hε G complete s a ω
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn
    R.state.continuous.continuousOn (s := Icc (0 : ℝ) H)
  have hd : PhysicalCoefficientRegularity (coefficients ε) :=
    canonicalPresence_regular_of_primitives (coefficients ε)
      (A595Continuing.admission .settling ε hε).regular
      (A595Continuing.admission .settling ε hε).presence_derivative_lipschitz
  have hc := (assembledDrift_localLipschitz (extendMindData (coefficients ε))
    (extendMindData_regular (coefficients ε) hd)).continuous
  let Kset := Metric.closedBall (0 : Fin 1 → ℝ) 3 ×ˢ
    (Metric.closedBall (0 : Fin 1 → ℝ) 1 ×ˢ Metric.closedBall (0 : PhysicalArray) S)
  have hk : IsCompact Kset := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨K, hK⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hu : ‖R.input t‖ ≤ (3 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, Real.norm_eq_abs, abs_of_nonneg (R.input_nonneg t 0)]
    exact (native_input_bounds ε hε G complete s a ω t).2.trans (by norm_num)
  have hq : ‖R.pulse t‖ ≤ (1 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rcases R.pulse_mem t i with hi | hi
    · rw [hi]; norm_num
    · simp only [mem_singleton_iff] at hi
      rw [hi]; norm_num
  have hs : ‖R.state t‖ ≤ S := hS t ⟨t.coe_nonneg, ht⟩
  have he := extendMindData_drift_eq (coefficients ε) (R.input t) (R.pulse t)
    (R.state t) (R.input_nonneg t) (R.pulse_mem t) (by
      intro i l
      change 0 ≤ mindTrace (R.state t) i l
      simpa only [Evolution.state, Evolution.realPath, ContinuousMap.coe_mk,
        Real.toNNReal_coe] using (R.path t).property.2 i l)
  have hm : (R.input t, (R.pulse t, R.state t)) ∈ Kset :=
    ⟨mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hq,
      mem_closedBall_zero_iff.mpr hs⟩
  exact (show ‖assembledDrift (coefficients ε) (R.input t) (R.pulse t) (R.state t)‖ ≤ K by
    rw [← he]
    exact hK (R.input t, (R.pulse t, R.state t)) hm).trans (le_max_left _ _)

end
end MindFormal.A617Settling.Residual
