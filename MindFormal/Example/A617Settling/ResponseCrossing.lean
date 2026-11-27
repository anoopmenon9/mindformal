import MindFormal.Example.A617Settling.ResidualCuts
import MindFormal.Run.A617Settling.FiniteDriftBounds
import MindFormal.Tools.A617Settling.ReflectedCrossing
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! One original full-measure cone set controls every prescribed-record
response at all actual native cuts. There is no intersection over the
uncountable collection of alternate records. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Nonempty A] in
theorem segment_driver (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A)
    (a : A) (t : HorizonTime (H : ℝ)) (j : UnconfinedLearning.Coord) :
    ((residualSegment ε hε G complete H s w).equations.member a).driver t j =
      residualDriver ε w a ⟨t,t.property.1⟩ j := rfl

set_option maxHeartbeats 800000 in
-- The original residual constructor and its full coefficient equation are specialized here.
theorem response_crossing_at_native_cut (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) :
    ∀ᵐ ω ∂G.μ, ∀ (c : A × Bool) (H j : ℕ),
      let D := residualSegment ε hε G complete H s (residualSources G ω)
      let τ := nativeCut ε hε G complete s c H j ω
      ∀ h : FiniteClocks.Histories (A × Bool) (fun _ ↦ 1), ∀ hτ : τ < H,
        ∀ δ : ℝ≥0, 0 < δ → ∃ t : HorizonTime (H : ℝ),
          (τ : ℝ) < t ∧ (t : ℝ) < τ+δ ∧
          score c.2 (activity (D.memberResponse h c.1 ⟨τ,τ.coe_nonneg,hτ.le⟩))
            (value (D.memberResponse h c.1 ⟨τ,τ.coe_nonneg,hτ.le⟩) 0)
            (value (D.memberResponse h c.1 ⟨τ,τ.coe_nonneg,hτ.le⟩) 1) <
          score c.2 (activity (D.memberResponse h c.1 t))
            (value (D.memberResponse h c.1 t) 0) (value (D.memberResponse h c.1 t) 1) := by
  have hin : ∀ᵐ ω ∂G.μ, ∀ a,
      (∀ t, (native ε hε G complete s a ω).driver t (.inr (.inl 0)) =
        ε * G.brownian (a,.inr (.inl 0)) t ω) ∧
      (∀ t, (native ε hε G complete s a ω).driver t (.inr (.inr (.inl (0,0,())))) =
        ε * G.brownian (a,.inr (.inr (.inl (0,0,())))) t ω) ∧
      (∀ t, (native ε hε G complete s a ω).driver t (.inr (.inr (.inl (0,1,())))) =
        ε * G.brownian (a,.inr (.inr (.inl (0,1,())))) t ω) := by
    apply ae_all_iff.mpr
    intro a
    filter_upwards [native_activity_innovation ε hε G complete s a,
      native_value_innovation ε hε G complete s a 0,
      native_value_innovation ε hε G complete s a 1] with ω hx hv hw
    exact ⟨hx,hv,hw⟩
  filter_upwards [nativeCut_cones ε hε G complete s,hin] with ω hc hin c H j D τ h hτ δ hδ
  let x := D.memberResponse h c.1
  let d := (D.equations.member c.1).data
  have hx := residual_group_response_spec D h c.1
  have hu (t : HorizonTime (H : ℝ)) : ‖D.input h c.1 t‖ ≤ (5/2 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5/2)).mpr
    intro i
    change ‖A595Continuing.received _ c.1‖ ≤ _
    rw [Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans
      (A595Continuing.received_bounds _ c.1).1)]
    exact (A595Continuing.received_bounds _ c.1).2
  have hun (t : HorizonTime (H : ℝ)) : 0 ≤ D.input h c.1 t := by
    intro i
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (A595Continuing.received_bounds _ c.1).1
  obtain ⟨K,_,hb⟩ := physical_fixed_drift_bound d (D.equations.member c.1).regular
    D.equations.horizon_nonneg (by norm_num : (0 : ℝ) ≤ 5/2)
    (D.input h c.1) (D.pulse h c.1) (D.equations.member c.1).start.val
    (D.equations.member c.1).driver x hx hu hun
    (fun t i ↦ residualPulse_binary _ _ _ t i)
  obtain ⟨hf,hfsol⟩ := hx.2.2
  let B : UnconfinedLearning.Coord → ℝ≥0 → ℝ :=
    fun i t ↦ (native ε hε G complete s c.1 ω).driver t i / ε
  have hw (t : HorizonTime (H : ℝ)) (i : UnconfinedLearning.Coord) :
      (D.equations.member c.1).driver t i = ε * B i ⟨t,t.property.1⟩ := by
    rw [segment_driver]
    change _ = ε * (_ / ε)
    field_simp [hε.ne']
    rfl
  have hB : ∀ L : ℝ, ∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      L*(t : ℝ) < ε*(B (.inr (.inl 0)) (τ+t)-B (.inr (.inl 0)) τ-
        (1/10 : ℝ)*(|B (.inr (.inr (.inl (0,0,())))) (τ+t)-
          B (.inr (.inr (.inl (0,0,())))) τ|+
          |B (.inr (.inr (.inl (0,1,())))) (τ+t)-
          B (.inr (.inr (.inl (0,1,())))) τ|)) := by
    intro L δ hδ
    simpa only [B,(hin c.1).1,(hin c.1).2.1,(hin c.1).2.2,
      mul_div_cancel_left₀ _ hε.ne'] using hc c H j L δ hδ
  obtain ⟨t,ht0,htδ,hscore⟩ := reflectedForcing_score_crossing mindFloor _ hf
    (D.equations.member c.1).start.val (D.equations.member c.1).driver x hfsol
    (.inr (.inl 0)) (.inr (.inr (.inl (0,0,())))) (.inr (.inr (.inl (0,1,()))))
    rfl rfl hε (fun t ↦ by
      change ‖assembledDrift d (D.input h c.1 t) (D.pulse h c.1 t)
        (x.IccExtend D.equations.horizon_nonneg t)‖ ≤ K
      rw [show x.IccExtend D.equations.horizon_nonneg t = x t from
        Set.IccExtend_val D.equations.horizon_nonneg x t]
      exact hb t) B hw τ hτ hB δ hδ
  exact ⟨t,ht0,htδ,hscore c.2⟩

end
end MindFormal.A617Settling.Residual
