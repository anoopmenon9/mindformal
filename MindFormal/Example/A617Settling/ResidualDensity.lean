import MindFormal.Example.A617Settling.ResidualFree
import MindFormal.Example.A617Settling.ResidualCrossing
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Every positive-time native score has null point levels. Localization
exhausts the original full residual process; no extra noise or state reset
is introduced. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def freeScore (s : A595Continuing.GroupState A) (H : ℝ≥0) (a : A)
    (c : Bool) (ε : ℝ)
    (W : (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ)) : ℝ :=
  score c
    (freeActivityEndpoint H (activity (s.1 a).1.val) ε (W (a,.inr (.inl 0))))
    (value (s.1 a).1.val 0 + ε * W (a,.inr (.inr (.inl (0,0,())))) ⟨H,bot_le,le_rfl⟩)
    (value (s.1 a).1.val 1 + ε * W (a,.inr (.inr (.inl (0,1,())))) ⟨H,bot_le,le_rfl⟩)

omit [Fintype A] [Nonempty A] in
theorem freeScore_measurable (s : A595Continuing.GroupState A) (H : ℝ≥0)
    (a : A) (c : Bool) (ε : ℝ) : Measurable (freeScore s H a c ε) := by
  have hx : Measurable (fun W :
      (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ) ↦
      freeActivityEndpoint H (activity (s.1 a).1.val) ε (W (a,.inr (.inl 0)))) :=
    (freeActivityEndpoint_continuous H (activity (s.1 a).1.val) ε).measurable.comp
      (measurable_pi_apply _)
  have hv (b : Fin 2) : Measurable (fun W :
      (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ) ↦
      value (s.1 a).1.val b + ε * W (a,.inr (.inr (.inl (0,b,())))) ⟨H,bot_le,le_rfl⟩) :=
    measurable_const.add (measurable_const.mul
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)))
  have ht := Saturation.tanh_lipschitz.continuous.measurable
  cases c <;>
    exact hx.add (((ht.comp (hv 0)).add
      (by first | exact (ht.comp (hv 1)).neg | exact ht.comp (hv 1))).div_const 10)

theorem native_score_ne (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (c : Bool)
    (H : ℝ≥0) (hH : H ≠ 0) (bar : ℝ) :
    ∀ᵐ ω ∂G.μ, nativeScore ε hε G complete s a c H ω ≠ bar := by
  let : IsProbabilityMeasure G.μ := G.probability
  have hn (n : ℕ) : ∀ᵐ ω ∂G.μ,
      (∀ t ≤ H, ‖noiseDrift ε hε G complete s t ω‖ ≤ n) →
        nativeScore ε hε G complete s a c H ω ≠ bar := by
    obtain ⟨Q, hQ, heq, W, hW, hw⟩ := native_local_change ε hε G complete s H n
    let : IsProbabilityMeasure Q := hQ
    have hs : ∀ᵐ ω ∂G.μ, freeScore s H a c ε (sourcePaths (groundBrownian G) H ω) ≠ bar :=
      source_path_score_ne (groundBrownian G) H hH
        (a,.inr (.inl 0)) (a,.inr (.inr (.inl (0,0,()))))
        (a,.inr (.inr (.inl (0,1,())))) (by simp) (by simp)
        (freeActivityEndpoint H (activity (s.1 a).1.val) ε)
        (freeActivityEndpoint_continuous _ _ _).measurable c
        (value (s.1 a).1.val 0) (value (s.1 a).1.val 1) ε bar (ne_of_gt hε)
    have hfree : ∀ᵐ ω ∂G.μ, freeScore s H a c ε (W ω) ≠ bar := by
      have hq := hW.symm.ae_mem_snd
        (measurableSet_eq_fun (freeScore_measurable s H a c ε) measurable_const).compl hs
      exact hq.filter_mono heq.2.ae_le
    filter_upwards [hw, hfree, native_activity_innovation ε hε G complete s a,
      native_value_innovation ε hε G complete s a 0,
      native_value_innovation ε hε G complete s a 1] with ω hw hf hix hiv hiw hb
    let R := native ε hε G complete s a ω
    have hx := R.activity_free_endpoint H 0 ε (W ω (a,.inr (.inl 0)))
      (fun t ↦ drift_removed ε hε G complete s H n ω (W ω) hw hb a
        (.inr (.inl 0)) (by simp) hix t)
    rw [← R.state_zero, native_state_zero] at hx
    change activity (R.state H) = freeActivityEndpoint H
      (activity (s.1 a).1.val) ε (W ω (a,.inr (.inl 0))) at hx
    have hv (b : Fin 2) (hi : ∀ t, R.driver t (.inr (.inr (.inl (0,b,())))) =
        ε * G.brownian (a,.inr (.inr (.inl (0,b,())))) t ω) :
        value (R.state H) b = value (s.1 a).1.val b +
          ε * W ω (a,.inr (.inr (.inl (0,b,())))) ⟨H,bot_le,le_rfl⟩ := by
      have hh := R.unreflected_equation (.inr (.inr (.inl (0,b,())))) rfl H H.coe_nonneg
      simp only [Real.toNNReal_coe] at hh
      rw [add_assoc, drift_removed ε hε G complete s H n ω (W ω) hw hb a
        (.inr (.inr (.inl (0,b,())))) (by simp) hi ⟨H,bot_le,le_rfl⟩] at hh
      rw [native_state_zero] at hh
      exact hh
    intro hlevel
    apply hf
    change score c _ _ _ = bar
    rw [← hx, ← hv 0 hiv, ← hv 1 hiw]
    exact hlevel
  filter_upwards [ae_all_iff.mpr hn] with ω hω
  obtain ⟨n, hb⟩ := noiseDrift_locally_bounded ε hε G complete s ω H
  exact hω n hb

end
end MindFormal.A617Settling.Residual
