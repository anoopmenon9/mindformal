import MindFormal.Example.A617Settling.ResidualDensity
import MindFormal.Example.A617Settling.GainFormula
import MindFormal.Run.A617Settling.FreeTrace
import MindFormal.Tools.A617Settling.PathGain
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Null native gain levels whenever the actual forecast coefficient is
nonzero. Every possible strict-past received bit pattern is retained. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem native_gainPair_ne (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A)
    (H : ℝ≥0) (hH : H ≠ 0) (u bar : ℝ) :
    ∀ᵐ ω ∂G.μ,
      presenceRate ((native ε hε G complete s a ω).state H) -
        presence ((native ε hε G complete s a ω).state H) ≠ 0 →
      gainPair u
        (presenceRate ((native ε hε G complete s a ω).state H) -
          presence ((native ε hε G complete s a ω).state H))
        (value ((native ε hε G complete s a ω).state H) 0)
        (value ((native ε hε G complete s a ω).state H) 1) ≠ bar := by
  let : IsProbabilityMeasure G.μ := G.probability
  let F := freeForecast H (activity (s.1 a).1.val) (trace (s.1 a).1.val) ε
  let S := fun W : (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ) ↦
    (F (W (a,.inr (.inl 0))),
      gainPair u (F (W (a,.inr (.inl 0))))
        (value (s.1 a).1.val 0 + ε * W (a,.inr (.inr (.inl (0,0,())))) ⟨H,bot_le,le_rfl⟩)
        (value (s.1 a).1.val 1 + ε * W (a,.inr (.inr (.inl (0,1,())))) ⟨H,bot_le,le_rfl⟩))
  have hS : Measurable S := by
    have hF : Measurable (fun W :
        (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ) ↦ F (W (a,.inr (.inl 0)))) :=
      (freeForecast_measurable H (activity (s.1 a).1.val)
        (trace (s.1 a).1.val) ε).comp (measurable_pi_apply _)
    apply hF.prodMk
    unfold gainPair Saturation.ratio
    have he (b : Fin 2) : Measurable (fun W :
        (A × UnconfinedLearning.Coord) → C(Icc (0 : ℝ≥0) H, ℝ) ↦
        value (s.1 a).1.val b + ε * W (a,.inr (.inr (.inl (0,b,())))) ⟨H,bot_le,le_rfl⟩) :=
      measurable_const.add (measurable_const.mul
        ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)))
    exact measurable_const.add ((((measurable_const.add (hF.mul (he 0))).pow_const 2).div
      (measurable_const.add ((measurable_const.add (hF.mul (he 0))).pow_const 2))).add
        (((measurable_const.add (hF.mul (he 1))).pow_const 2).div
          (measurable_const.add ((measurable_const.add (hF.mul (he 1))).pow_const 2)))
          |>.div_const 4)
  have hn (n : ℕ) : ∀ᵐ ω ∂G.μ,
      (∀ t ≤ H, ‖noiseDrift ε hε G complete s t ω‖ ≤ n) →
      presenceRate ((native ε hε G complete s a ω).state H) -
        presence ((native ε hε G complete s a ω).state H) ≠ 0 →
      gainPair u
        (presenceRate ((native ε hε G complete s a ω).state H) -
          presence ((native ε hε G complete s a ω).state H))
        (value ((native ε hε G complete s a ω).state H) 0)
        (value ((native ε hε G complete s a ω).state H) 1) ≠ bar := by
    obtain ⟨Q, hQ, heq, W, hW, hw⟩ := native_local_change ε hε G complete s H n
    let : IsProbabilityMeasure Q := hQ
    have hs : ∀ᵐ ω ∂G.μ, (S (sourcePaths (groundBrownian G) H ω)).1 ≠ 0 →
        (S (sourcePaths (groundBrownian G) H ω)).2 ≠ bar :=
      source_path_gain_ne (groundBrownian G) H hH
        (a,.inr (.inl 0)) (a,.inr (.inr (.inl (0,0,()))))
        (a,.inr (.inr (.inl (0,1,())))) (by simp) (by simp)
        F (freeForecast_measurable _ _ _ _) u
        (value (s.1 a).1.val 0) (value (s.1 a).1.val 1) ε bar (ne_of_gt hε)
    have hE : MeasurableSet {w | (S w).1 ≠ 0 → (S w).2 ≠ bar} := by
      have hE0 : MeasurableSet {w | (S w).1 = (0 : ℝ)} :=
        measurableSet_eq_fun hS.fst measurable_const
      have hEb : MeasurableSet {w | (S w).2 = bar} :=
        measurableSet_eq_fun hS.snd measurable_const
      convert hE0.union hEb.compl using 1
      ext w
      simp only [mem_union,mem_ofPred_eq,mem_compl_iff,imp_iff_not_or,not_not]
    have hfree : ∀ᵐ ω ∂G.μ, (S (W ω)).1 ≠ 0 → (S (W ω)).2 ≠ bar :=
      (hW.symm.ae_mem_snd hE hs).filter_mono heq.2.ae_le
    filter_upwards [hw,hfree,native_activity_innovation ε hε G complete s a,
      native_value_innovation ε hε G complete s a 0,
      native_value_innovation ε hε G complete s a 1] with ω hw hf hix hiv hiw hb
    let R := native ε hε G complete s a ω
    have hd t := drift_removed ε hε G complete s H n ω (W ω) hw hb a
      (.inr (.inl 0)) (by simp) hix t
    have hx := R.activity_free_endpoint H 0 ε (W ω (a,.inr (.inl 0))) hd
    have hr := R.trace_free_endpoint rfl H ε (W ω (a,.inr (.inl 0))) hd
    rw [← R.state_zero,native_state_zero] at hx hr
    have hfor : presenceRate (R.state H) - presence (R.state H) = F (W ω (a,.inr (.inl 0))) := by
      change presenceRate (R.realPath H).val - presence (R.realPath H).val = _
      rw [forecast_formula (R.realPath H)]
      change (mindActivity (R.state H) 0 - 2 * mindTrace (R.state H) 0 () -
        (mindTrace (R.state H) 0 ())^2) / (1 + mindTrace (R.state H) 0 ())^2 = _
      rw [hx,hr]
      rfl
    have hv (b : Fin 2) (hi : ∀ t, R.driver t (.inr (.inr (.inl (0,b,())))) =
        ε * G.brownian (a,.inr (.inr (.inl (0,b,())))) t ω) :
        value (R.state H) b = value (s.1 a).1.val b +
          ε * W ω (a,.inr (.inr (.inl (0,b,())))) ⟨H,bot_le,le_rfl⟩ := by
      have hh := R.unreflected_equation (.inr (.inr (.inl (0,b,())))) rfl H H.coe_nonneg
      simp only [Real.toNNReal_coe] at hh
      rw [add_assoc,drift_removed ε hε G complete s H n ω (W ω) hw hb a
        (.inr (.inr (.inl (0,b,())))) (by simp) hi ⟨H,bot_le,le_rfl⟩,
          native_state_zero] at hh
      exact hh
    rw [hfor,hv 0 hiv,hv 1 hiw]
    exact hf
  filter_upwards [ae_all_iff.mpr hn] with ω hω
  obtain ⟨n,hb⟩ := noiseDrift_locally_bounded ε hε G complete s ω H
  exact hω n hb

theorem native_input_range (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) :
    ∃ bits : A → Bool, (native ε hε G complete s a ω).input t 0 =
      A595Continuing.received bits a := by
  change ∃ bits : A → Bool,
    residualInput ε hε G complete s (residualSources G ω) a t 0 =
      A595Continuing.received bits a
  unfold residualInput
  rw [ResidualGroupData.input,physical_group_input,max_eq_left t.coe_nonneg]
  exact ⟨_,rfl⟩

theorem native_gain_ne (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (H : ℝ≥0) (hH : H ≠ 0) (bar : ℝ) :
    ∀ᵐ ω ∂G.μ,
      presenceRate ((native ε hε G complete s a ω).state H) -
        presence ((native ε hε G complete s a ω).state H) ≠ 0 →
      gainAt ε ((native ε hε G complete s a ω).input H)
        ((native ε hε G complete s a ω).state H) ≠ bar := by
  filter_upwards [ae_all_iff.mpr fun bits : A → Bool ↦
    native_gainPair_ne ε hε G complete s a H hH (A595Continuing.received bits a) bar]
    with ω hω hf
  let R := native ε hε G complete s a ω
  change gainAt ε (R.input H) (R.realPath H).val ≠ bar
  rw [gainAt_pair ε (R.input H) (R.realPath H)]
  obtain ⟨bits,hbits⟩ := native_input_range ε hε G complete s a H ω
  rw [hbits]
  exact hω bits hf

end
end MindFormal.A617Settling.Residual
