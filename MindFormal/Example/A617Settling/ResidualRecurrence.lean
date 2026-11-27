import MindFormal.Example.A617Settling.ResidualNative
import MindFormal.Run.A617Settling.EvolutionRising
import MindFormal.Run.A617Settling.ScheduleRecurrence
import MindFormal.Tools.A617Settling.TubeRecurrence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Arbitrarily late native IV/V events from every full residual preparation. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem high_activity_qualified (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (ω : Ω) (c : Bool) (t : ℝ)
    (hx : 4 < activity ((native ε hε G complete s a ω).state t)) :
    0 ≤ (A595Continuing.groupProgram .settling ε hε G complete 0).guard (a,c)
      ((native ε hε G complete s a ω).realPath t) 0 := by
  have h1 := Real.neg_one_lt_tanh
    (value ((native ε hε G complete s a ω).state t) 0)
  have h2 := Real.neg_one_lt_tanh
    (value ((native ε hε G complete s a ω).state t) 1)
  have h3 := Real.tanh_lt_one
    (value ((native ε hε G complete s a ω).state t) 1)
  cases c
  · change 0 ≤ activity ((native ε hε G complete s a ω).state t) +
        (Real.tanh (value ((native ε hε G complete s a ω).state t) 0) -
          Real.tanh (value ((native ε hε G complete s a ω).state t) 1)) / 10 - 3
    linarith only [hx, h1, h3]
  · change 0 ≤ min (activity ((native ε hε G complete s a ω).state t) - 0)
      (activity ((native ε hε G complete s a ω).state t) +
        (Real.tanh (value ((native ε hε G complete s a ω).state t) 0) +
          Real.tanh (value ((native ε hε G complete s a ω).state t) 1)) / 10 - 1)
    exact le_min (by linarith only [hx]) (by linarith only [hx, h1, h2])

theorem ae_frequently_high_activity (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ᵐ ω ∂G.μ, ∃ᶠ n in atTop,
      4 < activity ((native ε hε G complete s a ω).state (blockStart n + 4)) := by
  let j : A × UnconfinedLearning.Coord := (a, .inr (.inl 0))
  filter_upwards [ae_frequently_blockTube (G.isBrownian j)
      (fun t ↦ ((G.adapted j t).mono (G.filtration.le t)).measurable)
      (show (0 : ℝ) < ε / 4 by positivity),
    (G.isBrownian j).cont, native_activity_innovation ε hε G complete s a]
    with ω hf hc hi
  apply hf.mono
  intro n hn
  have hcont : Continuous (fun t ↦ G.brownian j (blockStart n + t) ω -
      G.brownian j (blockStart n) ω) :=
    (hc.comp (continuous_const.add continuous_id)).sub continuous_const
  have hw := blockTubeSet_continuous hcont hn
  have hbound := Evolution.native_rising_lower (native ε hε G complete s a ω) 0 rfl
    (blockStart n).coe_nonneg (by norm_num : (0 : ℝ) ≤ 16) (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ht ↦ ?_) (t := 4) (by norm_num)
  · have he : Real.exp (-(4 : ℝ)) ≤ (1 / 2 : ℝ) := by
      calc
        Real.exp (-(4 : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ 1 / 2 := by
          rw [Real.exp_neg]
          simpa only [one_div] using
            one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le
    change 16 * (1 - Real.exp (-(4 : ℝ))) - 2 * 1 ≤
      activity ((native ε hε G complete s a ω).state (blockStart n + 4)) at hbound
    linarith only [he, hbound]
  · rw [hi, hi]
    have h := hw t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2)
    rw [Real.toNNReal_add (blockStart n).coe_nonneg ht.1, Real.toNNReal_coe]
    rw [Real.coe_toNNReal t ht.1] at h
    have he : ε * (G.brownian j (blockStart n + t.toNNReal) ω -
        G.brownian j (blockStart n) ω) - 16 * t =
      4 * ((ε / 4) * (G.brownian j (blockStart n + t.toNNReal) ω -
        G.brownian j (blockStart n) ω) - 4 * t) := by ring
    rw [← mul_sub, he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [h]

theorem ae_native_recurrence (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ᵐ ω ∂G.μ, ∀ (c : Bool) (deadline : ℝ),
      ∃ (H : ℝ≥0) (j : ℕ) (t : ℝ) (i : Fin 1),
      deadline ≤ t ∧
        (((residualSegment ε hε G complete H s (residualSources G ω)).observe
          (residualSegment ε hε G complete H s (residualSources G ω)).path (a,c)).search j).event =
            some (t,i) := by
  filter_upwards [ae_frequently_high_activity ε hε G complete s a] with ω hω c deadline
  let d : ℝ := max (max deadline 0) ((s.1 a).2.2 c : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge (d + 2)
  obtain ⟨n, hx, hn⟩ := (hω.and_eventually (eventually_ge_atTop N)).exists
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  let H : ℝ≥0 := blockStart n + 4
  let D := residualSegment ε hε G complete H s (residualSources G ω)
  let S := D.observe D.path (a,c)
  have hp : (A595Continuing.groupProgram .settling ε hε G complete H).pause (a,c) ≤ 2 := by
    cases c
    · change (2 : ℝ) ≤ 2
      norm_num
    · change (1 : ℝ) ≤ 2
      norm_num
  have ht : d + (A595Continuing.groupProgram .settling ε hε G complete H).pause (a,c) ≤ H := by
    have hnum : d + 2 ≤ (H : ℝ) := by
      change d + 2 ≤ 4 * (n : ℝ) + 4
      linarith only [hN, hn', show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    linarith only [hp, hnum]
  have hd0 : 0 ≤ d := (le_max_right deadline 0).trans (le_max_left _ _)
  have henter : ((s.1 a).2.2 c : ℝ) ≤ H := by
    have hd := le_max_right (max deadline 0) ((s.1 a).2.2 c : ℝ)
    have hp0 := S.positive_pause
    change 0 < (A595Continuing.groupProgram .settling ε hε G complete H).pause (a,c) at hp0
    linarith only [hd, ht, hp0]
  have hq : 0 ≤ residualGuard (D.releaseRemaining (a,c))
      (fun t ↦ (D.equations.member a).guard c
        ((D.path a).IccExtend D.equations.horizon_nonneg t)) H 0 := by
    apply (residualGuard_qualifies _ _ _ _).mpr
    refine ⟨henter, ?_⟩
    have he := residual_path_eq ε hε G complete s (residualSources G ω) a H H le_rfl
    have hv : (D.path a).IccExtend D.equations.horizon_nonneg (H : ℝ) =
        (native ε hε G complete s a ω).realPath H := by
      change Set.IccExtend D.equations.horizon_nonneg (D.path a) (H : ℝ) = _
      rw [Set.IccExtend_of_mem D.equations.horizon_nonneg (D.path a)
        (show (H : ℝ) ∈ Set.Icc 0 (H : ℝ) from ⟨H.coe_nonneg, le_rfl⟩)]
      simpa only [native, residualEvolution, Evolution.realPath, ContinuousMap.coe_mk,
        Real.toNNReal_coe] using he.symm
    rw [hv]
    exact high_activity_qualified ε hε G complete s a ω c H hx
  obtain ⟨j, t, i, hdt, he⟩ := schedule_qualified_after S d H hd0 ht le_rfl 0 hq
  exact ⟨H, j, t, i, ((le_max_left deadline 0).trans (le_max_left _ _)).trans hdt, he⟩

end
end MindFormal.A617Settling.Residual
