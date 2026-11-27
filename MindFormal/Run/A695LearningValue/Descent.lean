import MindFormal.Run.A641Awareness.ObservableMoments
import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Tools.A695LearningValue.Descent
import MindFormal.Tools.GroupsWorld.TimeVariation
import MindFormal.Tools.GroupsWorld.ElementaryVariation

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A595Trade
open CountableScopeRepair CountableScopeRepair.CompleteProjection A641Awareness
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} (S : ObservableWindow E a)
  (F : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (hF : ContDiff ℝ 2 F)

/-- The gradient is applied to each original shared Brownian loading,
then summed; no independent structural-coordinate noises are introduced. -/
def descentRow : OriginalRow ℱ μ S.horizon J :=
  ∑ c, rowWeight S.horizon (stateGradientProcess F S.state c)
    (stateGradient_predictable hF
      (stateLocalization_predictable (windowState_adapted E S.window a)
        (windowState_continuous E S.window a) S.radius) c)
    (S.gradient F hF c) (S.rows c)

theorem descent_innovation :
    ∀ᵐ ω ∂μ, S.innovation F hF ω = rowCont hB S.horizon (descentRow S F hF) S.horizon ω := by
  have h := rowCont_finsetSum hB S.horizon Finset.univ
    (fun c ↦ rowWeight S.horizon (stateGradientProcess F S.state c)
      (stateGradient_predictable hF
        (stateLocalization_predictable (windowState_adapted E S.window a)
          (windowState_continuous E S.window a) S.radius) c)
      (S.gradient F hF c) (S.rows c))
  exact h.mono fun _ hω ↦ (hω S.horizon).symm

/-- A read of links alone has zero derivative in every other coordinate.
This condition restricts the observable, not the native dynamics. -/
def StructuralRead : Prop := ∀ z,
  (∀ i, stateFirst F z (.inr (.inl i)) = 0) ∧
  (∀ i b v, stateFirst F z (.inr (.inr (.inl (i, b, v)))) = 0) ∧
  (∀ i l, stateFirst F z (.inr (.inr (.inr (i, l)))) = 0)

def linkDissipation
    (b : MindState (Fin (N a)) (n a) (V a) (Λ a) → Fin (N a) × Fin (N a) → ℝ)
    (z : MindState (Fin (N a)) (n a) (V a) (Λ a)) : ℝ :=
  -(∑ i, ∑ j, stateFirst F z (.inl (i, j)) * b z (i, j))

def linkMismatch
    (b : MindState (Fin (N a)) (n a) (V a) (Λ a) → Fin (N a) × Fin (N a) → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, stateFirst F (E.observed.path a t ω) (.inl (i, j)) *
    (writer E a t ω (.inl (i, j)) - b (E.observed.path a t ω) (i, j))

private theorem localIntegral_zero_integrand (H : ℝ≥0) (K : ℝ≥0 → ℝ) :
    StieltjesParts.localIntegral H K (fun _ ↦ 0) = 0 := by
  simp [StieltjesParts.localIntegral, StieltjesParts.integral]

/-- On the printed no-exit event the localization changes no state. -/
theorem descent_state_eq (ω : Ω)
    (h0 : ‖windowState E S.window a 0 ω‖ ≤ S.radius)
    (hs : (S.horizon : WithTop ℝ≥0) ≤ exitTime (windowState E S.window a) S.radius ω)
    (hw : S.horizon ≤ S.window.time ω) {t : ℝ≥0} (ht : t ≤ S.horizon) :
    S.state t ω = E.observed.path a t ω := by
  change stateLocalization (windowState E S.window a) S.radius t ω = _
  rw [stateLocalization, indicator_of_mem (show ω ∈ stateInitialBall (windowState E S.window a) S.radius from h0),
    stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht).trans hs)]
  simp only [windowState, min_eq_left ht, min_eq_left (ht.trans hw)]

include hF in
/-- The complete finite-variation term of a structural read is its actual
II writer integral. The physical activity floor remains in the process;
its coefficient is zero in a read depending only on links. -/
theorem descent_structural_drift (floor : A674GeneralNoise.FloorOnly E)
    (hstruct : StructuralRead F) :
    ∀ᵐ ω ∂μ, ∀ (_ : ‖windowState E S.window a 0 ω‖ ≤ S.radius)
      (_ : (S.horizon : WithTop ℝ≥0) ≤ exitTime (windowState E S.window a) S.radius ω)
      (_ : S.horizon ≤ S.window.time ω),
      S.drift F ω = ∫ t in Ioc 0 S.horizon,
        ∑ i, ∑ j, stateFirst F (E.observed.path a t ω) (.inl (i, j)) *
          writer E a t ω (.inl (i, j)) ∂timeMeasure := by
  filter_upwards [ae_integrableOn_section ((S.window.drift_square a).integrable one_le_two), continuousPatch_ae (window_drift_continuous E S.window a),
    A674GeneralNoise.floor_only_push E floor, S.window.drift_native] with ω hi hp hpush hn
    h0 hs hw
  have state : ∀ {t : ℝ≥0}, t ≤ S.horizon → S.state t ω = E.observed.path a t ω := by
    intro t ht
    exact descent_state_eq S ω h0 hs hw ht
  have hfv (i j : Fin (N a)) : EqOn
      (fun t ↦ S.finiteVariation (.inl (i, j)) t ω)
      (timePrimitive S.horizon (fun t ↦ S.window.drift a (t, ω) (.inl (i, j))))
      (Icc 0 S.horizon) := by
    intro t ht
    change localizedFiniteVariation (windowState E S.window a) S.radius
      (windowFV E S.window a) (.inl (i, j)) t ω = _
    rw [localizedFiniteVariation, indicator_of_mem (show ω ∈ stateInitialBall (windowState E S.window a) S.radius from h0),
      stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht.2).trans hs)]
    change continuousPatch (driftPath (S.window.drift a) S.horizon) t ω (.inl (i, j)) + _ = _
    rw [hp t, (hpush a _).1 i j, add_zero]
    exact ((ContinuousLinearMap.proj (.inl (i, j) : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
      MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integral_comp_comm
        (hi.mono_set (Ioc_subset_Ioc_right (min_le_right t S.horizon)))).symm
  have hgc (c) : Continuous (fun t ↦ stateFirst F (S.state t ω) c) :=
    (stateFirst_continuous hF c).comp
      (stateLocalization_continuous (windowState_continuous E S.window a) S.radius ω)
  have hg (c) := (hgc c).continuousOn (s := Icc 0 S.horizon)
  have hgrad (i j : Fin (N a)) : IntegrableOn
      (fun t ↦ stateFirst F (S.state t ω) (.inl (i, j)) *
        S.window.drift a (t, ω) (.inl (i, j))) (Ioc 0 S.horizon) timeMeasure := by
    exact ((ContinuousLinearMap.proj (.inl (i, j) : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
      MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integrable_comp hi).bdd_mul
      (hgc (.inl (i, j))).measurable.aestronglyMeasurable (by
        filter_upwards with t
        simpa only [Real.norm_eq_abs] using S.gradient F hF (.inl (i, j)) t ω)
  have hsum : S.drift F ω = ∑ i, ∑ j, ∫ t in Ioc 0 S.horizon,
      stateFirst F (S.state t ω) (.inl (i, j)) *
        S.window.drift a (t, ω) (.inl (i, j)) ∂timeMeasure := by
    simp only [ObservableWindow.drift, finiteStieltjes, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    have hz : ∀ c, (∀ t, stateFirst F (S.state t ω) c = 0) →
        StieltjesParts.localIntegral S.horizon (fun t ↦ S.finiteVariation c t ω)
          (fun t ↦ stateFirst F (S.state t ω) c) = 0 := by
      intro c hc
      simp_rw [hc]
      exact localIntegral_zero_integrand _ _
    simp only [hz _ (fun t ↦ (hstruct (S.state t ω)).1 _),
      hz _ (fun t ↦ (hstruct (S.state t ω)).2.1 _ _ _),
      hz _ (fun t ↦ (hstruct (S.state t ω)).2.2 _ _),
      Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [StieltjesParts.localIntegral_congr S.horizon _ (hfv i j)]
    exact localIntegral_timePrimitive S.horizon
      (fun t ↦ S.window.drift a (t, ω) (.inl (i, j)))
      (fun t ↦ stateFirst F (S.state t ω) (.inl (i, j)))
      ((ContinuousLinearMap.proj (.inl (i, j) : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
        MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integrable_comp hi) (hg _)
  rw [hsum]
  simp_rw [← integral_finsetSum Finset.univ (fun j _ ↦ hgrad _ j)]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum _ (fun j _ ↦ hgrad i j))]
  refine integral_congr_ae ?_
  filter_upwards [hn, ae_restrict_mem measurableSet_Ioc] with t ht htH
  rw [state htH.2]
  simp only [ite_eq_left (htH.2.trans hw)] at ht
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun (ht a) (.inl (i, j))]
  rfl


/-- RC6.7 from its primitive localization, signed mismatch/covariance and
quadratic-variation budgets on the given native experiment. -/
theorem native_descent_probability [Finite J]
    (floor : A674GeneralNoise.FloorOnly E) (hstruct : StructuralRead F)
    (hnull : ∀ U : Set Ω, μ U = 0 → MeasurableSet[ℱ 0] U)
    (b : MindState (Fin (N a)) (n a) (V a) (Λ a) → Fin (N a) × Fin (N a) → ℝ)
    (good : Set Ω) {Jd Δ Q εbox ε : ℝ} (hQ : 0 ≤ Q) (he : ε ∈ Ioo (0 : ℝ) 1)
    (box : μ.real goodᶜ ≤ εbox)
    (noexit : ∀ ω ∈ good,
      ‖windowState E S.window a 0 ω‖ ≤ S.radius ∧
      (S.horizon : WithTop ℝ≥0) ≤ exitTime (windowState E S.window a) S.radius ω ∧
      S.horizon ≤ S.window.time ω)
    (hint : ∀ ω ∈ good,
      IntegrableOn (fun t ↦ linkDissipation F b (E.observed.path a t ω))
        (Ioc 0 S.horizon) timeMeasure ∧
      IntegrableOn (linkMismatch (E := E) F b · ω) (Ioc 0 S.horizon) timeMeasure)
    (dissipation : ∀ ω ∈ good, Jd ≤ ∫ t in Ioc 0 S.horizon,
      linkDissipation F b (E.observed.path a t ω) ∂timeMeasure)
    (correction : ∀ ω ∈ good,
      (∫ t in Ioc 0 S.horizon, linkMismatch (E := E) F b t ω ∂timeMeasure) + S.qv F ω ≤ Δ)
    (bracket : ∀ᵐ ω ∂μ,
      sourceEnergy S.horizon (descentRow S F hF) ω ≤ ENNReal.ofReal Q)
    (margin : Δ + Real.sqrt (2 * Q * Real.log (1 / ε)) < Jd) :
    1 - εbox - ε ≤ μ.real {ω |
      F (E.observed.path a S.horizon ω) < F (E.observed.path a 0 ω)} := by
  apply descent_probability hB S.horizon (descentRow S F hF)
    (fun ω ↦ F (E.observed.path a 0 ω))
    (fun ω ↦ F (E.observed.path a S.horizon ω))
    (hF.continuous.measurable.comp (((E.observed.adapted a S.horizon).mono
      (ℱ.le S.horizon)).measurable))
    (hF.continuous.measurable.comp (((E.observed.adapted a 0).mono (ℱ.le 0)).measurable))
    good hQ he box bracket _ margin
  filter_upwards [S.ito F hF hnull, descent_innovation S F hF,
    descent_structural_drift S F hF floor hstruct] with ω hi hn hd hg
  obtain ⟨h0, hs, hw⟩ := noexit ω hg
  have hstate : ∀ {t : ℝ≥0}, t ≤ S.horizon → S.state t ω = E.observed.path a t ω := by
    intro t ht
    exact descent_state_eq S ω h0 hs hw ht
  have heq : S.drift F ω =
      -(∫ t in Ioc 0 S.horizon, linkDissipation F b (E.observed.path a t ω) ∂timeMeasure) +
      ∫ t in Ioc 0 S.horizon, linkMismatch (E := E) F b t ω ∂timeMeasure := by
    rw [hd h0 hs hw]
    have hadd := integral_add (hint ω hg).1.neg (hint ω hg).2
    simp only [Pi.neg_apply, integral_neg] at hadd
    rw [← hadd]
    apply integral_congr_ae
    exact .of_forall fun t ↦ by
      simp only [linkDissipation, linkMismatch, neg_neg, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  change F (S.state S.horizon ω) - F (S.state 0 ω) = _ at hi
  rw [hstate le_rfl, hstate (t := 0) (show (0 : ℝ≥0) ≤ S.horizon from bot_le), heq, hn] at hi
  have hj := dissipation ω hg
  have hc := correction ω hg
  linarith

end
end MindFormal.A695LearningValue
