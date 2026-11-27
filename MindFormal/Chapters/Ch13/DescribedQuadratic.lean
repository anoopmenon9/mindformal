import MindFormal.Run.OwnConditionalExcursion
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The integrated coefficient budget of an arbitrary stopped future row.
This is a numeric integral, rather than another certificate interface. -/
def futureVariation (H h : ℝ≥0) (τ σ : Ω → WithTop ℝ≥0)
    (F : Ω → ℝ≥0 → J → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 H, if τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧
    (s : WithTop ℝ≥0) ≤ σ ω then ∑ j, ‖F ω s j‖ₑ^2 else 0 ∂timeMeasure

/-- Application of L38's existing event-window bound with an arbitrary
integrated variance allowance. Localization identifies the coefficients;
the bracket condition belongs to the priced event and is not a premise. -/
theorem future_variance_bound (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ)
    (hσ : IsStoppingTime E.ground.filtration σ) (h : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {d V : ℝ} (hd : 0 < d) (hV : 0 < V) :
    E.ground.μ.real {ω | ω ∈ A ∧
      (∃ t ≤ E.horizon,
        d ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c) σ)
          (fun ω ↦ τ ω+h) t ω-
          stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c) σ) τ t ω|) ∧
      futureVariation E.horizon h τ σ (fun ω s j ↦ E.ownLoading ω s c j) ω ≤
        ENNReal.ofReal V} ≤ 2*Real.exp (-d^2/(2*V))*E.ground.μ.real A := by
  classical
  have := E.ground.probability
  let a : CoordinateIndex (Fin N) n T Λ → ℝ := Pi.single c 1
  have ha (z : CoordinateIndex (Fin N) n T Λ → ℝ) : ∑ i,a i*z i=z c := by
    rw [Finset.sum_eq_single c]
    · simp [a]
    · intro i _ hi
      simp [a,hi]
    · simp
  have hlin : E.linearNoise a=(fun t ω ↦ E.ownPath t ω c) := by
    funext t ω
    exact ha _
  apply E.probability_le_of_levels
  intro k
  let f := E.levelLinearRow a k
  let g := fun j ↦ restrictPred (stopSet σ) (measurableSet_stopSet hσ) (f j)
  have hb := eventDuration_exp_bound E.bridge.brownian E.completed g hτ h hA hd hV
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hb le_rfl))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [E.levelLinear_ident a k,
    itoVecCont_stopSet E.bridge.brownian E.horizon f hσ,
    ae_eventWindowLoading_time g hτ (isStoppingTime_add_const hτ h) hA,
    ae_restrictPred_time f (measurableSet_stopSet hσ)] with ω hid hstop hw hs hω
  by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω
  · left
    obtain ⟨hi,hl⟩ := hid hk
    rw [hlin] at hi
    have he (t) : itoVecCont E.ground.brownian E.horizon g t ω=
        stoppedProcess (fun t ω ↦ E.ownPath t ω c) σ t ω :=
      (hstop t).trans (stoppedProcess_congr_path (fun t ↦ (hi t).symm) σ t)
    refine ⟨hω.1,?_,?_⟩
    · obtain ⟨t,ht,hd⟩ := hω.2.1
      refine ⟨t,ht,?_⟩
      change d ≤ |stoppedProcess (itoVecCont E.ground.brownian E.horizon g)
        (fun ω ↦ τ ω+h) t ω-stoppedProcess
          (itoVecCont E.ground.brownian E.horizon g) τ t ω|
      rw [stoppedProcess_congr_path he (fun ω ↦ τ ω+h) t,
        stoppedProcess_congr_path he τ t]
      exact hd
    · apply le_trans (b := futureVariation E.horizon h τ σ
        (fun ω s j ↦ E.ownLoading ω s c j) ω) _ hω.2.2
      apply le_of_eq
      unfold sqIntegral futureVariation
      apply lintegral_congr_ae
      filter_upwards [hw,hs,hl] with s hw hs hl
      by_cases ht : τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧
          (s : WithTop ℝ≥0) ≤ σ ω
      · rw [ite_eq_left ht]
        apply Finset.sum_congr rfl
        intro j _
        rw [hw j,ite_eq_left ⟨hω.1,ht.1,ht.2.1⟩,hs j,
          Set.indicator_of_mem (show (s,ω) ∈ stopSet σ from ht.2.2),hl j,ha]
      · rw [ite_eq_right ht]
        apply Finset.sum_eq_zero
        intro j _
        rw [hw j]
        by_cases ht' : ω ∈ A ∧ τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h
        · rw [ite_eq_left ht',hs j,Set.indicator_of_notMem
            (show (s,ω) ∉ stopSet σ from fun hh ↦ ht ⟨ht'.2.1,ht'.2.2,hh⟩)]
          simp
        · rw [ite_eq_right ht']
          simp
  · exact Or.inr (not_le.mp hk)
end
end MindFormal.DescribedChoice
