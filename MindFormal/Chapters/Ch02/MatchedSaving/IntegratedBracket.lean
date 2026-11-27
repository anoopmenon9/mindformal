import MindFormal.Chapters.Ch02.MatchedSaving.ScalarBracket
import MindFormal.Run.OwnConditionalExcursion
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.MatchedSaving
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Sum correlated native loadings before squaring, and integrate only
until the actual stop. No pointwise loading cap replaces this quantity. -/
def stoppedEnergy (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (σ : Ω → WithTop ℝ≥0)
    (H : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  sqIntegral H (fun z j ↦ if (z.1 : WithTop ℝ≥0) ≤ σ z.2 then
    ∑ c, a c * E.ownLoading z.2 z.1 c j else 0) ω

/-- F1.12 applied to the original native predictable integrands. Artificial
level exits disappear by nonexplosion. The physical stop and integrated
stopped bracket remain explicit, including zero bracket. -/
theorem own_stopped_bracket_tail (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime E.ground.filtration σ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    {b Q : ℝ} (hb : 0 < b) (hQ : 0 ≤ Q) :
    E.ground.μ.real {ω | (∃ t ≤ H,
      b ≤ |stoppedProcess (E.linearNoise a) σ t ω|) ∧
      stoppedEnergy E a σ H ω ≤ ENNReal.ofReal Q} ≤ scalarBracketPrice b Q := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  apply E.probability_le_of_levels
  intro k
  let f := E.levelLinearRow a k
  let g := fun j ↦ restrictPred (stopSet σ) (measurableSet_stopSet hσ) (f j)
  let bad : Set Ω := {ω | (∃ t ≤ H,
      b ≤ |itoVecCont E.ground.brownian E.horizon g t ω|) ∧
      sqIntegral H (fun z j ↦ g j z) ω ≤ ENNReal.ofReal Q}
  have hsub : {ω | (∃ t ≤ H, b ≤ |stoppedProcess (E.linearNoise a) σ t ω|) ∧
      stoppedEnergy E a σ H ω ≤ ENNReal.ofReal Q} ≤ᵐ[E.ground.μ]
      bad ∪ {ω | (E.bridge.level k).ownExit ω < E.horizon} := by
    filter_upwards [E.levelLinear_ident a k,
      itoVecCont_stopSet hB E.horizon f hσ,
      ae_restrictPred_time f (measurableSet_stopSet hσ)] with ω hid hstop hcut hmem
    by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω
    · obtain ⟨hi,hl⟩ := hid hk
      left
      refine ⟨?_,?_⟩
      · obtain ⟨t,ht,hat⟩ := hmem.1
        refine ⟨t,ht,?_⟩
        rw [hstop t,stoppedProcess_congr_path (fun s ↦ (hi s).symm) σ t]
        exact hat
      · apply le_trans (le_of_eq ?_) hmem.2
        unfold stoppedEnergy sqIntegral
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hl,
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hcut] with s hs hc
        apply Finset.sum_congr rfl
        intro j _
        change ‖restrictPred (stopSet σ) (measurableSet_stopSet hσ) (f j) (s,ω)‖ₑ^2 = _
        rw [hc j]
        by_cases h : (s : WithTop ℝ≥0) ≤ σ ω
        · rw [Set.indicator_of_mem (show (s,ω) ∈ stopSet σ from h),ite_eq_left h]
          exact congrArg (fun z : ℝ ↦ ‖z‖ₑ^2) (hs j)
        · rw [Set.indicator_of_notMem (show (s,ω) ∉ stopSet σ from h),ite_eq_right h]
    · exact Or.inr (not_le.mp hk)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (scalar_bracket_tail hB hH g hb hQ) le_rfl


/-- M8: taking the earlier physical/noise stop can only reduce the
integrated energy. Correlated native rows are still summed before squaring. -/
theorem stoppedEnergy_mono (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ)
    {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω) (H : ℝ≥0) (ω : Ω) :
    stoppedEnergy E a σ H ω ≤ stoppedEnergy E a τ H ω := by
  unfold stoppedEnergy sqIntegral
  apply lintegral_mono
  intro s
  apply Finset.sum_le_sum
  intro j _
  change ‖(if (s : WithTop ℝ≥0) ≤ σ ω then ∑ c, a c * E.ownLoading ω s c j else 0)‖ₑ^2 ≤
    ‖(if (s : WithTop ℝ≥0) ≤ τ ω then ∑ c, a c * E.ownLoading ω s c j else 0)‖ₑ^2
  by_cases hs : (s : WithTop ℝ≥0) ≤ σ ω
  · rw [ite_eq_left hs,ite_eq_left (hs.trans (hστ ω))]
  · rw [ite_eq_right hs]
    simp
end
end MindFormal.MatchedSaving
