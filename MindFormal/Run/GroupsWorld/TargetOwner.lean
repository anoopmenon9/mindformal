import MindFormal.Run.GroupsWorld.ConditionalSurvival
set_option linter.style.header false

/-! The finite target-owner bound on the actual histories. Native
execution and no-reversal are consumed as pathwise certificate consequences;
they are proved from the particular transaction's race margins separately. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

def certifiedSurvivor {Ω Y : Type*} (owner : ℕ → Ω → Y)
    (failed : ℕ → Set Ω) (target : Y) (k : ℕ) : Set Ω :=
  {ω | owner k ω ≠ target ∧ ω ∉ failed k}

theorem certifiedSurvivor_step {Ω Y : Type*} {owner : ℕ → Ω → Y}
    {failed : ℕ → Set Ω} {target : Y} {opportunity : Set Ω} {k : ℕ}
    (hm : failed k ⊆ failed (k + 1))
    (hr : ∀ ω, ω ∉ failed (k + 1) → owner k ω = target → owner (k + 1) ω = target)
    (hx : ∀ ω, ω ∉ failed (k + 1) → ω ∈ opportunity → owner (k + 1) ω = target) :
    certifiedSurvivor owner failed target (k + 1) ⊆
      certifiedSurvivor owner failed target k \ opportunity := by
  intro ω hω
  exact ⟨⟨fun ht ↦ hω.1 (hr ω hω.2 ht), fun hf ↦ hω.2 (hm hf)⟩,
    fun ho ↦ hω.1 (hx ω hω.2 ho)⟩

variable {Ω X Q R Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- GW1.14 followed by the deterministic product and one accumulated
failure bill. The opportunity may itself include a first certificate
failure; on a surviving path its execution consequence is required. -/
theorem actual_target_owner_bound
    (owner : ℕ → Ω → Y) (failed : ℕ → Set Ω) (target : Y)
    (enter : ℕ → Ω → X) (code : ℕ → Ω → Q) (decode : ℕ → Q → R)
    (success : ℕ → Set R) (p : ℕ → ℝ)
    (he : ∀ k, Measurable (enter k)) (hc : ∀ k, Measurable (code k))
    (hd : ∀ k, Measurable (decode k)) (hS : ∀ k, MeasurableSet (success k))
    (hE : ∀ k, MeasurableSet[MeasurableSpace.comap (enter k) inferInstance]
      (certifiedSurvivor owner failed target k))
    (hm : Monotone failed)
    (hr : ∀ k ω, ω ∉ failed (k + 1) → owner k ω = target → owner (k + 1) ω = target)
    (hx : ∀ k ω, ω ∉ failed (k + 1) → decode k (code k ω) ∈ success k →
      owner (k + 1) ω = target)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hh : ∀ k, ∀ᵐ ω ∂μ, ω ∈ certifiedSurvivor owner failed target k → p k ≤
      (recordKernel μ (enter k) (code k) (decode k) (enter k ω)).real (success k))
    (m : ℕ) {epsilon : ℝ} (hf : μ.real (failed m) ≤ epsilon) :
    μ.real {ω | owner m ω ≠ target} ≤
      (∏ k ∈ Finset.range m, (1 - p k)) + epsilon := by
  have hstep : ∀ k, μ.real (certifiedSurvivor owner failed target (k + 1)) ≤
      (1 - p k) * μ.real (certifiedSurvivor owner failed target k) := by
    intro k
    apply kernel_certified_survival_step (he k) (hc k) (hd k) (hS k) (hE k)
    · exact certifiedSurvivor_step (hm (Nat.le_succ k)) (hr k) (hx k)
    · exact hh k
  apply certificate_failure_once (E := certifiedSurvivor owner failed target m)
    (failed := failed m) _ (certified_survival_product _ p hp hstep m) hf
  intro ω hω
  by_cases hfω : ω ∈ failed m
  · exact Or.inr hfω
  · exact Or.inl ⟨hω, hfω⟩

omit [MeasurableSpace X] [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem actual_target_owner_no_reversal
    (owner : ℕ → Ω → Y) (failed : ℕ → Set Ω) (target : Y)
    (hm : Monotone failed) (hi : ∀ ω, owner 0 ω = target)
    (hr : ∀ k ω, ω ∉ failed (k + 1) → owner k ω = target → owner (k + 1) ω = target)
    (m : ℕ) {epsilon : ℝ} (hf : μ.real (failed m) ≤ epsilon) :
    μ.real {ω | owner m ω ≠ target} ≤ epsilon := by
  have h : ∀ k ω, ω ∉ failed k → owner k ω = target := by
    intro k
    induction k with
    | zero => exact fun ω _ ↦ hi ω
    | succ k ih =>
      intro ω hfω
      exact hr k ω hfω (ih ω (fun hh ↦ hfω (hm (Nat.le_succ k) hh)))
  exact (measureReal_mono (fun ω hω ↦ by
    by_contra hn
    exact hω (h m ω hn))).trans hf

omit [MeasurableSpace X] [MeasurableSpace Q] [StandardBorelSpace Q] [Nonempty Q]
  [MeasurableSpace R] in
/-- The two ownership arms can live on different original grounds. Their
own failure prices are added once each; no comparison coupling is required. -/
theorem actual_owner_totalVariation {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {owner : Ω → Y} {owner' : Ω' → Y}
    (ho : Measurable owner) (ho' : Measurable owner') (target : Y)
    {product epsilon epsilon' : ℝ}
    (h : μ.real {ω | owner ω ≠ target} ≤ product + epsilon)
    (h' : μ'.real {ω | owner' ω ≠ target} ≤ epsilon') :
    Page.totalVariation (μ.map owner) (μ'.map owner') ≤
      min 1 (product + epsilon + epsilon') := by
  have map_bad (ν : Measure Ω) (f : Ω → Y) (hm : Measurable f) :
      (ν.map f).real {y | y ≠ target} = ν.real {ω | f ω ≠ target} := by
    have hbad : MeasurableSet {y : Y | y ≠ target} :=
      (measurable_id (measurableSet_singleton target)).compl
    rw [Measure.real, Measure.map_apply hm hbad]
    rfl
  have map_bad' : (μ'.map owner').real {y | y ≠ target} =
      μ'.real {ω | owner' ω ≠ target} := by
    have hbad : MeasurableSet {y : Y | y ≠ target} :=
      (measurable_id (measurableSet_singleton target)).compl
    rw [Measure.real, Measure.map_apply ho' hbad]
    rfl
  have : IsProbabilityMeasure (μ.map owner) :=
    Measure.isProbabilityMeasure_map_iff ho.aemeasurable |>.mpr inferInstance
  have : IsProbabilityMeasure (μ'.map owner') :=
    Measure.isProbabilityMeasure_map_iff ho'.aemeasurable |>.mpr inferInstance
  apply (target_owner_totalVariation (μ.map owner) (μ'.map owner') target).trans
  rw [map_bad μ owner ho, map_bad']
  exact min_le_min_left 1 (by linarith)

end
end MindFormal.GroupsWorld
