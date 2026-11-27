import MindFormal.Run.A891MomentSupport.ExpectedIto

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedFintypeInType false

namespace MindFormal.A891MomentSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair A630NativeMargins A672Repairs A881NativeBudgets
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (a : A) (i : Fin (N a)) (H : ℝ≥0)

omit [Fintype J] in
theorem covers_measurable (k : ℕ) :
    MeasurableSet {ω | H ≤ (E.equations.window k).time ω} := by
  have hs := (ℱ.le H) _ ((E.equations.window k).stopping.measurableSet_ge H)
  simpa only [WithTop.coe_le_coe] using hs

def coveringPredicate (ω : Ω) (k : ℕ) : Prop :=
  H ≤ (E.equations.window k).time ω ∨ ¬ ∃ l, H ≤ (E.equations.window l).time ω

omit [Fintype J] in
theorem coveringPredicate_exists (ω : Ω) : ∃ k, coveringPredicate E H ω k := by
  by_cases h : ∃ k, H ≤ (E.equations.window k).time ω
  · obtain ⟨k,hk⟩ := h; exact ⟨k,Or.inl hk⟩
  · exact ⟨0,Or.inr h⟩

def coveringIndex (ω : Ω) : ℕ := Nat.find (coveringPredicate_exists E H ω)

omit [Fintype J] in
theorem coveringIndex_measurable : Measurable (coveringIndex E H) := by
  apply measurable_find
  intro k
  apply (covers_measurable E H k).union
  convert (MeasurableSet.iUnion fun l ↦ covers_measurable E H l).compl using 1
  ext ω
  change (¬ ∃ l, H ≤ (E.equations.window l).time ω) ↔
    ω ∉ ⋃ l, {ω | H ≤ (E.equations.window l).time ω}
  simp

/-- A jointly measurable representative of the actual unstopped writer,
selected from existing native windows. No coefficient measurability premise
or counterfactual history bound is added. -/
def globalActivityDrift (z : ℝ≥0 × Ω) : ℝ :=
  (E.equations.window (coveringIndex E H z.2)).drift a z (.inr (.inl i))

omit [Fintype J] in
theorem globalActivityDrift_measurable : Measurable (globalActivityDrift E a i H) := by
  have hf (k : ℕ) : Measurable fun z : ℝ≥0 × Ω ↦
      (E.equations.window k).drift a z (.inr (.inl i)) :=
    (show Measurable (fun f : MindState (Fin (N a)) (n a) (V a) (Λ a) ↦
      f (.inr (.inl i))) from measurable_pi_apply _).comp
        (((E.equations.window k).drift_predictable a).measurable.mono ℱ.predictable_le_prod le_rfl)
  have hm : Measurable fun p : (ℝ≥0 × Ω) × ℕ ↦
      (E.equations.window p.2).drift a p.1 (.inr (.inl i)) :=
    measurable_from_prod_countable_left hf
  exact hm.comp
    (measurable_id.prodMk ((coveringIndex_measurable E H).comp measurable_snd))

omit [Fintype J] in
theorem globalActivityDrift_native : ∀ᵐ ω ∂μ,
    ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      globalActivityDrift E a i H (t,ω) = activityDrift E a i t ω := by
  filter_upwards [E.equations.coverage,
    ae_all_iff.mpr fun k ↦ (E.equations.window k).drift_native] with ω hc hn
  obtain ⟨k,hk⟩ := hc H
  have hs := Nat.find_spec (coveringPredicate_exists E H ω)
  have hH : H ≤ (E.equations.window (coveringIndex E H ω)).time ω :=
    hs.resolve_right (not_not.mpr ⟨k,hk⟩)
  have hHk := hH.trans ((E.equations.window (coveringIndex E H ω)).time_le ω)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hHk)
    (hn (coveringIndex E H ω)),ae_restrict_mem measurableSet_Ioc] with t hn ht
  dsimp only [globalActivityDrift]
  rw [hn a,ite_eq_left (ht.2.trans hH)]
  rfl

omit [Fintype J] in
theorem activityDrift_bound (t : ℝ≥0) (ω : Ω) :
    |activityDrift E a i t ω| ≤ (E.observed.member a).activity.ν *
      ((1-(E.observed.member a).activity.g) + |nativeActivity E a i t ω|) := by
  have hb := assembledTarget_bounds (E.observed.member a).drift
    (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω) i
  change |(E.observed.member a).activity.ν * (_-nativeActivity E a i t ω)| ≤ _
  rw [abs_mul,abs_of_pos (E.observed.member a).activity.ν_pos]
  apply mul_le_mul_of_nonneg_left _ (E.observed.member a).activity.ν_pos.le
  apply (abs_sub _ _).trans
  apply add_le_add _ le_rfl
  rw [abs_of_nonneg hb.1]
  exact hb.2.le

end
end MindFormal.A891MomentSupport
