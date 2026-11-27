import MindFormal.Run.A630MenuSearch.FloorInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))

def windowPush (t : ℝ≥0) (ω : Ω) := E.observed.push a (min (min t H) (w.time ω)) ω

omit [Countable J] in
theorem windowPush_continuous (ω : Ω) : Continuous (fun t ↦ windowPush E w a t ω) :=
  (E.observed.push_continuous a ω).comp
    ((continuous_id.min continuous_const).min continuous_const)

omit [Countable J] in
theorem windowPush_variation (c : CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ windowPush E w a t ω c) (Icc 0 H) := by
  filter_upwards [E.normal.lower_monotone,E.normal.upper_monotone,E.normal.net]
    with ω hl hu hn
  let v := fun t ↦ min (min t H) (w.time ω)
  have hv : Continuous v := (continuous_id.min continuous_const).min continuous_const
  have hm : Monotone v := fun s t hst ↦ min_le_min_right _ (min_le_min_right _ hst)
  have hb := boundedVariationOn_add_real
    (bv_monotone ((hl a c).comp hm)
      (((continuous_apply c).comp (E.normal.lower_continuous a ω)).comp hv) H)
    (bv_neg (bv_monotone ((hu a c).comp hm)
      (((continuous_apply c).comp (E.normal.upper_continuous a ω)).comp hv) H))
  have he : (fun t ↦ windowPush E w a t ω c) =
      fun t ↦ E.normal.lower a (v t) ω c + -E.normal.upper a (v t) ω c := by
    funext t
    exact (congrFun (hn a (v t)) c).trans (sub_eq_add_neg _ _)
  rw [he]
  exact hb

omit [Countable J] in
theorem native_floor_stieltjes
    (hl : ∀ c, (E.normal.range a).lower c = if mindFloor c then some 0 else none)
    (hu : ∀ c, (E.normal.range a).upper c = none)
    {q : ℝ} (hD : ContDiff ℝ 2 (driveBranch (E.observed.member a).drift q)) :
    ∀ᵐ ω ∂μ, finiteStieltjes (smoothInput (E.observed.member a).drift q i)
      (fun t ↦ augmentedState E w a i t ω) (fun t ↦ liftState 0 (windowPush E w a t ω)) H =
      ∑ d, StieltjesParts.localIntegral H
        (fun t ↦ mindActivity (windowPush E w a t ω) d)
        (fun t ↦ mindRelation (A595Trade.windowState E w a t ω) i d) := by
  filter_upwards [native_ordinary_push E a hl hu,
    ae_all_iff.mpr fun d ↦ windowPush_variation E w a (.inr (.inl d))] with ω hp hv
  have he : (fun t ↦ liftState 0 (windowPush E w a t ω)) =
      fun t ↦ ordinaryPush (fun d ↦ mindActivity (windowPush E w a t ω) d) :=
    funext fun t ↦ hp (min (min t H) (w.time ω))
  rw [he]
  have hK : Continuous (fun t ↦ fun d ↦ mindActivity (windowPush E w a t ω) d) := by
    apply continuous_pi
    intro d
    exact (continuous_apply (.inr (.inl d))).comp (windowPush_continuous E w a ω)
  exact ordinary_floor_stieltjes hD i H _ _
    (augmentedState_continuous E w a i ω).continuousOn
    hK.continuousOn
    hv

end
end MindFormal.A630MenuSearch
