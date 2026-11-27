import MindFormal.Run.A630MenuSearch.ChainRate
import MindFormal.Run.A630MenuSearch.NativeWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] [Fintype Λ] in
theorem ordinaryPush_continuous :
    Continuous (ordinaryPush (N := N) (n := n) (T := T) (Λ := Λ)) := by
  apply continuous_pi
  intro c
  cases c with
  | none => exact continuous_const
  | some c =>
    rcases c with c | (j | (v | r))
    · exact continuous_const
    · exact continuous_apply j
    · exact continuous_const
    · exact continuous_const

/-- The floor term is a genuine continuous Stieltjes integral, including
singular reflection. No absolute continuity of the regulator is imposed. -/
theorem ordinary_floor_stieltjes {d : MindDriftData (Fin N) n T Λ} {q : ℝ}
    (hD : ContDiff ℝ 2 (driveBranch d q)) (i : Fin N) (H : ℝ≥0)
    (X : ℝ≥0 → AugCoord N n T Λ → ℝ) (K : ℝ≥0 → Fin N → ℝ)
    (hc : ContinuousOn X (Icc 0 H)) (hK : ContinuousOn K (Icc 0 H))
    (hv : ∀ j, BoundedVariationOn (fun t ↦ K t j) (Icc 0 H)) :
    finiteStieltjes (smoothInput d q i) X (fun t ↦ ordinaryPush (K t)) H =
      ∑ j, StieltjesParts.localIntegral H (fun t ↦ K t j)
        (fun t ↦ X t (relationCoord i j)) := by
  have hAv (c : AugCoord N n T Λ) :
      BoundedVariationOn (fun t ↦ ordinaryPush (K t) c) (Icc 0 H) := by
    cases c with
    | none => exact boundedVariationOn_const_real 0 _
    | some c =>
      rcases c with c | (j | (v | r))
      · exact boundedVariationOn_const_real 0 _
      · exact hv j
      · exact boundedVariationOn_const_real 0 _
      · exact boundedVariationOn_const_real 0 _
  have hAc (c : AugCoord N n T Λ) :
      ContinuousOn (fun t ↦ ordinaryPush (K t) c) (Icc 0 H) :=
    (continuous_apply c).comp_continuousOn (ordinaryPush_continuous.comp_continuousOn hK)
  have hp := finiteFirstSum_tendsto_stieltjes (smoothInput_smooth hD i) H X
    (fun t ↦ ordinaryPush (K t)) hc hAc hAv
  have hq := tendsto_finsetSum Finset.univ fun j _ ↦
    OwnNoiseToolkit.tendsto_left_sums_integral_local H (fun t ↦ K t j)
      (fun t ↦ X t (relationCoord i j)) (hv j)
      ((continuous_apply j).comp_continuousOn hK)
      ((continuous_apply _).comp_continuousOn hc)
  apply tendsto_nhds_unique hp
  convert hq using 1
  funext k
  unfold finiteFirstSum
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← stateFirst_expansion]
  have hsub (t s : ℝ≥0) :
      (ordinaryPush (K t)-ordinaryPush (K s) : AugCoord N n T Λ → ℝ) =
      ordinaryPush (fun j ↦ K t j-K s j) := by
    ext c
    cases c with
    | none => simp [ordinaryPush]
    | some c =>
      rcases c with c | (j | (v | r))
      all_goals simp only [Pi.sub_apply, ordinaryPush, sub_self]
  change fderiv ℝ (smoothInput d q i) (X (MathFin.QuadraticVariationL2.unifPart H k z))
    (ordinaryPush (K (MathFin.QuadraticVariationL2.unifPart H k (z+1)))-
      ordinaryPush (K (MathFin.QuadraticVariationL2.unifPart H k z))) = _
  rw [hsub, smoothInput_floor hD]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M m : A → ℕ} {V L : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (L a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := m) (V := V) (Λ := L) hB) (a : A)

omit [Countable J] in
theorem native_ordinary_push
    (hl : ∀ c, (E.normal.range a).lower c = if mindFloor c then some 0 else none)
    (hu : ∀ c, (E.normal.range a).upper c = none) :
    ∀ᵐ ω ∂μ, ∀ t, liftState 0 (E.observed.push a t ω) =
      ordinaryPush (fun j ↦ mindActivity (E.observed.push a t ω) j) := by
  filter_upwards [E.normal.net, E.normal.lower_absent, E.normal.upper_absent]
    with ω hn hlo hup t
  ext c
  cases c with
  | none => rfl
  | some c =>
    rcases c with c | (j | (v | r))
    · change E.observed.push a t ω (.inl c) = 0
      have hhl : (E.normal.range a).lower (.inl c) = none := by
        simpa only [mindFloor, Sum.elim_inl, Bool.false_eq_true, ite_false] using hl (.inl c)
      rw [hn a t]
      simp only [Pi.sub_apply, hlo a _ hhl t, hup a _ (hu _) t, sub_self]
    · rfl
    · change E.observed.push a t ω (.inr (.inr (.inl v))) = 0
      have hhl : (E.normal.range a).lower (.inr (.inr (.inl v))) = none := by
        simpa only [mindFloor, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false]
          using hl (.inr (.inr (.inl v)))
      rw [hn a t]
      simp only [Pi.sub_apply, hlo a _ hhl t, hup a _ (hu _) t, sub_self]
    · change E.observed.push a t ω (.inr (.inr (.inr r))) = 0
      have hhl : (E.normal.range a).lower (.inr (.inr (.inr r))) = none := by
        simpa only [mindFloor, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false]
          using hl (.inr (.inr (.inr r)))
      rw [hn a t]
      simp only [Pi.sub_apply, hlo a _ hhl t, hup a _ (hu _) t, sub_self]

end
end MindFormal.A630MenuSearch
