import MindFormal.Run.A699Shared.ConstantNative
import MindFormal.Tools.A699Shared.ZeroBrownian
import MindFormal.Tools.A699Shared.BoundedTargetLoss
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Simultaneous scalar equations on every finite actual horizon, when one
native activity row has a constant loading on a specified original source.
The continuous version agrees with that source on one common full-measure
event. The full native target, regulator, input and all continuing writers
remain those of E. This adapter supplies equations, not an exit law. -/
theorem native_single_activity_dynamics (a : A) (i : Fin (N a)) (j : J) (σ : ℝ)
    (hr : ∀ q k, (E.observed.member a).amplitude q (.inr (.inl i)) k =
      if k = j then σ else 0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
      ScalarDynamics H.coe_nonneg
        (restrictScalar H (fun t ↦ activity E.observed a t ω i)
          (activity_continuous E.observed a ω i))
        (restrictScalar H (fun t ↦ σ * zeroBrownian (hB.brownian j) t ω)
          ((zeroBrownian_continuous (hB.brownian j) ω).const_mul σ))
        (fun t ↦ (E.observed.member a).activity.ν *
          (target E.observed a t.toNNReal ω i - activity E.observed a t.toNNReal ω i)) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let r : J → ℝ := fun k ↦ if k = j then σ else 0
  filter_upwards [native_scalar_dynamics E, E.equations.coverage,
    native_constant_innovation E a (.inr (.inl i)) r hr,
    zeroBrownian_original (hB.brownian j)] with ω hd hc hn hw H
  obtain ⟨k, hk⟩ := hc H
  obtain ⟨w, he, hx, _⟩ := hd k a H hk i hlo hup
  have hew : w = restrictScalar H (fun t ↦ σ * zeroBrownian (hB.brownian j) t ω)
      ((zeroBrownian_continuous (hB.brownian j) ω).const_mul σ) := by
    ext t
    rw [he t]
    have ht : t.val.toNNReal ≤ (E.equations.window k).time ω :=
      (Real.toNNReal_le_iff_le_coe.mpr t.property.2).trans hk
    have hh := hn k t.val.toNNReal ht
    rw [Real.coe_toNNReal _ t.property.1] at hh
    rw [hh]
    simp only [r, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change σ * (B j t.val.toNNReal ω - B j 0 ω) =
      σ * zeroBrownian (hB.brownian j) t.val.toNNReal ω
    rw [← hw _, ← hw 0, zeroBrownian_zero, sub_zero]
  rw [hew] at hx
  apply hx.congr_forcing
  intro t ht
  dsimp only
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨ht.1.le, ht.2.le⟩]
  rfl

/-- G04 native perpetual limitation. Takes a supplied complete native
experiment and the printed constant positive activity-loading corner on one
original Brownian source, with the actual activity floor zero and no upper
regulator. Provides almost surely arbitrarily late activity losses below
any positive requirement. The full pool itself proves the uniform target
ceiling 1-g; no target enclosure, recurrence, finite waiting law or writer
bound is a premise. All II/III/D4 writes, IV/V clocks, gains, pending returns
and their original dependence continue in E. Sol instantiates the chosen
coordinate and reads the same result for every later finite start time. -/
theorem native_perpetual_loss (a : A) (i : Fin (N a)) (j : J) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α)
    (hr : ∀ q k, (E.observed.member a).amplitude q (.inr (.inl i)) k =
      if k = j then σ else 0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧ activity E.observed a t ω i < α := by
  apply ae_bounded_target_loss (zeroBrownian_law (hB.brownian j))
    (zeroBrownian_measurable (hB.brownian j)) (zeroBrownian_continuous (hB.brownian j))
    (E.observed.member a).activity.ν_pos.le hσ.ne' hα
    (fun t ω ↦ activity E.observed a t ω i) (fun t ω ↦ target E.observed a t ω i)
    (fun ω ↦ activity_continuous E.observed a ω i)
    (native_single_activity_dynamics E a i j σ hr hlo hup)
    (d := 1 - (E.observed.member a).activity.g)
  exact .of_forall fun ω t ↦
    (assembledTarget_bounds (E.observed.member a).drift (E.observed.input t ω a)
      (E.observed.rawMode t ω a) (E.observed.path a t ω) i).2.le

/-- Even a path-dependent choice of a finite maintenance start cannot avoid
the loss: the event that the actual coordinate remains above the positive
requirement from some finite time onward has probability zero. -/
theorem native_eventual_survival_null (a : A) (i : Fin (N a)) (j : J) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α)
    (hr : ∀ q k, (E.observed.member a).amplitude q (.inr (.inl i)) k =
      if k = j then σ else 0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    μ {ω | ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t → α ≤ activity E.observed a t ω i} = 0 := by
  have hae : ∀ᵐ ω ∂μ, ¬ ∃ s : ℝ≥0,
      ∀ t : ℝ≥0, s ≤ t → α ≤ activity E.observed a t ω i := by
    filter_upwards [native_perpetual_loss E a i j hσ hα hr hlo hup] with ω hω
    rintro ⟨s, hs⟩
    obtain ⟨t, hst, ht⟩ := hω s
    exact (not_lt_of_ge (hs t hst)) ht
  simpa only [not_not] using ae_iff.mp hae

end
end MindFormal.A699Shared
