import MindFormal.Chapters.Ch10.ReflectedHistory
import MindFormal.Tools.ExponentialIntegral

set_option linter.style.header false
set_option linter.style.whitespace false

/-! LM1.1's exponential innovation uses the native activity row at its
actual state, returned input and focus. The row bound is derived from
activity admission, and is not imposed on the other writers. -/
namespace MindFormal.Logic
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The primitive activity norm bound supplies a square-sum bound for
all its actual source entries. Empty source arrays are harmless algebraically. -/
theorem activity_row_bound (E : StateExperiment Ω N n T Λ J) :
    ∃ G : ℝ,∀ z ∈ instanceArgumentDomain,∀ i,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ G^2 := by
  obtain ⟨K,hK⟩ := E.admission.activity_amplitude_bounded
  let B := max K 0
  refine ⟨Real.sqrt (Fintype.card J)*B,fun z hz i ↦ ?_⟩
  have hB : 0 ≤ B := le_max_right _ _
  calc
    ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ ∑ _j : J,B^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hj : |E.mind.amplitude z (.inr (.inl i)) j| ≤ B :=
        (norm_le_pi_norm (E.mind.amplitude z (.inr (.inl i))) j).trans
          ((hK z hz i).trans (le_max_left _ _))
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr hj
    _ = (Real.sqrt (Fintype.card J)*B)^2 := by
      simp [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (Fintype.card J))]

def activityRowBound (E : StateExperiment Ω N n T Λ J) : ℝ :=
  (activity_row_bound E).choose

theorem activityRowBound_spec (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ (activityRowBound E)^2 :=
  fun z hz ↦ (activity_row_bound E).choose_spec z hz i

theorem own_exponential_predictable (E : StateExperiment Ω N n T Λ J) :
    IsStronglyPredictable E.ground.filtration
      (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (E.mind.activity.ν*s)) := by
  apply StronglyMeasurable.comp_measurable
    (show StronglyMeasurable (fun s : ℝ ↦ Real.exp (E.mind.activity.ν*s)) from
      (by fun_prop : Continuous _).stronglyMeasurable)
  exact NNReal.continuous_coe.measurable.comp predictable_fst

theorem own_exponential_bound (E : StateExperiment Ω N n T Λ J) :
    ∀ s ∈ Icc 0 E.horizon,
      |Real.exp (E.mind.activity.ν*(s:ℝ))| ≤ Real.exp (E.mind.activity.ν*E.horizon) := by
  intro s hs
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hs.2) E.mind.activity.ν_pos.le)

/-- These are the actual adapted L² rows, multiplied by the deterministic
finite-horizon exponential factor. Their state dependence is retained. -/
def weightedActivityRow (E : StateExperiment Ω N n T Λ J) (i : Fin N) (j : J) :=
  mulWeightOn E.horizon (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (E.mind.activity.ν*s))
    (own_exponential_predictable E) (fun s hs _ ↦ own_exponential_bound E s hs)
    (E.ownRow (.inr (.inl i)) (activityRowBound_spec E i) j)

/-- The common ground's stochastic integral, rather than a new scalar noise law. -/
def ownWeightedActivity (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  have := E.ground.probability
  exact itoVecCont E.ground.brownian E.horizon (weightedActivityRow E i) t ω

/-- Every horizon time is identified on one event, with adapted activity
loading; the source bound above is already a consequence of admission. -/
theorem own_activity_weighted_parts (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    ∀ᵐ ω ∂E.ground.μ,∀ t ≤ E.horizon,
      E.ownParts (.inr (.inl i))
        (fun s _ ↦ Real.exp (E.mind.activity.ν*s))
        (fun s _ ↦ E.mind.activity.ν*Real.exp (E.mind.activity.ν*s)) t ω =
      ownWeightedActivity E i t ω := by
  have hcont : ∀ᵐ ω ∂E.ground.μ,
      ContinuousOn (fun s : ℝ ↦ E.mind.activity.ν*Real.exp (E.mind.activity.ν*s))
        (Icc 0 (E.horizon:ℝ)) := Eventually.of_forall fun _ ↦ by fun_prop
  have hd : ∀ᵐ ω ∂E.ground.μ,∀ s ∈ Icc 0 (E.horizon:ℝ),
      HasDerivAt (fun r : ℝ ↦ Real.exp (E.mind.activity.ν*r))
        (E.mind.activity.ν*Real.exp (E.mind.activity.ν*s)) s := by
    filter_upwards [] with _ s _
    simpa only [id_eq,mul_one,mul_comm] using
      ((hasDerivAt_id s).const_mul E.mind.activity.ν).exp
  unfold ownWeightedActivity weightedActivityRow
  exact E.ownParts_eq_integral (.inr (.inl i)) (activityRowBound_spec E i) _ _
    (own_exponential_predictable E) (fun s hs _ ↦ own_exponential_bound E s hs) hcont hd

/-- The actual compact innovation's lift is the same weighted own
integral, simultaneously at all declared finite times. -/
theorem actual_activity_lift_integral (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    ∀ᵐ ω ∂E.ground.μ,∀ t : HorizonTime (E.horizon:ℝ),
      ReflectedOU.lift E.horizon.coe_nonneg E.mind.activity.ν
        (actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω) t =
      ownWeightedActivity E i (t:ℝ).toNNReal ω := by
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    own_activity_weighted_parts E i] with ω hg hp t
  let w := actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
  have hw (r : HorizonTime (E.horizon:ℝ)) :
      w r=E.ownPath (r:ℝ).toNNReal ω (.inr (.inl i)) := by
    have hr : (⟨(r:ℝ),r.property.1⟩ : ℝ≥0)=(r:ℝ).toNNReal :=
      Subtype.ext (Real.coe_toNNReal _ r.property.1).symm
    exact (E.own_driver_eq hg ⟨r,r.property.1⟩ (.inr (.inl i))).trans
      (congrArg (fun s : ℝ≥0 ↦ E.ownPath s ω (.inr (.inl i))) hr)
  rw [← hp (t:ℝ).toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.property.2)]
  change Real.exp (E.mind.activity.ν*t)*w t-
    (∫ s in (0:ℝ)..(t:ℝ),E.mind.activity.ν*Real.exp (E.mind.activity.ν*s)*
      w.IccExtend E.horizon.coe_nonneg s) = _
  rw [StateExperiment.ownParts,hw t]
  simp only [Real.coe_toNNReal _ t.property.1]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  let r : HorizonTime (E.horizon:ℝ) := ⟨s,hs.1,hs.2.trans t.property.2⟩
  change E.mind.activity.ν*Real.exp (E.mind.activity.ν*s)*w.IccExtend E.horizon.coe_nonneg s =
    E.ownPath s.toNNReal ω (.inr (.inl i))*(E.mind.activity.ν*Real.exp (E.mind.activity.ν*s))
  rw [show w.IccExtend E.horizon.coe_nonneg s=w r from
    Set.IccExtend_val E.horizon.coe_nonneg w r,hw r]
  ring

end
end MindFormal.Logic
