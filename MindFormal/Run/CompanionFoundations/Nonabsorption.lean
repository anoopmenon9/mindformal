import MindFormal.Run.CompanionFoundations.Writers
set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_constancy_loading (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : ℝ≥0)
    (hconst : ∀ᵐ ω ∂μ, ∀ t ≤ H, E.observed.path a t ω c = E.observed.path a 0 ω c) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), ∀ j,
      (E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j = 0 := by
  let b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ := Pi.single c 1
  have hr (t : ℝ≥0) (ω : Ω) :
      CountableScopeRepair.CompleteProjection.read E a b t ω = E.observed.path a t ω c := by
    simp only [CountableScopeRepair.CompleteProjection.read, b, Pi.single_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj
      simp only [hj, ite_false]
    · simp
  have hl (t : ℝ≥0) (ω : Ω) (j : J) :
      CountableScopeRepair.CompleteProjection.loading E a b (t,ω) j =
        (E.observed.member a).amplitude
          (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j := by
    simp only [CountableScopeRepair.CompleteProjection.loading, b, Pi.single_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd
      simp only [hd, ite_false]
    · simp
  have hread : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CountableScopeRepair.CompleteProjection.read E a b (stopTime ⊤ t) ω =
        CountableScopeRepair.CompleteProjection.read E a b 0 ω := by
    simpa only [stopTime_of_le le_top, hr] using hconst
  have htop : IsStoppingTime ℱ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
    intro t
    simp
  have hz := ((CountableScopeRepair.CompleteProjection.stopped_constancy_iff E a b H
    (fun _ ↦ ⊤) htop).mp hread).2
  filter_upwards [hz] with ω hz
  filter_upwards [hz] with t ht j
  simpa only [hl] using ht le_top j

/-- A coordinate with a nonzero original row throughout the physical domain
cannot be an absorbing constant on any positive horizon. Signed pushes are
retained in the BV/isometry argument, so this includes the activity floor. -/
theorem native_nonconstant (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hn : ∀ z ∈ instanceArgumentDomain, (E.observed.member a).amplitude z c ≠ 0)
    {H : ℝ≥0} (hH : 0 < H) :
    ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, E.observed.path a t ω c = E.observed.path a 0 ω c) := by
  intro hconst
  have hz := native_constancy_loading E a c H hconst
  have hfalse : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hz, E.observed.physical] with ω hz hp
    have hf : ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), False := by
      filter_upwards [hz] with t hz
      apply hn (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        ⟨hp a t, E.observed.input_nonnegative t ω a, E.observed.rawMode_binary t ω a⟩
      funext j
      exact hz j
    have hzero : timeMeasure (Ioc 0 H) = 0 :=
      ae_restrict_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hf)
    have hlen : ENNReal.ofReal (H : ℝ) = 0 := by
      simpa only [timeMeasure_Ioc, NNReal.coe_zero, sub_zero] using hzero
    have := ENNReal.ofReal_eq_zero.mp hlen
    exact (not_le_of_gt hH) (by exact_mod_cast this)
  exact (IsProbabilityMeasure.ne_zero μ)
    (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hfalse))

theorem native_activity_nonconstant (a : A) (i : Fin (N a)) {H : ℝ≥0} (hH : 0 < H) :
    ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, mindActivity (E.observed.path a t ω) i =
      mindActivity (E.observed.path a 0 ω) i) :=
  native_nonconstant E a (.inr (.inl i))
    (fun z hz ↦ (E.admitted a).activity_noise_present z hz i) hH

theorem native_relation_nonconstant (a : A) (i j : Fin (N a)) {H : ℝ≥0} (hH : 0 < H) :
    ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, mindRelation (E.observed.path a t ω) i j =
      mindRelation (E.observed.path a 0 ω) i j) :=
  native_nonconstant E a (.inl (i,j))
    (fun z hz ↦ (E.admitted a).relation_noise_present z hz i j) hH

/-- C2's value condition excludes absorption of the entire element block at
a content and horizon. It need not make every scalar element noisy. -/
theorem native_value_block_nonconstant (a : A) (i : Fin (N a)) (v : V a)
    {H : ℝ≥0} (hH : 0 < H) :
    ¬ (∀ᵐ ω ∂μ, ∀ t ≤ H, ∀ b : Fin (n a),
      mindValue (E.observed.path a t ω) i b v = mindValue (E.observed.path a 0 ω) i b v) := by
  intro hconst
  have hrows (b : Fin (n a)) := native_constancy_loading E a
    (.inr (.inr (.inl (i,b,v)))) H
    (hconst.mono fun ω h t ht ↦ h t ht b)
  have hf : ∀ᵐ ω ∂μ, False := by
    filter_upwards [ae_all_iff.mpr hrows, E.observed.physical] with ω hω hp
    have hft : ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), False := by
      filter_upwards [ae_all_iff.mpr hω] with t ht
      apply (E.admitted a).value_noise_present
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        ⟨hp a t,E.observed.input_nonnegative t ω a,E.observed.rawMode_binary t ω a⟩ i v
      funext b j
      exact ht b j
    have hz := ae_restrict_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hft)
    rw [timeMeasure_Ioc, NNReal.coe_zero, sub_zero, ENNReal.ofReal_eq_zero] at hz
    exact (not_le_of_gt hH) (by exact_mod_cast hz)
  exact (IsProbabilityMeasure.ne_zero μ) (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hf))

end
end MindFormal.CompanionFoundations
