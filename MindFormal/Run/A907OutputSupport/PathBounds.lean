import MindFormal.Run.A907OutputSupport.Localization
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Pathwise bounds of the steered member: the action guards are its score
readout, activity rises by at most its rate times time plus twice its noise
excursion, traces stay below the larger of their start and the activity bound.
Bounds on a path at rational times extend to all times by continuity. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter ItoFiltration
open CountableScopeRepair CountableScopeRepair.CompleteProjection
open A897NativeProbability
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators

/-- A bound at nonnegative rational times up to `T` holds at every time up to `T`. -/
theorem rational_bound {f : ℝ≥0 → ℝ} (hf : Continuous f) {T η : ℝ}
    (hq : ∀ q : ℚ, 0 ≤ q → (q : ℝ) ≤ T → |f (q : ℝ).toNNReal| ≤ η) :
    ∀ t : ℝ≥0, (t : ℝ) ≤ T → |f t| ≤ η := by
  intro t ht
  have hcl : IsClosed {x : ℝ | |f x.toNNReal| ≤ η} :=
    isClosed_le ((hf.comp continuous_real_toNNReal).abs) continuous_const
  have hmem : (t : ℝ) ∈ closure {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ 0 ≤ q ∧ (q : ℝ) ≤ T} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases (t.coe_nonneg).lt_or_eq with htpos | ht0
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - ε) < t from
        max_lt htpos (by linarith))
      refine ⟨q, ⟨q, rfl, by exact_mod_cast (le_max_left _ _).trans hq1.le,
        hq2.le.trans ht⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 ((t : ℝ) - ε)]
    · refine ⟨0, ⟨0, by simp, le_rfl, by rw [Rat.cast_zero]; linarith [t.coe_nonneg]⟩, ?_⟩
      rw [← ht0, dist_self]
      exact hε
  have hsub : {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ 0 ≤ q ∧ (q : ℝ) ≤ T} ⊆
      {x : ℝ | |f x.toNNReal| ≤ η} := by
    rintro x ⟨q, rfl, hq0, hqT⟩
    exact hq q hq0 hqT
  have := hcl.closure_subset_iff.mpr hsub hmem
  simpa only [mem_ofPred_eq, Real.toNNReal_coe] using this

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

omit [Fintype J] in
/-- The action guard of an output is its affine score minus the threshold. -/
theorem nativeGuard_formula {c : ℝ} {ℓ : Fin (n a) → V a → ℝ}
    (hout : ∀ z, (E.observed.member a).reads.output z = c * z.1.1 + ∑ b, ∑ τ, ℓ b τ * z.1.2 b τ)
    {H : ℝ≥0} {ω : Ω} {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (hphys : PhysicalMindState (E.observed.path a t.toNNReal ω)) (j : Fin (N a)) :
    E.observed.nativeGuard H ω a false t j =
      if (E.observed.member a).reads.outputs j = true then
        c * mindActivity (E.observed.path a t.toNNReal ω) j +
          (∑ b, ∑ τ, ℓ b τ * mindValue (E.observed.path a t.toNNReal ω) j b τ) -
            (E.observed.member a).reads.actionBar
      else -1 := by
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true, ↓reduceIte,
    retractPath, processPath]
  split_ifs
  · rw [hout]
    simp only [physicalReadState, ContinuousMap.coe_mk, physicalRetract_of_physical hphys]
  · rfl

/-- **Activity bound.** With a constant activity row, a zero floor and the
row's source increments bounded by `b` up to `T`, activity rises by at most
`ν t + 2 Σ|σ| b`. -/
theorem activity_bound (floor : A674GeneralNoise.FloorOnly E) (σx : Fin (N a) → J → ℝ)
    (hσx : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inl i)) j = σx i j)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin (N a)) (b : ℝ), (∀ j t, t ≤ T → σx i j ≠ 0 → |B j t ω| ≤ b) →
      ∀ t ≤ T, mindActivity (E.observed.path a t ω) i ≤ mindActivity (E.observed.path a 0 ω) i +
        (E.observed.member a).activity.ν * t + 2 * ((∑ j, |σx i j|) * (2 * b)) := by
  have hzero : ∀ᵐ ω ∂μ, ∀ j, B j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  filter_upwards [ae_all_iff.mpr fun i ↦ constant_coordinate_equation E a (.inr (.inl i))
      (σx i) (hσx · i) T, E.observed.physical, E.normal.net, E.normal.upper_absent,
    E.normal.lower_support, E.normal.zero, writer_integrable E T, hzero] with
    ω heq hph hnet hup hls hz0 hint hB0 i b hb
  set L := fun t ↦ E.normal.lower a t ω (.inr (.inl i))
  have hpush : ∀ t, E.observed.push a t ω (.inr (.inl i)) = L t := by
    intro t
    rw [hnet a t]
    change E.normal.lower a t ω (.inr (.inl i)) - E.normal.upper a t ω (.inr (.inl i)) = _
    rw [hup a _ (floor.upper a _) t, sub_zero]
  apply floor_upper (x := fun t ↦ mindActivity (E.observed.path a t ω) i) (L := L)
    (M := fun t ↦ ∑ j, σx i j * (B j t ω - B j 0 ω))
    (f := fun s ↦ writer E a s ω (.inr (.inl i)))
  · exact (continuous_apply _).comp (E.observed.continuous a ω)
  · exact (continuous_apply _).comp (E.normal.lower_continuous a ω)
  · exact fun t ↦ (hph a t).1 i
  · intro t ht
    have h := heq i t ht
    rw [hpush t] at h
    exact h
  · exact hint a _
  · exact fun s ↦ activity_writer_le E a i s ω ((hph a s).1 i)
  · exact (E.observed.member a).activity.ν_pos.le
  · intro s t hst hpos
    exact hls a (.inr (.inl i)) 0 (floor.activity a i) s t hst hpos
  · exact congrFun (hz0 a).1 _
  · intro t ht
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul]
    by_cases hj : σx i j = 0
    · simp [hj]
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [hB0 j, sub_zero]
      have := hb j t ht hj
      linarith [abs_nonneg (B j t ω)]

/-- **Trace bound.** Traces relax toward activity and stay below the larger of
their start and the activity bound. -/
theorem trace_bound (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin (N a)) (l : Λ a) (C : ℝ),
      (∀ t ≤ T, mindActivity (E.observed.path a t ω) i ≤ C) →
      ∀ t ≤ T, mindTrace (E.observed.path a t ω) i l ≤
        max (mindTrace (E.observed.path a 0 ω) i l) C := by
  filter_upwards [ae_all_iff.mpr fun il : Fin (N a) × Λ a ↦ constant_coordinate_equation E a
      (.inr (.inr (.inr il))) 0 (fun z j ↦ (E.admitted a).trace_noise_zero z il.1 il.2 j) T,
    E.normal.trace_zero, writer_integrable E T] with ω heq htz hint i l C hC
  have hw : ∀ s, writer E a s ω (.inr (.inr (.inr (i, l)))) =
      (E.observed.member a).rate l * (mindActivity (E.observed.path a s ω) i -
        mindTrace (E.observed.path a s ω) i l) := fun s ↦ rfl
  apply relaxation_upper (x := fun t ↦ mindActivity (E.observed.path a t ω) i)
    (r := fun t ↦ mindTrace (E.observed.path a t ω) i l)
    ((E.admitted a).rate_positive l)
  · exact (continuous_apply _).comp (E.observed.continuous a ω)
  · intro t ht
    have h := heq (i, l) t ht
    simp only [htz a t i l, add_zero, hw, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero] at h
    exact h
  · have h := hint a (.inr (.inr (.inr (i, l))))
    simp only [hw] at h
    exact h
  · exact hC

end
end MindFormal.A907OutputSupport
