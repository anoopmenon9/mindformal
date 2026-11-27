import MindFormal.Run.CountableContinuationRepair.Native
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

def coordinateWeight {I : Type*} [DecidableEq I] (c : I) : I → ℝ :=
  fun i ↦ if i = c then 1 else 0

theorem coordinateWeight_sum {I : Type*} [Fintype I] [DecidableEq I]
    (c : I) (f : I → ℝ) : (∑ i, coordinateWeight c i * f i) = f c := by
  classical
  rw [Finset.sum_eq_single c]
  · simp [coordinateWeight]
  · intro i _ hi
    simp [coordinateWeight, hi]
  · simp

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
theorem coordinate_innovation (a : A) (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a)
    (t : ℝ≥0) (ω : Ω) :
    CompleteProjection.innovation E a (coordinateWeight c) t ω =
      CompleteProjection.coordinateInnovation E a c t ω := by
  exact coordinateWeight_sum c _

omit [Countable J] in
theorem coordinate_loading (a : A) (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a)
    (z : ℝ≥0 × Ω) (j : J) : CompleteProjection.loading E a (coordinateWeight c) z j =
    (E.observed.member a).amplitude
      (E.observed.path a z.1 z.2, E.observed.input z.1 z.2 a, E.observed.rawMode z.1 z.2 a) c j := by
  exact coordinateWeight_sum c _

omit [Countable J] in
/-- The stopped bracket cap is derived from the original state-dependent
row bound inside a local box. No global moment or successful tube is needed. -/
theorem local_bracket (a : A) (H : ℝ≥0)
    (X : ℝ≥0 → Ω → Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (r : ℝ≥0) (ω : Ω)
    (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) (G : ℝ)
    (hrow : ∀ t ∈ Ioc 0 H, ‖X t ω‖ ≤ r →
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G ^ 2)) :
    CompleteProjection.stoppedBracket E a (coordinateWeight c) H (exitTime X r) ω ≤
      ENNReal.ofReal (G ^ 2 * (H : ℝ)) := by
  unfold CompleteProjection.stoppedBracket OriginalWindows.bracket
  calc
    _ ≤ ∫⁻ _ in Ioc 0 H, ENNReal.ofReal (G ^ 2) ∂timeMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hs : (t : WithTop ℝ≥0) ≤ exitTime X r ω
      · have hb := norm_le_of_le_exitTime (hc ω) ht.1 hs
        simpa only [CompleteProjection.stoppedLoading,
          indicator_of_mem (show (t, ω) ∈ stopSet (exitTime X r) from hs), coordinate_loading]
          using hrow t ht hb
      · simp only [CompleteProjection.stoppedLoading,
          indicator_of_notMem (show (t, ω) ∉ stopSet (exitTime X r) from hs),
          enorm_zero, zero_pow two_ne_zero, tsum_zero, zero_le]
    _ = _ := by
      rw [setLIntegral_const, timeMeasure_Ioc_zero, ENNReal.ofReal_mul (sq_nonneg G)]
      congr 1
      exact ENNReal.ofReal_coe_nnreal.symm

/-- One native event for every finite physical row. The local coefficient
bound closes each bracket before the first state exit, and the original
countable exponential estimate supplies the probability bill. -/
theorem local_battery (a : A) (H : ℝ≥0)
    (X : ℝ≥0 → Ω → Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ)
    (had : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω) (r : ℝ≥0)
    (b G : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) (hb : ∀ c, 0 < b c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure)
    (hrow : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, ‖X t ω‖ ≤ r → ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G c ^ 2))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice (b c) (G c ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ c (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation E a c
          (stopTime (exitTime X r ω) t) ω| < b c := by
  let τ := exitTime X r
  have hs := isStoppingTime_exitTime had hc r
  obtain ⟨good, hgm, hge, hg, hmass⟩ := finite_certificate_event μ enclosure hm he
    (fun c ↦ {ω | (∃ t ≤ H, b c ≤ |CompleteProjection.stoppedInnovation E a
      (coordinateWeight c) τ t ω|) ∧ CompleteProjection.stoppedBracket E a
        (coordinateWeight c) H τ ω ≤ ENNReal.ofReal (G c ^ 2 * (H : ℝ))})
    (fun c ↦ rowPrice (b c) (G c ^ 2 * (H : ℝ)))
    (fun c ↦ CompleteProjection.stopped_tail E a (coordinateWeight c) H τ hs
      (mul_nonneg (sq_nonneg _) H.coe_nonneg) (hb c)) hQ
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1, ?_⟩
  intro c t ht
  by_contra hn
  apply (hg ω hω).2 c
  refine ⟨⟨t, ht, ?_⟩, ?_⟩
  · simpa only [CompleteProjection.stoppedInnovation, coordinate_innovation] using le_of_not_gt hn
  · exact local_bracket E a H X hc r ω c (G c) fun s hs hb ↦
      hrow ω (hge hω) s hs hb c

omit [Countable J] in
/-- A local original-row coefficient bound before an arbitrary stopping
time implies the stopped bracket cap. -/
theorem bracket_before (a : A) (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) (G : ℝ)
    (hrow : ∀ t ∈ Ioc 0 H, (t : WithTop ℝ≥0) ≤ τ ω →
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G ^ 2)) :
    CompleteProjection.stoppedBracket E a (coordinateWeight c) H τ ω ≤
      ENNReal.ofReal (G ^ 2 * (H : ℝ)) := by
  unfold CompleteProjection.stoppedBracket OriginalWindows.bracket
  calc
    _ ≤ ∫⁻ _ in Ioc 0 H, ENNReal.ofReal (G ^ 2) ∂timeMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hs : (t : WithTop ℝ≥0) ≤ τ ω
      · simpa only [CompleteProjection.stoppedLoading,
          indicator_of_mem (show (t, ω) ∈ stopSet τ from hs), coordinate_loading]
          using hrow t ht hs
      · simp only [CompleteProjection.stoppedLoading,
          indicator_of_notMem (show (t, ω) ∉ stopSet τ from hs),
          enorm_zero, zero_pow two_ne_zero, tsum_zero, zero_le]
    _ = _ := by
      rw [setLIntegral_const, timeMeasure_Ioc_zero, ENNReal.ofReal_mul (sq_nonneg G)]
      congr 1
      exact ENNReal.ofReal_coe_nnreal.symm

/-- The coefficient-to-event theorem at an arbitrary native stopping
time, retaining the original state-dependent countable rows. -/
theorem battery_before (a : A) (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (b G : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) (hb : ∀ c, 0 < b c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ μ.real enclosure)
    (hrow : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, (t : WithTop ℝ≥0) ≤ τ ω → ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G c ^ 2))
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice (b c) (G c ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ c (t : ℝ≥0), t ≤ H →
        |CompleteProjection.coordinateInnovation E a c (stopTime (τ ω) t) ω| < b c := by
  obtain ⟨good, hgm, hge, hg, hmass⟩ := finite_certificate_event μ enclosure hm he
    (fun c ↦ {ω | (∃ t ≤ H, b c ≤ |CompleteProjection.stoppedInnovation E a
      (coordinateWeight c) τ t ω|) ∧ CompleteProjection.stoppedBracket E a
        (coordinateWeight c) H τ ω ≤ ENNReal.ofReal (G c ^ 2 * (H : ℝ))})
    (fun c ↦ rowPrice (b c) (G c ^ 2 * (H : ℝ)))
    (fun c ↦ CompleteProjection.stopped_tail E a (coordinateWeight c) H τ hτ
      (mul_nonneg (sq_nonneg _) H.coe_nonneg) (hb c)) hQ
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  refine ⟨(hg ω hω).1, ?_⟩
  intro c t ht
  by_contra hn
  apply (hg ω hω).2 c
  refine ⟨⟨t, ht, ?_⟩, ?_⟩
  · simpa only [CompleteProjection.stoppedInnovation, coordinate_innovation] using le_of_not_gt hn
  · exact bracket_before E a H τ ω c (G c) fun s hs hst ↦ hrow ω (hge hω) s hs hst c

end
end MindFormal.CountableContinuationRepair
