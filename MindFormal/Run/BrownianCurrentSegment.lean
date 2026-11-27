import MindFormal.Run.CurrentOccupation
import MindFormal.Run.AdmittedCurrentSegment
import MindFormal.Run.GroupMemoryWorld
set_option linter.style.header false
set_option synthInstance.maxSize 256

namespace MindFormal.BrownianMemorySegment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  (I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J)
  (admission : ∀ a, InstanceAdmission (I a)) (constant : ∀ a, ConstantInstanceNoise (I a))
  (G : EquationGround Ω J) (complete : CompletedEquationGround G)
  (privateSource : ℝ≥0 → Ω → ℝ)
  (joint : BrownianFiltration G.μ G.filtration
    (Sum.elim G.brownian (fun _ : Unit ↦ privateSource)))
  (memory : ℝ) (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

/-- The existing admitted Brownian-memory family, named for its segment
reads. No stationary distribution or solved trajectory is a field. -/
def group : AdmittedGroup Ω A N n T Λ J :=
  ⟨I, admission, constant, G, complete, brownianMemoryWorld I G privateSource joint memory, start⟩

local notation "E" => group I admission constant G complete privateSource joint memory start

/-- The current segment's memory update is computed from the world's
private source. It is no longer an arbitrary supplied endpoint map. -/
def program (H : ℝ≥0) :
    CurrentSegmentProgram A (H : ℝ) N n T Λ ℝ (J ⊕ Unit → C(ℝ≥0, ℝ)) := by
  let advance : (ℝ × (J ⊕ Unit → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) → ℝ :=
    fun p ↦ p.1.1 + p.1.2 (.inr ()) H
  have ha : Measurable advance :=
    measurable_fst.fst.add
      ((ContinuousMap.measurable_eval H).comp
        ((measurable_pi_apply (Sum.inr ())).comp measurable_fst.snd))
  exact (E).currentSegment H advance ha

local notation "P" => program I admission constant G complete privateSource joint memory start

/-- The existing group's own joint source law, with its private coordinate
type exposed. This is an alias of `AdmittedGroup.freshLaw`, not a new law. -/
def sourceLaw : Measure (J ⊕ Unit → C(ℝ≥0, ℝ)) := (E).freshLaw

local notation "ν" => sourceLaw I admission constant G complete privateSource joint memory start

/-- The own joint source law is a probability, as proved for the admitted group. -/
instance sourceLaw_probability : IsProbabilityMeasure ν :=
  inferInstanceAs (IsProbabilityMeasure (E).freshLaw)

/-- Full current-coordinate read throughout this native segment. The
mind arrays and durations are computed by the residual solver; the world's
memory is its explicit private Brownian accumulation at that time. -/
def stateAt (H : ℝ≥0) (p : (P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ)))
    (t : HorizonTime (H : ℝ)) : (P H).State :=
  ((P H).mindsAt p t, p.1.2 + p.2 (.inr ()) t.val.toNNReal)

/-- All coordinates of the computed full state are jointly measurable. -/
theorem stateAt_measurable (H : ℝ≥0) :
    Measurable (fun p : ((P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) × HorizonTime (H : ℝ) ↦
      stateAt I admission constant G complete privateSource joint memory start H p.1 p.2) := by
  apply (P H).mindsAt_measurable.prodMk
  exact measurable_fst.fst.snd.add (continuous_eval.measurable.comp
    ((((measurable_pi_apply (Sum.inr ())).comp measurable_fst.snd)).prodMk
      (measurable_subtype_coe.comp measurable_snd).real_toNNReal))

/-- The real-time read used in occupation is measurable. Projection only
extends it outside the segment; the time measure is supported on [0,H]. -/
theorem stateAt_projected_measurable (H : ℝ≥0) :
    Measurable (fun p : ((P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) × ℝ ↦
      stateAt I admission constant G complete privateSource joint memory start H p.1
        (Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2)) := by
  have ht : Measurable (Set.projIcc 0 (H : ℝ) H.coe_nonneg) :=
    continuous_projIcc.measurable
  let project : ((P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) × ℝ →
      ((P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) × HorizonTime (H : ℝ) :=
    fun p ↦ (p.1, Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2)
  have hp : Measurable project := measurable_fst.prodMk (ht.comp measurable_snd)
  apply Measurable.prodMk ((P H).mindsAt_measurable.comp hp)
  exact measurable_fst.fst.snd.add (continuous_eval.measurable.comp
    (((measurable_pi_apply (Sum.inr ())).comp measurable_fst.snd).prodMk
      ((measurable_subtype_coe.comp ht).comp measurable_snd).real_toNNReal))

/-- The evolving memory at the horizon is exactly the computed endpoint
memory. This equality is pathwise, including exceptional source paths. -/
theorem stateAt_memory_endpoint (H : ℝ≥0)
    (p : (P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) :
    (stateAt I admission constant G complete privateSource joint memory start H p
      ⟨H, H.coe_nonneg, le_rfl⟩).2 = ((P H).update p).2 := by
  change p.1.2 + p.2 (.inr ()) (H : ℝ).toNNReal = p.1.2 + p.2 (.inr ()) H
  rw [Real.toNNReal_coe]

/-- The full in-segment state at the horizon is the existing segment
update, coordinate by coordinate. No endpoint agreement is assumed. -/
theorem stateAt_endpoint (H : ℝ≥0)
    (p : (P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) :
    stateAt I admission constant G complete privateSource joint memory start H p
      ⟨H, H.coe_nonneg, le_rfl⟩ = (P H).update p := by
  apply Prod.ext
  · exact (P H).mindsAt_endpoint p
  · exact stateAt_memory_endpoint I admission constant G complete privateSource joint
      memory start H p

/-- Normalized Lebesgue time on the positive segment, used for the full
state occupation. This does not assert stationary renewal occupation. -/
def timeLaw (H : ℝ≥0) : Measure ℝ :=
  (H : ℝ≥0∞)⁻¹ • volume.restrict (Icc 0 (H : ℝ))

/-- A positive finite duration makes normalized Lebesgue time a probability. -/
theorem timeLaw_probability (H : ℝ≥0) (hH : 0 < H) : IsProbabilityMeasure (timeLaw H) := by
  constructor
  simp only [timeLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hH.ne') ENNReal.coe_ne_top

/-- Full-state occupation of the constructed fixed-duration own-source
segment. There is no invariant input and no claim of stationary splicing. -/
def occupation (H : ℝ≥0) (π : Measure (P H).State) : Measure (P H).State :=
  ((π.prod ν).prod (timeLaw H)).map (fun p ↦
    stateAt I admission constant G complete privateSource joint memory start H p.1
      (Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2))

/-- Positive duration normalizes the full computed state occupation to
a probability, with world memory and both native clocks included. The
entering law is arbitrary; stationarity is not inferred from normalization. -/
theorem occupation_probability (H : ℝ≥0) (hH : 0 < H)
    (π : Measure (P H).State) [IsProbabilityMeasure π] :
    IsProbabilityMeasure
      (occupation I admission constant G complete privateSource joint memory start H π) := by
  have : IsProbabilityMeasure (timeLaw H) := timeLaw_probability H hH
  have hm := stateAt_projected_measurable I admission constant G complete privateSource joint
    memory start H
  constructor
  unfold occupation
  rw [Measure.map_apply hm MeasurableSet.univ]
  simp

/-- Every nonnegative measurable full-state test has its normalized
expected time-integral as occupation integral. The entering measure is
arbitrary; this formula does not assume or establish stationarity. -/
theorem occupation_lintegral (H : ℝ≥0) (hH : 0 < H) (π : Measure (P H).State)
    (f : (P H).State → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂occupation I admission constant G complete privateSource joint memory start H π =
      ∫⁻ p, (H : ℝ≥0∞)⁻¹ * ∫⁻ t in Icc 0 (H : ℝ),
        f (stateAt I admission constant G complete privateSource joint memory start H p
          (Set.projIcc 0 (H : ℝ) H.coe_nonneg t)) ∂volume ∂(π.prod ν) := by
  have : IsProbabilityMeasure (timeLaw H) := timeLaw_probability H hH
  have hm := stateAt_projected_measurable I admission constant G complete privateSource joint
    memory start H
  have hf' : Measurable (fun p : ((P H).State × (J ⊕ Unit → C(ℝ≥0, ℝ))) × ℝ ↦
      f (stateAt I admission constant G complete privateSource joint memory start H p.1
        (Set.projIcc 0 (H : ℝ) H.coe_nonneg p.2))) := hf.comp hm
  rw [occupation, lintegral_map hf hm, lintegral_prod _ hf'.aemeasurable]
  simp only [timeLaw, lintegral_smul_measure, smul_eq_mul]

end
end MindFormal.BrownianMemorySegment
