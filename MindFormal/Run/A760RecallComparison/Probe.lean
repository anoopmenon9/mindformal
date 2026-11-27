import MindFormal.Run.A739PassageEvaluation.Native
import MindFormal.Tools.A699Shared.DelayFloor
import MindFormal.Tools.A760RecallComparison.CondBracket
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G14's probe on EQUATIONS' mind. After the history and the delay the cue-only probe runs on
`[p, p + ℓ]`; the recall read is the event that the sought content's actual activity reaches the
awareness level `α` in that window, and its conditional probability given the entering
information `ℱ p` is the killed read at the actual preparation. The reflected comparisons start
from the actual entering activity and are driven by the content's actual activity innovation after
`p`, with targets known at `p`. Every writer, trace, value, pool term and native event keeps
running in the experiment; nothing is reset at the cut. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open MindFormal.A699Shared MindFormal.A739PassageEvaluation
open scoped NNReal ENNReal

/-- The probe's elapsed time `s ∈ [0, ℓ]` read at time `p + s` of the horizon `p + ℓ`. -/
def probeTime (p ℓ : ℝ≥0) : C(HorizonTime (ℓ : ℝ), HorizonTime ((p + ℓ : ℝ≥0) : ℝ)) :=
  A617Settling.windowTime p ℓ p.coe_nonneg (by simp)

/-- The primitive `s ↦ ∫₀ˢ ν c` of a target curve on the probe. -/
def targetPrimitive (ℓ ν : ℝ≥0) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 ℓ) :
    C(HorizonTime (ℓ : ℝ), ℝ) :=
  scalarPrimitive ℓ.coe_nonneg (fun s ↦ ν * c s) (hc.const_mul _)

/-- A target curve known at the cut: measurable jointly in the entering information and time. -/
theorem measurable_targetPrimitive {Ω' : Type*} {m : MeasurableSpace Ω'} (ℓ ν : ℝ≥0)
    (c : Ω' → ℝ → ℝ)
    (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[m.prod (borel ℝ)] (Function.uncurry c)) :
    Measurable[m] (fun ω ↦ targetPrimitive ℓ ν (c ω) (hc ω)) := by
  refine @ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ m _ |>.mpr fun t ↦ ?_
  have hm' : StronglyMeasurable[m.prod (borel ℝ)] (Function.uncurry fun ω s ↦ (ν : ℝ) * c ω s) :=
    hm.const_mul _
  have h := @StronglyMeasurable.integral_prod_right Ω' ℝ ℝ m (borel ℝ)
    (volume.restrict (Ioc 0 (t : ℝ))) _ _ _ _ hm'
  have he : (fun ω ↦ targetPrimitive ℓ ν (c ω) (hc ω) t) =
      fun ω ↦ ∫ s, (ν : ℝ) * c ω s ∂(volume.restrict (Ioc 0 (t : ℝ))) := by
    funext ω
    change ∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * c ω s = _
    rw [intervalIntegral.integral_of_le t.property.1]
  rw [he]
  exact h.measurable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The content's actual activity innovation after the probe onset, as its increments over the
probe: `s ↦ N(p + s) - N(p)`. -/
def probeDriver (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (ω : Ω) : C(HorizonTime (ℓ : ℝ), ℝ) :=
  ⟨fun s ↦ nativeDriver E a (.inr (.inl i)) (p + ℓ) ω (probeTime p ℓ s) -
      nativeDriver E a (.inr (.inl i)) (p + ℓ) ω (probeTime p ℓ ⟨0, le_rfl, ℓ.coe_nonneg⟩),
    ((nativeDriver E a (.inr (.inl i)) (p + ℓ) ω).continuous.comp
      (probeTime p ℓ).continuous).sub continuous_const⟩

/-- The content's actual activity over the probe. -/
def probeActivity (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (ω : Ω) : C(HorizonTime (ℓ : ℝ), ℝ) :=
  (nativeActivityPath E a i (p + ℓ) ω).comp (probeTime p ℓ)

/-- The reflected comparison over the probe: deterministic target `c`, the actual entering
activity `x_i(p)` as start, the member's rate, and the actual innovation after `p` as driver. -/
def probeComparison (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 ℓ) (ω : Ω) : C(HorizonTime (ℓ : ℝ), ℝ) :=
  movingScalar ℓ.coe_nonneg (nativeRate E a) c hc (activity E.observed a p ω i)
    (probeDriver E a i p ℓ ω)

/-- The recall read's event: the actual activity reaches `α` at some time of the probe. -/
def probeHit (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) : Set Ω :=
  {ω | ∃ s : ℝ≥0, s ≤ ℓ ∧ α ≤ activity E.observed a (p + s) ω i}

/-- The comparison's event for a target curve known at the cut. -/
def comparisonHit (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) (c : Ω → ℝ → ℝ)
    (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ) : Set Ω :=
  {ω | ∃ t, α ≤ probeComparison E a i p ℓ (c ω) (hc ω) ω t}

omit [Fintype J] in
theorem probeActivity_apply (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (ω : Ω)
    (s : HorizonTime (ℓ : ℝ)) :
    probeActivity E a i p ℓ ω s = activity E.observed a (p + (s : ℝ).toNNReal) ω i := by
  change activity E.observed a ((p : ℝ) + s).toNNReal ω i = _
  rw [Real.toNNReal_add p.coe_nonneg s.property.1, Real.toNNReal_coe]

omit [Fintype J] in
theorem probeActivity_zero (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (ω : Ω) :
    probeActivity E a i p ℓ ω ⟨0, le_rfl, ℓ.coe_nonneg⟩ = activity E.observed a p ω i := by
  rw [probeActivity_apply]
  simp

omit [Fintype J] in
theorem probeDriver_measurable (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) :
    Measurable (probeDriver E a i p ℓ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  have hm := nativeDriver_measurable E a (.inr (.inl i)) (p + ℓ)
  exact ((continuous_eval_const _).measurable.comp hm).sub
    ((continuous_eval_const _).measurable.comp hm)

omit [Fintype J] in
theorem probeActivity_measurable (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) :
    Measurable (probeActivity E a i p ℓ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact (continuous_eval_const (probeTime p ℓ s)).measurable.comp
    (nativeActivityPath_measurable E a i (p + ℓ))

omit [Fintype J] in
theorem activity_measurable_at (a : A) (i : Fin (N a)) (p : ℝ≥0) :
    Measurable[ℱ p] (fun ω ↦ activity E.observed a p ω i) :=
  (activity_adapted E.observed a i p).measurable

omit [Fintype J] in
theorem probeHit_eq (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) :
    probeHit E a i p ℓ α = {ω | ∃ t, α ≤ probeActivity E a i p ℓ ω t} := by
  ext ω
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨⟨s, s.coe_nonneg, by exact_mod_cast hs⟩, ?_⟩
    rw [probeActivity_apply]
    simpa using h
  · rintro ⟨t, ht⟩
    rw [probeActivity_apply] at ht
    exact ⟨(t : ℝ).toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2, ht⟩

omit [Fintype J] in
theorem probeHit_measurable (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) :
    MeasurableSet (probeHit E a i p ℓ α) := by
  rw [probeHit_eq]
  have h := (compactFirstHit_measurable ℓ.coe_nonneg α).comp (probeActivity_measurable E a i p ℓ)
  convert h (measurableSet_Iic : MeasurableSet (Iic (ℓ : ℝ≥0∞))) using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Iic]
  exact (compactFirstHit_horizon_iff ℓ α _).symm

omit [Fintype J] in
/-- The comparison's event is measurable for a target curve known at the cut. -/
theorem comparisonHit_measurable (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ)
    (c : Ω → ℝ → ℝ) (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c)) :
    MeasurableSet (comparisonHit E a i p ℓ α c hc) := by
  have hP : Measurable (fun ω ↦ targetPrimitive ℓ (nativeRate E a) (c ω) (hc ω)) :=
    (measurable_targetPrimitive ℓ (nativeRate E a) c hc hm).mono (ℱ.le p) le_rfl
  have hx : Measurable (fun ω ↦ activity E.observed a p ω i) :=
    (activity_measurable_at E a i p).mono (ℱ.le p) le_rfl
  have hs := ou_path_measurable ℓ.coe_nonneg (nativeRate E a) 0 _ _ hx
    ((probeDriver_measurable E a i p ℓ).add hP)
  have h := (compactFirstHit_measurable ℓ.coe_nonneg α).comp hs
  convert h (measurableSet_Iic : MeasurableSet (Iic (ℓ : ℝ≥0∞))) using 1
  ext ω
  simp only [comparisonHit, mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Iic]
  exact (compactFirstHit_horizon_iff ℓ α _).symm

omit [Fintype J] in
/-- The actual activity over the probe solves the reflected scalar equation with the actual full
target and the actual innovation after `p`, almost surely. -/
theorem probe_dynamics (a : A) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) (p ℓ : ℝ≥0) :
    ∀ᵐ ω ∂μ, ScalarDynamics ℓ.coe_nonneg (probeActivity E a i p ℓ ω) (probeDriver E a i p ℓ ω)
      (fun s ↦ nativeRate E a * (target E.observed a (p + s.toNNReal) ω i -
        (probeActivity E a i p ℓ ω).IccExtend ℓ.coe_nonneg s)) := by
  filter_upwards [native_adapted_activity_dynamics E a i (p + ℓ) hlo hup] with ω hd
  have hw := A617Settling.scalar_window (p + ℓ).coe_nonneg ℓ.coe_nonneg _ _ _ hd p p.coe_nonneg
    (by simp)
  have hw' := scalar_driver_congr hw (v := probeDriver E a i p ℓ ω) (fun t ↦ by
    simp only [probeDriver, probeTime, ContinuousMap.coe_mk, ContinuousMap.comp_apply, sub_self,
      sub_zero])
  apply hw'.congr_forcing
  intro s hs
  dsimp only
  have hsI : s ∈ Icc (0 : ℝ) ℓ := ⟨hs.1.le, hs.2.le⟩
  have hpsI : (p : ℝ) + s ∈ Icc (0 : ℝ) ((p + ℓ : ℝ≥0) : ℝ) :=
    ⟨by linarith [p.coe_nonneg, hs.1], by push_cast; linarith [hs.2]⟩
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hpsI, ContinuousMap.coe_IccExtend,
    Set.IccExtend_of_mem _ _ hsI, Real.toNNReal_add p.coe_nonneg hs.1.le, Real.toNNReal_coe]
  rfl

omit [Fintype J] in
/-- Pathwise comparison over the probe, up to the first actual arrival: a hit of the comparison
with the lower target forces an actual hit, and an actual hit forces a hit of the comparison with
the upper target. The targets bound the actual full target only before the first arrival. -/
theorem probe_prefix (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ) (lo hi : ℝ → ℝ)
    (hlo : IntervalIntegrable lo volume 0 ℓ) (hhi : IntervalIntegrable hi volume 0 ℓ) (ω : Ω)
    (hd : ScalarDynamics ℓ.coe_nonneg (probeActivity E a i p ℓ ω) (probeDriver E a i p ℓ ω)
      (fun s ↦ nativeRate E a * (target E.observed a (p + s.toNNReal) ω i -
        (probeActivity E a i p ℓ ω).IccExtend ℓ.coe_nonneg s)))
    (hencl : ∀ s : ℝ≥0, s ≤ ℓ → (∀ r : ℝ≥0, r < s → activity E.observed a (p + r) ω i < α) →
      lo s ≤ target E.observed a (p + s) ω i ∧ target E.observed a (p + s) ω i ≤ hi s) :
    ((∃ t, α ≤ probeComparison E a i p ℓ lo hlo ω t) → ω ∈ probeHit E a i p ℓ α) ∧
      (ω ∈ probeHit E a i p ℓ α → ∃ t, α ≤ probeComparison E a i p ℓ hi hhi ω t) := by
  have hr := movingScalar_race_prefix ℓ α (nativeRate E a)
    (fun _ : Unit ↦ probeActivity E a i p ℓ ω) (fun _ ↦ probeDriver E a i p ℓ ω)
    (fun _ s ↦ target E.observed a (p + s.toNNReal) ω i) (fun _ ↦ lo) (fun _ ↦ hi)
    (fun _ ↦ hlo) (fun _ ↦ hhi) (fun _ ↦ hd) (fun t hb _ ↦ by
      have hb' : ∀ r : ℝ≥0, r < (t : ℝ).toNNReal → activity E.observed a (p + r) ω i < α := by
        intro r hr
        have hrt : (r : ℝ) < t := (Real.lt_toNNReal_iff_coe_lt).mp hr
        have := hb () ⟨r, r.coe_nonneg, hrt.le.trans t.2.2⟩ hrt
        rwa [probeActivity_apply, Real.toNNReal_coe] at this
      have := hencl (t : ℝ).toNNReal (Real.toNNReal_le_iff_le_coe.mpr t.2.2) hb'
      rwa [Real.coe_toNNReal _ t.2.1] at this)
  rw [probeActivity_zero] at hr
  rw [probeHit_eq]
  exact ⟨fun h ↦ prefix_lower_hit hr h, fun h ↦ prefix_upper_hit hr h⟩

end
end MindFormal.A760RecallComparison
