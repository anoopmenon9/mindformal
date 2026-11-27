import MindFormal.Run.A641Awareness.ForwardIntegral
import MindFormal.Run.A641Awareness.RowVariation
import MindFormal.Run.A641Awareness.CompleteProjection

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.CompleteIntegral
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def coefficient (a : A) (i : Fin (N a)) (s : ℝ) (ω : Ω) : ℝ :=
  CompleteRowVariation.gain E a ω s*((E.observed.member a).β*
    mindActivity (state E.observed a ω s) i)

omit [Fintype J] in
theorem coefficient_progressive (a : A) (i : Fin (N a)) :
    Progressive ℱ (fun t : ℝ≥0 ↦ coefficient E a i t) := by
  intro H
  let u := E.observed.input
  let st := E.observed.path a
  let d := (E.observed.member a).drift
  have hu := (E.observed.input_progressive H).measurable
  have hs := ((E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)).isProgressive H
  have hg := (extended_gain_continuous d (E.admitted a).physical_regular).measurable
  let : MeasurableSpace Ω := ℱ H
  have hua := (measurable_pi_apply a).comp hu
  have hga := hg.comp (hua.prodMk hs)
  have hxi := (measurable_pi_apply (.inr (.inl i))).comp hs
  convert (hga.mul (measurable_const.mul hxi)).stronglyMeasurable using 1
  · funext p
    simp only [coefficient,CompleteRowVariation.gain,state,mindActivity,
      Real.toNNReal_coe]
    rfl

omit [Fintype J] in
theorem coefficient_integrable (a : A) (i : Fin (N a)) (H : ℝ≥0) (ω : Ω) :
    IntervalIntegrable (fun s ↦ coefficient E a i s ω) volume 0 H := by
  let d := (E.observed.member a).drift
  have hu : Measurable (fun t : ℝ ↦ E.observed.input t.toNNReal ω a) :=
    (measurable_pi_apply a).comp ((measurable_progressive_joint
      E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
  have hg : Measurable (CompleteRowVariation.gain E a ω) :=
    (extended_gain_continuous d (E.admitted a).physical_regular).measurable.comp
      (hu.prodMk (state_continuous E a ω).measurable)
  obtain ⟨M,hM,hMb⟩ := (extendMindData_regular d
    (E.admitted a).physical_regular).gain_bound
  have hi : IntervalIntegrable (CompleteRowVariation.gain E a ω) volume 0 H := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le H.coe_nonneg).mpr
    exact Integrable.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun t ↦ hMb _)
  exact hi.mul_continuousOn (continuous_const.mul
    ((continuous_apply _).comp (state_continuous E a ω))).continuousOn

omit [Fintype J] in
theorem coefficient_eq (a : A) (i : Fin (N a)) (ω : Ω)
    (hp : ∀ t,PhysicalMindState (E.observed.path a t ω)) (s : ℝ) :
    coefficient E a i s ω=loss E a ω i s := by
  unfold coefficient CompleteRowVariation.gain loss
  congr 1
  exact extendMindData_gain_eq _ _ _ (E.observed.input_nonnegative s.toNNReal ω a)
    (hp s.toNNReal).2

def data (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ) (H : ℝ≥0) :
    ForwardIntegral.Data hB H (CountableScopeRepair.CompleteProjection.innovation E a
      (ProjectedHistory.rowFunctional i b))
      (CountableScopeRepair.CompleteProjection.loading E a (ProjectedHistory.rowFunctional i b)) where
  loss := coefficient E a i
  progressive := coefficient_progressive E a i
  integrable := coefficient_integrable E a i H
  window := CountableScopeRepair.CompleteProjection.window E a (ProjectedHistory.rowFunctional i b) H
  covers := CountableScopeRepair.CompleteProjection.window_covers E a (ProjectedHistory.rowFunctional i b) H

def integral (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ) (H t : ℝ≥0) (ω : Ω) : ℝ :=
  (data E a i b H).integral t ω

theorem adapted (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ) (H : ℝ≥0) :
    StronglyAdapted ℱ (integral E a i b H) := (data E a i b H).integral_adapted

/-- Actual adapted integrating-factor accounting on every finite complete
history. It uses original correlated rows, all moving modes and the physical
absence of relation walls. No bounded world-construction interface is assumed. -/
theorem representation
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none)
    (a : A) (i : Fin (N a)) (b : Fin (N a) → ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ,∀ t ≤ H,
      row E a ω i b t=Real.exp (-∫ s in (0:ℝ)..(t:ℝ),loss E a ω i s)*
        (row E a ω i b 0+
          (∫ s in (0:ℝ)..(t:ℝ),Real.exp (∫ u in (0:ℝ)..s,loss E a ω i u)*forcing E a ω i b s)+
          integral E a i b H t ω) := by
  filter_upwards [(data E a i b H).integral_parts,projection_history E,
    CompleteProjected.noise_window E,E.equations.coverage,E.observed.physical,
    E.normal.net,E.normal.lower_absent,E.normal.upper_absent] with ω hparts hh hn hc hp hnet hl hu t ht
  obtain ⟨k,hk⟩ := hc H
  have hw := hh k a t (ht.trans hk) i b
  have hz (s : ℝ) : projectedPush E a ω i b s=0 := by
    unfold projectedPush
    apply Finset.sum_eq_zero
    intro j _
    rw [hnet a s.toNNReal,Pi.sub_apply,hl a _ (lower a i j),hu a _ (upper a i j)]
    ring
  simp only [byParts,hz,mul_zero,intervalIntegral.integral_zero,sub_self,add_zero] at hw
  have hi := hparts t ht
  change integral E a i b H t ω=_ at hi
  dsimp only [data] at hi
  simp only [coefficient_eq E a i ω (hp a),OwnNoiseToolkit.integratedLossFactor,
    OwnNoiseToolkit.integratedLoss] at hi
  have hi' : integral E a i b H t ω=Real.exp (∫ s in (0:ℝ)..(t:ℝ),loss E a ω i s)*
      CompleteProjected.noise E a i b t ω-
      ∫ s in (0:ℝ)..(t:ℝ),CompleteProjected.noise E a i b s.toNNReal ω*
        (loss E a ω i s*Real.exp (∫ u in (0:ℝ)..s,loss E a ω i u)) := by
    simpa only [CompleteProjected.noise,Real.toNNReal_coe] using hi
  have hnoise (s : ℝ) (hs : 0 ≤ s) (hsH : s ≤ H) :
      CompleteProjected.noise E a i b s ω=projectedNoise E k a ω i b s := by
    have h := hn k a H hk i b s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hsH)
    simpa only [Real.coe_toNNReal _ hs] using h.symm
  rw [hnoise t t.coe_nonneg ht] at hi'
  have hei : (∫ s in (0:ℝ)..(t:ℝ),CompleteProjected.noise E a i b s.toNNReal ω*
      (loss E a ω i s*Real.exp (∫ u in (0:ℝ)..s,loss E a ω i u)))=
      ∫ s in (0:ℝ)..(t:ℝ),projectedNoise E k a ω i b s*
        (loss E a ω i s*Real.exp (∫ u in (0:ℝ)..s,loss E a ω i u)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Real.coe_toNNReal _ hs.1,hnoise s hs.1 (hs.2.trans ht)]
  rw [hei] at hi'
  rw [hw,hi']
  unfold doseRetention forcingDose doseKernel
  rw [mul_add,mul_add]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    simp only [Real.exp_add]
    ring
  · rw [mul_sub,← intervalIntegral.integral_const_mul]
    congr 1
    · rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    · apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      simp only [Real.exp_add]
      ring

end
end MindFormal.A641Awareness.CompleteIntegral
