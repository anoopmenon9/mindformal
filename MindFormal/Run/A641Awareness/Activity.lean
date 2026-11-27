import MindFormal.Run.CountableContinuationRepair.Native
import MindFormal.Tools.A641Awareness.ScalarEnclosure
import MindFormal.Run.CountableContinuationRepair.Rows

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

omit [Fintype J] in
/-- The scalar activity equation is extracted from the complete native
experiment, retaining its literal original innovation and physical floor.
All target arguments remain the actual full state, mode and returned input. -/
theorem native_activity (a : A) (H : ℝ≥0) (i : Fin (N a))
    (hlo : (E.normal.range a).lower (.inr (.inl i))=some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i))=none) :
    ∀ᵐ ω ∂μ,∃ (x w : C(HorizonTime H,ℝ)) (f : ℝ → ℝ),
      (∀ t,x t=mindActivity (E.observed.path a ⟨t,t.property.1⟩ ω) i) ∧
      (∀ t,w t=CountableScopeRepair.CompleteProjection.coordinateInnovation E a
        (.inr (.inl i)) ⟨t,t.property.1⟩ ω) ∧
      (∀ t : HorizonTime H,f t=(E.observed.member a).activity.ν*
        (GivenCompleteHistory.target E.observed a ⟨t,t.property.1⟩ ω i-x t)) ∧
      ScalarDynamics H.coe_nonneg x w f ∧ w ⟨0,le_rfl,H.coe_nonneg⟩=0 := by
  filter_upwards [native_representation E a H] with ω hω
  obtain ⟨hf,w,p,hw,he⟩ := hω
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let x : C(HorizonTime H,ℝ) :=
    ⟨fun t ↦ E.observed.path a ⟨t,t.property.1⟩ ω c,by
      exact (continuous_apply c).comp (onHorizon (H:=H) (nativePath E a ω)).continuous⟩
  let wi : C(HorizonTime H,ℝ) := ⟨fun t ↦ w t c,(continuous_apply c).comp w.continuous⟩
  let ki : C(HorizonTime H,ℝ) :=
    ⟨fun t ↦ p.lower t c,(continuous_apply c).comp p.lower.continuous⟩
  let f : ℝ → ℝ := fun s ↦ nativeWriter E a ω s c
  let L : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj c
  have hfi : IntervalIntegrable f volume 0 H :=
    ⟨L.integrable_comp hf.1,L.integrable_comp hf.2⟩
  have heq (t : HorizonTime H) : x t=E.observed.path a 0 ω c+
      (∫ s in (0:ℝ)..(t:ℝ),f s)+wi t+ki t := by
    have hit := hf.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2)
    have hh := congrFun (he t) c
    have hL := L.intervalIntegral_comp_comm hit
    change (∫ s in (0:ℝ)..(t:ℝ),f s)=
      (∫ s in (0:ℝ)..(t:ℝ),nativeWriter E a ω s) c at hL
    change x t=E.observed.path a 0 ω c+
      (∫ s in (0:ℝ)..(t:ℝ),nativeWriter E a ω s) c+wi t+
        (p.lower t c-p.upper t c) at hh
    rw [p.upper_absent c hup t,sub_zero,← hL] at hh
    exact hh
  have hk0 : ki ⟨0,le_rfl,H.coe_nonneg⟩=0 := congrFun p.lower_zero c
  have hx0 : x ⟨0,le_rfl,H.coe_nonneg⟩=E.observed.path a 0 ω c := rfl
  have hw0 : wi ⟨0,le_rfl,H.coe_nonneg⟩=0 := by
    have hh := heq ⟨0,le_rfl,H.coe_nonneg⟩
    rw [hx0,hk0,intervalIntegral.integral_same] at hh
    linarith
  refine ⟨x,wi,f,fun _ ↦ rfl,fun t ↦ hw t c,?_,⟨hfi,?_,?_⟩,hw0⟩
  · intro t
    have ht : (t:ℝ).toNNReal=(⟨t,t.property.1⟩:ℝ≥0) := by
      ext
      exact Real.coe_toNNReal _ t.property.1
    simp only [ht,mindActivity,f,nativeWriter,CountableScopeRepair.CompleteProjection.writer,
      assembledDrift,Sum.elim_inr,Sum.elim_inl,EquationInstance.drift,
      c,x,ContinuousMap.coe_mk,GivenCompleteHistory.target,
      GivenCompleteHistory.support]
  · refine ⟨ki,hk0,p.lower_mono c,?_,?_⟩
    · intro s t hst hp
      exact p.lower_support c 0 hlo s t hst hp
    · intro t
      simpa only [hx0,hw0,sub_zero] using heq t
  · exact fun t ↦ p.lower_range c 0 hlo t

end
end MindFormal.A641Awareness
