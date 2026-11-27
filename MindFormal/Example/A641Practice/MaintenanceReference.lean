import MindFormal.Example.A641Practice.MaintenanceExperiment

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Maintenance
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

def drift := (mind 1).drift

theorem regular : PhysicalCoefficientRegularity drift :=
  canonicalPresence_regular_of_primitives _ (admitted (by norm_num : (0:ℝ)<1)).regular
    (admitted (by norm_num : (0:ℝ)<1)).presence_derivative_lipschitz

theorem delivery_eq (u : Fin 3 → ℝ) (b : Fin 2) :
    (mind 1).delivery (fun i ↦ u i.val) b=if b=0 then u 2 else u 2/2 := by
  change (∑ i : {i : Fin 3 // i∈data.primary}, (data.delivery b i.val:ℝ)*u i.val)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun i ↦ (data.delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data]
  ring

def reference (positive : Bool) : LearningReference drift horizon :=
  A595Carried.fullReference drift regular
    (fun _ ↦ by norm_num [drift,mind,EquationInstance.drift,A595Carried.Source.withOutput,
      A595Carried.Source.withAttention,A595Carried.Source.withGain,A595Carried.Source.withDrive,
      data,A595Carried.Nonidentification.data,RationalMind.toInstance])
    horizon (initial positive) (fun _ ↦ after positive) (fun _ ↦ focus)
    measurable_const measurable_const (by norm_num : (0:ℝ)≤1)
    (fun _ _ ↦ after_bound positive) (fun _ _ ↦ after_nonneg positive)
    (fun _ _ i ↦ by simpa only [mem_insert_iff,mem_singleton_iff] using focus_binary i)

def extWriter (s : State) : State :=
  extendedCompleteDrift drift (after true,focus,s)

theorem writer_continuous : Continuous extWriter :=
  (assembledDrift_localLipschitz (extendMindData drift)
    (extendMindData_regular drift regular)).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem writer_physical (s : State) (hs : PhysicalMindState s) :
    extWriter s=assembledDrift drift (after true) focus s := by
  exact extendMindData_drift_eq drift _ _ _ (after_nonneg true)
    (fun i ↦ by simpa only [mem_insert_iff,mem_singleton_iff] using focus_binary i) hs.2

/-- The source CA6 point, evaluated with both full II writers and both
value kinds. All values enter at zero, rather than being held there. -/
theorem entering_signs :
    1/25 < mindRelation (initial true).val 0 1-mindRelation (initial true).val 0 2 ∧
    0 < extWriter (initial true).val (.inl (0,1))-extWriter (initial true).val (.inl (0,2)) ∧
    0 < extWriter (initial true).val (.inr (.inr (.inl (0,0,())))) ∧
    0 < extWriter (initial true).val (.inr (.inr (.inl (0,1,())))) := by
  rw [writer_physical _ (initial true).property]
  norm_num [assembledDrift,assembledResidual,assembledPresenceRate,drift,mind,
    A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
    A595Carried.Source.withDrive,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
    EquationInstance.drift,canonicalPresenceData,initial,mindActivity,mindTrace,mindRelation,
    mindValue,after,focus,heldMode,Fin.sum_univ_succ,PageFamily.gain,Saturation.ratio,A595Carried.Source.drive,Saturation.magnitude,delivery_eq]

/-- A strict full-state neighborhood, including the live value writers. -/
def live (s : State) : Prop :=
    1/25 < mindRelation s 0 1-mindRelation s 0 2 ∧
    0 < extWriter s (.inl (0,1))-extWriter s (.inl (0,2)) ∧
    0 < extWriter s (.inr (.inr (.inl (0,0,())))) ∧
    0 < extWriter s (.inr (.inr (.inl (0,1,()))))

theorem live_neighborhood : ∃ δ>0,∀ s : State,‖s-(initial true).val‖<δ → live s := by
  have hw (c : Coord) : Continuous (fun s ↦ extWriter s c) :=
    (continuous_apply c).comp writer_continuous
  have hrel : Continuous (fun s : State ↦ mindRelation s 0 1-mindRelation s 0 2) := by
    unfold mindRelation
    exact (continuous_apply (show Coord from .inl (0,1))).sub (continuous_apply (show Coord from .inl (0,2)))
  have hop1 : IsOpen {s : State | (1/25:ℝ)< mindRelation s 0 1-mindRelation s 0 2} :=
    isOpen_lt continuous_const hrel
  have hop2 : IsOpen {s : State | (0:ℝ)<extWriter s (.inl (0,1))-extWriter s (.inl (0,2))} :=
    isOpen_lt continuous_const ((hw _).sub (hw _))
  have hop3 : IsOpen {s : State | (0:ℝ)<extWriter s (.inr (.inr (.inl (0,0,()))))} :=
    isOpen_lt continuous_const (hw _)
  have hop4 : IsOpen {s : State | (0:ℝ)<extWriter s (.inr (.inr (.inl (0,1,()))))} :=
    isOpen_lt continuous_const (hw _)
  have hop : IsOpen {s : State | live s} := hop1.inter (hop2.inter (hop3.inter hop4))
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hop (initial true).val entering_signs
  refine ⟨δ,hδ,fun s hs ↦ hball ?_⟩
  simpa only [Metric.mem_ball,dist_eq_norm] using hs

theorem short_reference {δ : ℝ} (hδ : 0<δ) :
    ∃ h,0<h ∧ h<(horizon:ℝ) ∧ ∀ t∈Icc 0 h,
      ‖(reference true).path.IccExtend horizon.coe_nonneg t-(initial true).val‖<δ := by
  let f := (reference true).path.IccExtend horizon.coe_nonneg
  have hf0 : f 0=(initial true).val := by
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem horizon.coe_nonneg _
      (show (0:ℝ)∈Icc 0 (horizon:ℝ) from ⟨le_rfl,horizon.coe_nonneg⟩)]
    exact learningReference_initial _
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x:=0)) δ hδ
  let h := min r (horizon:ℝ)/2
  have hh : 0<h := by dsimp [h];exact div_pos (lt_min hr (by norm_num [horizon])) (by norm_num)
  have hhr : h<r := by dsimp [h];linarith [min_le_left r (horizon:ℝ)]
  have hhH : h<(horizon:ℝ) := by
    have hH0 : (0:ℝ)<horizon := by norm_num [horizon]
    dsimp [h];linarith [min_le_right r (horizon:ℝ)]
  refine ⟨h,hh,hhH,fun t ht ↦ ?_⟩
  have hc := hclose (show dist t 0<r by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt hhr)
  simpa only [dist_eq_norm,hf0] using hc

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

theorem native_tolerance {δ : ℝ} (hδ : 0<δ) :
    ∃ b>0,∀ ε (hε : 0<ε) (paid : Bool) (z : Ω),
      (experiment B hB ε hε paid true).own.data.toPhysicalNoiseData.Good z →
      (∀ t : HorizonTime (horizon:ℝ),
        ‖((experiment B hB ε hε paid true).supportHistory z).driver ⟨t,t.property.1⟩‖≤b) →
      ∀ t∈Icc (0:ℝ) horizon,
        ‖((experiment B hB ε hε paid true).supportHistory z).state t-
          (reference true).path.IccExtend horizon.coe_nonneg t‖<δ := by
  let R := reference true
  let hd := regular
  obtain ⟨b,hb,hb1,hbδ⟩ := reference_driver_tolerance R hd 1 δ hδ
  refine ⟨b,hb,?_⟩
  intro ε hε paid z hz hw t ht
  let G := (experiment B hB ε hε paid true).supportHistory z
  have hi : EqOn G.input R.input (Ioc 0 (horizon:ℝ)) := fun s hs ↦
    actual_return B hB ε hε paid true hz hs
  have hq : EqOn G.pulse R.mode (Ioc 0 (horizon:ℝ)) := fun s hs ↦
    actual_focus B hB ε hε paid true z ⟨hs.1.le,hs.2⟩
  exact (A640Settings.native_reference_corridor G R 1 b hb.le rfl
    (fun _ _ ↦ after_bound true) hi hq hw hb1 t ht).trans_lt hbδ

end
end MindFormal.A641Practice.Maintenance
