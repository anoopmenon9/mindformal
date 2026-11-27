import MindFormal.Example.A617Judgment.FiveNative
import MindFormal.Run.A617Judgment.PreparedNative
import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Distinct actual concept records without a calibrated answer route.
The two eligible answers use the admitted constant linear read. All original
activity, relation and value noises, both writers, gain, focus and returns
remain present. The later binary answer is computed from the native release,
not inserted as a history or a probability premise. -/
namespace MindFormal.A617Judgment.LabelOnly
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

abbrev Noise := FiveContent.Noise

def data : RationalMind 5 2 Unit Unit Noise :=
  { FiveContent.data with
    outputActivity := 0
    outputs := fun i ↦ i=0 ∨ i=1
    awarenessBar := 1/10 }

theorem admissible : data.Admissible := by
  refine { FiveContent.data_admissible with
    output_nonneg := ?_, awareness_nonneg := ?_ }
  all_goals norm_num [data]

def mind : EquationInstance 5 2 Unit Unit Noise :=
  data.toInstance admissible (1/1000000)

theorem admitted : InstanceAdmission mind :=
  data.admission admissible (by norm_num)

def concept (z : Bool) : Fin 5 := if z then 3 else 2

def start (z : Bool) : MindState (Fin 5) 2 Unit Unit :=
  fun c ↦ match c with
  | .inr (.inl i) => if i=concept z then 1/5 else 0
  | _ => 0

theorem start_physical (z : Bool) : PhysicalMindState (start z) := by
  constructor
  · intro i
    change 0 ≤ if i=concept z then (1/5:ℝ) else 0
    split_ifs <;> norm_num
  · intro i l
    exact le_rfl

theorem answer_scores (s : PhysicalState 5 2 Unit Unit) (j : Fin 5) :
    mind.reads.scores false s j = 0 := by
  norm_num [mind,RationalMind.toInstance,data,FiveContent.data,
    PhysicalNativeReads.scores,RationalMind.readMap,linearRead_apply]

theorem answer_guard (s : PhysicalState 5 2 Unit Unit) :
    0 ≤ mind.reads.guards false s 0 := by
  norm_num [mind,RationalMind.toInstance,data,FiveContent.data,
    PhysicalNativeReads.guards,RationalMind.readMap,linearRead_apply]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def primitive (z : Bool) : PrimitiveGroup μ ℱ Unit (fun _ ↦ 5) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) Noise where
  member _ := mind
  admission _ := hsAdmissionOfConstant admitted
    { matrix := mind.amplitude (0,0,0), constant := fun _ ↦ rfl }
  start _ _ := start z
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ start_physical z
  release _ _ c := if c then 0 else 1/100
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := FiveContent.primitiveWorld

abbrev Native (z : Bool) (hB : BrownianFiltration μ ℱ B) :=
  (primitive z).NativeContinuation hB

variable {z : Bool} {r : Native z hB} (L : r.Regulator)

abbrev actual := L.observed

theorem release_zero (ω : Ω) (c : Bool) :
    (actual L).nativeRelease 1 ω () c 0 = if c then 0 else 1/100 := by
  rw [ObservedContinuation.nativeRelease,
    ((actual L).nativeSchedule 1 ω () c).initial_release]
  cases c <;> norm_num [actual,PrimitiveGroup.NativeContinuation.Regulator.observed,primitive]

theorem response (ω : Ω) :
    ((actual L).records 1 ω () false).val.val 0 = (1/100,Sum.inl 0) := by
  let path : ℝ → PhysicalState 5 2 Unit Unit := fun t ↦
    (retractPath (processPath ((actual L).continuous ()) 1 ω)).IccExtend
      (by norm_num) t
  have hr : (actual L).nativeRelease 1 ω () false 0 = 1/100 := by
    simpa only [Bool.false_eq_true,ite_false] using release_zero L ω false
  have he : ((actual L).nativeSearch 1 ω () false 0).event = some (1/100,0) := by
    rw [← hr]
    apply (native_release_iff _ (by rw [hr]; norm_num) 0).mpr
    refine ⟨answer_guard (path _),?_,?_⟩
    · intro j _
      change mind.reads.scores false (path _) j ≤ mind.reads.scores false (path _) 0
      rw [answer_scores,answer_scores]
    · intro j _ _
      exact Fin.zero_le j
  rw [(actual L).native_record_slot,he]

theorem awareness_start : ∀ᵐ ω ∂μ,
    ((actual L).records 1 ω () true).val.val 0 = (0,Sum.inl (concept z)) := by
  filter_upwards [r.initial] with ω hω
  let path : ℝ → PhysicalState 5 2 Unit Unit := fun t ↦
    (retractPath (processPath ((actual L).continuous ()) 1 ω)).IccExtend
      (by norm_num) t
  have hs : path 0 = ⟨start z,start_physical z⟩ := by
    apply Subtype.ext
    dsimp only [path]
    rw [show (retractPath (processPath ((actual L).continuous ()) 1 ω)).IccExtend
      (by norm_num) 0 = retractPath (processPath ((actual L).continuous ()) 1 ω)
        ⟨0,by norm_num,by norm_num⟩ from
      Set.IccExtend_val (show (0:ℝ) ≤ 1 by norm_num)
        (fun t ↦ retractPath (processPath ((actual L).continuous ()) 1 ω) t)
        ⟨0,by norm_num,by norm_num⟩]
    change (physicalRetract (r.path () (Real.toNNReal 0) ω)).val = start z
    rw [Real.toNNReal_zero,hω ()]
    exact physicalRetract_of_physical (start_physical z)
  have hr : (actual L).nativeRelease 1 ω () true 0 = 0 := by
    simpa only [ite_true] using release_zero L ω true
  have hg : 0 ≤ mind.reads.guards true (path 0) (concept z) := by
    rw [hs]
    cases z <;> norm_num [mind,RationalMind.toInstance,data,FiveContent.data,
      PhysicalNativeReads.guards,RationalMind.readMap,linearRead_apply,
      physicalReadState,mindActivity,start,concept,mindValue]
  have only (j : Fin 5) (hj : 0 ≤ mind.reads.guards true (path 0) j) :
      j=concept z := by
    rw [hs] at hj
    by_contra hn
    have hn' : j ≠ concept z := hn
    have hb : mind.reads.guards true ⟨start z,start_physical z⟩ j < 0 := by
      simp [mind,RationalMind.toInstance,data,FiveContent.data,
        PhysicalNativeReads.guards,RationalMind.readMap,linearRead_apply,
        physicalReadState,mindActivity,start,hn']
    exact (not_lt.mpr hj) hb
  have he : ((actual L).nativeSearch 1 ω () true 0).event = some (0,concept z) := by
    rw [← hr]
    apply (native_release_iff _ (by rw [hr]; norm_num) (concept z)).mpr
    refine ⟨?_,?_,?_⟩
    · change 0 ≤ mind.reads.guards true (path _) (concept z)
      rw [hr]
      exact hg
    · intro j hj
      change 0 ≤ mind.reads.guards true (path _) j at hj
      rw [hr] at hj
      rw [only j hj]
    · intro j hj _
      change 0 ≤ mind.reads.guards true (path _) j at hj
      rw [hr] at hj
      rw [only j hj]
  rw [(actual L).native_record_slot,he]

/-- The actual later answer law is an atom, despite positive original
noises in every activity, relation and value coordinate. This is a permitted
uncalibrated response map, the missing assumption in the label-only inference. -/
theorem response_law :
    μ.map (fun ω ↦ (((actual L).records 1 ω () false).val.val 0).2) =
      Measure.dirac (Sum.inl (0:Fin 5) : Fin 5 ⊕ Unit) := by
  have he : (fun ω ↦ (((actual L).records 1 ω () false).val.val 0).2) =
      fun _ : Ω ↦ (Sum.inl (0:Fin 5) : Fin 5 ⊕ Unit) := by
    funext ω
    rw [response L ω]
  rw [he,Measure.map_const,measure_univ,one_smul]

theorem response_probability :
    μ.real {ω | (((actual L).records 1 ω () false).val.val 0).2 = Sum.inl (0:Fin 5)} = 1 := by
  have he : {ω | (((actual L).records 1 ω () false).val.val 0).2 = Sum.inl (0:Fin 5)} =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    change (((actual L).records 1 ω () false).val.val 0).2 = Sum.inl (0:Fin 5)
    rw [response L ω]
  rw [he,probReal_univ]

variable [ℱ.IsRightContinuous]

def complete : CompleteExperiment (A := Unit) (N := fun _ ↦ 5) (n := fun _ ↦ 2)
    (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB :=
  PreparedNative.complete L ⌈‖start z‖⌉₊ 5 (fun _ ↦ rfl) (fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)).mpr
    intro i
    change ‖FiveContent.returned _ i‖ ≤ 5
    rw [Real.norm_eq_abs,abs_of_nonneg (FiveContent.returned_bounds _ i).1]
    exact (FiveContent.returned_bounds _ i).2)

omit [ℱ.IsRightContinuous] in
theorem complete_floor : CountableContinuationRepair.OrdinaryFloor (complete L) () where
  activity _ := rfl
  other c hc := by
    change (if mindFloor c then some 0 else none) = none
    rw [hc]
    rfl
  upper _ := rfl

end
end MindFormal.A617Judgment.LabelOnly
