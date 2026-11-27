import MindFormal.Example.A695LearningValue.PriceProtectedRead

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def protectedInput (view : Fin 2) (ρ t : ℝ) : Fin 7 → ℝ :=
  if t ≤ 8+pulseLength then nativeInput false false view t
  else fun i ↦ queryInput false false view i+if i=hub then ρ else 0

theorem protectedInput_bounds (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (t : ℝ) (i : Fin 7) : protectedInput view ρ t i ∈ Icc (0:ℝ) 20 := by
  unfold protectedInput
  split_ifs
  · exact nativeInput_bounds false false view t i
  · simp only [queryInput,Bool.false_eq_true,ite_false]
    split_ifs <;> constructor <;> linarith

theorem protectedInput_norm (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℝ) :
    ‖protectedInput view ρ t‖ ≤ 20 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (protectedInput_bounds view hρ hρ1 t i).1]
  exact (protectedInput_bounds view hρ hρ1 t i).2

def protectedProgram (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : InputProgram 7 where
  read p := protectedInput view ρ p.1
  measurable := (Measurable.ite measurableSet_Iic
    (nativeInput_measurable false false view) measurable_const).comp measurable_fst
  bound := 20
  bound_nonneg := by norm_num
  bounded p := protectedInput_norm view hρ hρ1 p.1
  nonnegative p i := (protectedInput_bounds view hρ hρ1 p.1 i).1

variable {Ω : Type*} [MeasurableSpace Ω]

def protectedExperiment (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (P : ReadBudget false) {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω 7 2 Unit Unit Sources :=
  {nativeExperiment false false view P.s_positive hn G hG with
    world := (protectedProgram view hρ hρ1).world (slowMind false P.s P.s_positive noise) G
      (by intro p i hi; exact False.elim (hi (Finset.mem_univ i)))}

def protectedGlobal (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (P : ReadBudget false) {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) :=
  (protectedExperiment view hρ hρ1 P hn G hG).data.toPhysicalNoiseData.globalData ω

theorem protected_good (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (P : ReadBudget false) {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment false false view P.s_positive hn G hG).data.toPhysicalNoiseData.Good
      ω) : (protectedExperiment view hρ hρ1 P hn G hG).data.toPhysicalNoiseData.Good ω := by
  refine ⟨hg.1,hg.2.1,?_⟩
  intro h hh H hH
  exact ⟨20,by norm_num,fun t _ ↦ protectedInput_norm view hρ hρ1 t⟩

theorem protected_actual_input (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (P : ReadBudget false) {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (protectedExperiment view hρ hρ1 P hn G hG).data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    (protectedGlobal view hρ hρ1 P hn G hG ω).input t=protectedInput view ρ t := by
  have hh := constructed_input_formula
    (protectedExperiment view hρ hρ1 P hn G hG).data.toPhysicalNoiseData ⟨t,ht⟩ ω
  rw [ite_eq_left hg] at hh
  exact hh

theorem protected_quiet (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (P : ReadBudget false) {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    (protectedGlobal view hρ hρ1 P hn G hG ω).pulse t=heldMode none := by
  let Z := protectedGlobal view hρ hρ1 P hn G hG ω
  let H : ℝ≥0 := ⟨t+1,by linarith⟩
  have hquiet : ∀ m,((Z.native H true).search m).event=none := by
    apply native_schedule_quiet
    intro s hs _ i
    exact slow_quiet false P.s_positive noise _ true i
  have hp := native_schedule_quiet_pulse (Z.native H true) hquiet t
  have he : Z.pulse t=nativeFocusPulse (Z.native H true) t := by
    funext i
    exact physicalGlobal_native_focus_field Z H t ⟨ht,by change t ≤ t+1; linarith⟩ i
  exact he.trans hp

/-- Only the subsequent price display changes. Original innovations,
all writers, and the actual complete preparation and feature pulse agree. -/
theorem protected_prefix (view : Fin 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (P : ReadBudget false) {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (nativeExperiment false false view P.s_positive hn G hG).data.toPhysicalNoiseData.Good
      ω) :
    (protectedGlobal view hρ hρ1 P hn G hG ω).driver=
        (nativeGlobal false false view P.s_positive hn G hG ω).driver ∧
      ∀ t ∈ Icc 0 (8+pulseLength),
        (protectedGlobal view hρ hρ1 P hn G hG ω).state t=
          (nativeGlobal false false view P.s_positive hn G hG ω).state t := by
  let Z := protectedGlobal view hρ hρ1 P hn G hG ω
  let R := nativeGlobal false false view P.s_positive hn G hG ω
  have hp := protected_good view hρ hρ1 P hn G hG ω hg
  have hw : Z.driver=R.driver := by
    ext t c
    dsimp only [Z,R,protectedGlobal,nativeGlobal,PhysicalNoiseData.globalData]
    rw [dite_eq_left hp,dite_eq_left hg]
    rfl
  refine ⟨hw,?_⟩
  let H := 8+pulseLength
  have hH : 0 ≤ H := by dsimp [H]; linarith [pulseLength_positive]
  let d := slowDrift false (P.s:ℝ)
  let u := nativeInput false false view
  let w := nativeWindowDriver R 0 H
  have solZ : PhysicalFixedSolution hH d u (fun _ ↦ heldMode none) 0 w
      (nativeWindowPath Z 0 H) := by
    have hz := native_window_solution Z (by norm_num : (0:ℝ)≤0) hH
    have hd : Z.data=d := slow_mind_drift false P.s_positive noise
    rw [hd] at hz
    have he := AstraCarried.fixed_solution_congr_on hz
      (show EqOn (fun t ↦ Z.input (0+t)) u (Icc 0 H) from by
        intro t ht
        change Z.input (0+t)=u t
        rw [zero_add,protected_actual_input view hρ hρ1 P hn G hG ω hp ht.1]
        exact ite_eq_left ht.2)
      (show EqOn (fun t ↦ Z.pulse (0+t)) (fun _ ↦ heldMode none) (Icc 0 H) from by
        intro t ht
        exact protected_quiet view hρ hρ1 P hn G hG ω (by linarith [ht.1]))
    have hz0 : Z.state 0=0 := physicalGlobal_state_zero Z
    have hew : nativeWindowDriver Z 0 H=w := by
      ext t c
      change (Z.driver _-Z.driver _) c=(R.driver _-R.driver _) c
      rw [hw]
    rwa [hz0,hew] at he
  have solR : PhysicalFixedSolution hH d u (fun _ ↦ heldMode none) 0 w
      (nativeWindowPath R 0 H) := by
    have hr := native_window_solution R (by norm_num : (0:ℝ)≤0) hH
    rw [show R.data=d from slow_mind_drift false P.s_positive noise] at hr
    have he := AstraCarried.fixed_solution_congr_on hr
      (show EqOn (fun t ↦ R.input (0+t)) u (Icc 0 H) from by
        intro t ht
        simpa only [zero_add] using
          native_actual_input false false view P.s_positive hn G hG ω hg ht.1)
      (show EqOn (fun t ↦ R.pulse (0+t)) (fun _ ↦ heldMode none) (Icc 0 H) from by
        intro t ht
        simpa only [zero_add] using
          native_global_pulse false false view P.s_positive hn G hG ω ht.1)
    rwa [show R.state 0=0 from physicalGlobal_state_zero R] at he
  obtain ⟨x,hx,hu⟩ := physicalDrift_nonexplosion d (slow_regular_real false P.s)
    (fun l ↦ by change 0 ≤ (drift false).rate l; rw [native_rate]; norm_num)
    hH (by norm_num : (0:ℝ)≤20) u (fun _ ↦ heldMode none)
    (nativeInput_measurable false false view) measurable_const
    (fun t _ ↦ nativeInput_norm false false view t)
    (fun t _ i ↦ (nativeInput_bounds false false view t i).1)
    (by intros; simp [heldMode]) 0 (by constructor <;> intros <;> exact le_rfl) w
    (by change R.driver _-R.driver _=0; simp)
    (by intro t i l; change mindTrace (R.driver _) i l-mindTrace (R.driver _) i l=0
        rw [R.driver_trace,R.driver_trace,sub_self])
  have he := (hu _ solZ).trans (hu _ solR).symm
  intro t ht
  simpa only [nativeWindowPath,ContinuousMap.coe_mk,zero_add] using
    congrArg (fun p ↦ p ⟨t,ht⟩) he

end
end MindFormal.A695LearningValue.Price
