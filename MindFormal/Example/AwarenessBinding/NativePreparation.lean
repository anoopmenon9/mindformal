import MindFormal.Example.AwarenessBinding.Loading
import MindFormal.Example.PageFunctions
import MindFormal.Run.SupportHistory
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false

/-! WE1's exact singleton primitive admission and original own experiment.
No path, focus, action or good-event condition is a constructor premise. -/
namespace MindFormal.AwarenessBinding
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Values := Fin 1 → Unit → ℝ

def data : RationalMind 1 1 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1/4
  β := 1/2
  η := fun _ ↦ 1/1000000
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/1000000
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := 1/1000000
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 1
  outputs := fun _ ↦ true
  awarenessBar := 1/10
  attentionBar := -1
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j = c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

def drive (u q : ℝ) (v : Values) : ℝ :=
  u + epsilon*q + epsilon*Saturation.ratio u*Saturation.magnitude (v 0 ())

def gain (z : Unit → Fin 1 → ℝ) : ℝ :=
  epsilon*(1+Saturation.magnitude (z () 0))

def mind : EquationInstance 1 1 Unit Unit Coord :=
  { data.toInstance data_admissible 1 with
    drive := drive
    gain := gain
    amplitude := fun z ↦ loading z.1 }

private theorem extension_balls {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  exact ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [he hx.1,he hy.1]
    exact hK.dist_le_mul x hx y hy⟩

private theorem ratio_extension : LocallyLipschitz
    (fun u : ℝ ↦ Saturation.ratio (max u 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
      (fun _ ↦ ne_of_gt (by positivity)))

theorem drive_regular : LipschitzOnBalls
    (fun p : ℝ × ℝ × Values ↦ drive p.1 p.2.1 p.2.2)
    {p | 0 ≤ p.1 ∧ p.2.1 ∈ ({0,1} : Set ℝ)} := by
  have hu : LocallyLipschitz (fun p : ℝ × ℝ × Values ↦ p.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun p : ℝ × ℝ × Values ↦ p.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun p : ℝ × ℝ × Values ↦
      Saturation.magnitude (p.2.2 0 ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval 0).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  apply extension_balls
    ((hu.add (localLipschitz_real_mul (LocallyLipschitz.const epsilon) hq)).add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (LocallyLipschitz.const epsilon)
          (ratio_extension.comp hu)) hv))
  intro p hp
  simp only [drive,Function.comp_def,max_eq_left hp.1]

theorem drive_branch_regular (q : ℝ) : LipschitzOnBalls
    (fun p : ℝ × Values ↦ drive p.1 q p.2) {p | 0 ≤ p.1} := by
  have hu : LocallyLipschitz (fun p : ℝ × Values ↦ p.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hv : LocallyLipschitz (fun p : ℝ × Values ↦ Saturation.magnitude (p.2 0 ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp
        ((LipschitzWith.eval 0).comp LipschitzWith.prod_snd)).locallyLipschitz
  apply extension_balls
    ((hu.add (LocallyLipschitz.const (epsilon*q))).add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (LocallyLipschitz.const epsilon)
          (ratio_extension.comp hu)) hv))
  intro p hp
  simp only [drive,Function.comp_def,max_eq_left (show 0 ≤ p.1 from hp)]

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :
    u ≤ drive u q v ∧ drive u q v ≤ u+2*epsilon := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hr := Saturation.ratio_bounds hu
  have hv := Saturation.ratio_bounds (abs_nonneg (v 0 ()))
  have hp := mul_le_mul hr.2.le hv.2.le hv.1 (by norm_num : (0:ℝ) ≤ 1)
  have hn := mul_nonneg hr.1 hv.1
  dsimp [drive,Saturation.magnitude]
  constructor <;> nlinarith [epsilon_pos]

theorem gain_bounds (z : Unit → Fin 1 → ℝ) :
    epsilon ≤ gain z ∧ gain z < 2*epsilon := by
  have h := Saturation.ratio_bounds (abs_nonneg (z () 0))
  dsimp [gain,Saturation.magnitude]
  constructor <;> nlinarith [epsilon_pos]

theorem gain_regular : LocallyLipschitz gain := by
  exact localLipschitz_real_mul (LocallyLipschitz.const epsilon)
    ((LocallyLipschitz.const 1).add
      (Saturation.magnitude_lipschitz.locallyLipschitz.comp
        ((LipschitzWith.eval 0).comp (LipschitzWith.eval ())).locallyLipschitz))

theorem amplitude_regular : LocallyLipschitz (fun z : InstanceArguments 1 1 Unit Unit ↦
    loading z.1) := by
  have hr (c : Coord) : LocallyLipschitz
      (fun z : InstanceArguments 1 1 Unit Unit ↦ row (z.1 c)) := by
    exact localLipschitz_real_mul (LocallyLipschitz.const (epsilon^2))
      ((LocallyLipschitz.const 1).add
        (localLipschitz_real_mul
          (Saturation.tanh_lipschitz.locallyLipschitz.comp
            ((LipschitzWith.eval c).comp LipschitzWith.prod_fst).locallyLipschitz)
          (LocallyLipschitz.const ((4:ℝ)⁻¹))))
  apply localLipschitz_pi
  intro c
  apply localLipschitz_pi
  intro j
  rcases c with c | (c | (c | c))
  all_goals first
    | exact LocallyLipschitz.const 0
    | simp only [loading]
      split_ifs <;> first | exact hr _ | exact LocallyLipschitz.const 0

theorem amplitude_bound (z : InstanceArguments 1 1 Unit Unit) (c : Coord) :
    ‖loading z.1 c‖ ≤ 5*epsilon^2/4 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rcases c with c | (c | (c | c)) <;> simp only [loading]
  all_goals first
    | simpa using (by positivity : (0:ℝ) ≤ 5*epsilon^2/4)
    | split_ifs
      · rw [Real.norm_eq_abs,abs_of_pos (row_pos _)]
        exact (row_bounds _).2.le
      · simpa using (by positivity : (0:ℝ) ≤ 5*epsilon^2/4)

set_option maxHeartbeats 800000 in
-- The finite rational constructor is unfolded while all changed fields are supplied.
theorem admission : InstanceAdmission mind := by
  let A := data.admission data_admissible (by norm_num : (0:ℝ) < 1)
  have hregular : PresenceIndependentRegularity mind.drift := {
    A.regular with
    drive := fun q _ ↦ drive_branch_regular q
    gain := lipschitzOnBalls_of_locallyLipschitz gain_regular _
    drive_growth := by
      refine ⟨2,by norm_num,fun u hu q hq v ↦ ?_⟩
      have h := drive_bounds hu hq v
      change |drive u q v| ≤ _
      rw [abs_of_nonneg (hu.trans h.1)]
      norm_num [epsilon] at h
      nlinarith [norm_nonneg v]
    gain_bound := ⟨2*epsilon,by linarith [epsilon_pos],fun z _ ↦ by
      change |gain z| ≤ _
      rw [abs_of_pos (epsilon_pos.trans_le (gain_bounds z).1)]
      exact (gain_bounds z).2.le⟩ }
  refine { A with
    regular := hregular
    drive_bounded_lipschitz := drive_regular
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := by intro v; simp [mind,drive,Saturation.ratio]
    gain_positive := fun z _ ↦ epsilon_pos.trans_le (gain_bounds z).1
    gain_monotone := ?_
    amplitude_lipschitz := lipschitzOnBalls_of_locallyLipschitz amplitude_regular _
    amplitude_growth := ?_
    activity_amplitude_bounded := ⟨5*epsilon^2/4,fun z _ i ↦ by
      change ‖loading z.1 (.inr (.inl i))‖ ≤ _
      exact amplitude_bound z _⟩
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := by intros; rfl }
  · intro q hq v u hu w hw huw
    have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
    have hv := (Saturation.ratio_bounds (abs_nonneg (v 0 ()))).1
    change drive u q v ≤ drive w q v
    dsimp [drive,Saturation.magnitude]
    nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg epsilon_pos.le hv)]
  · intro u _ v
    change drive u 0 v < drive u 1 v
    dsimp [drive]
    linarith [epsilon_pos]
  · intro u hu q _ v w hw
    have hv := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
      (abs_nonneg (w 0 ())) (hw 0 ())
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv
      (mul_nonneg epsilon_pos.le (Saturation.ratio_bounds hu).1))
  · intro u hu q hq v b t
    refine ⟨u+2*epsilon,fun r ↦ ?_⟩
    let updated : Values := @Function.update (Fin 1) (fun _ ↦ Unit → ℝ)
      (instDecidableEqFin 1) v b
        (@Function.update Unit (fun _ ↦ ℝ) (Classical.decEq Unit) (v b) t r)
    have h : u ≤ drive u q updated ∧ drive u q updated ≤ u+2*epsilon :=
      drive_bounds hu hq updated
    have hn : 0 ≤ drive u q updated := hu.trans h.1
    change |drive u q updated| ≤ u+2*epsilon
    exact (abs_of_nonneg hn).le.trans h.2
  · intro z hz w hw hzw
    have hv := Saturation.ratio_strictMono.monotoneOn (hz () 0) (hw () 0) (hzw () 0)
    change gain z ≤ gain w
    simp only [gain,Saturation.magnitude,abs_of_nonneg (hz () 0),abs_of_nonneg (hw () 0)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) epsilon_pos.le
  · refine ⟨5*epsilon^2/4,by positivity,fun z _ ↦ ?_⟩
    have hb : ‖loading z.1‖ ≤ 5*epsilon^2/4 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun c ↦ amplitude_bound z c)
    exact hb.trans (by nlinarith [norm_nonneg z])
  · intro z hz i he
    have h := congrFun he (.inr (.inl i))
    have hp := row_pos (z.1 (.inr (.inl i)))
    simp [mind,loading] at h
    linarith
  · intro z hz i j he
    have h := congrFun he (.inl (i,j))
    have hp := row_pos (z.1 (.inl (i,j)))
    simp [mind,loading] at h
    linarith
  · intro z hz i t he
    have h := congrFun (congrFun he 0) (.inr (.inr (.inl (i,0,t))))
    have hp := row_pos (z.1 (.inr (.inr (.inl (i,0,t)))))
    simp [mind,loading] at h
    linarith

def inputRead (h : FiniteActionHistory (Fin 1)) : Fin 1 → ℝ :=
  fun _ ↦ if nextIndex h = 0 then 1 else 2

theorem input_measurable : Measurable (fun p : ℝ × FiniteActionHistory (Fin 1) ↦
    inputRead (actionPast p.1 p.2)) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite
    (measurableSet_eq_fun (nextIndex_measurable.comp actionPast_measurable) measurable_const)
    measurable_const measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- The strict-past causal-world constructor unfolds the singleton instance.
def world (G : EquationGround Ω Coord) : ConstructedWorld mind G where
  world := fun _ h _ ↦ inputRead h
  causal := {
    joint := input_measurable.comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ input_measurable.comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨2,by norm_num,fun t _ ↦ by
        change ‖inputRead (actionPast t h)‖ ≤ 2
        unfold inputRead
        by_cases he : nextIndex (actionPast t h) = 0 <;>
          simp [he,pi_norm_const]⟩ }
  nonnegative := by intros; intro i; simp only [strictPastInput,inputRead]; split_ifs <;> norm_num
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def zeroStart : PhysicalState 1 1 Unit Unit := ⟨0,by
  constructor <;> intros <;> simp [mindActivity,mindTrace]⟩

def experiment (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 1 1 Unit Unit Coord where
  mind := mind
  admission := admission
  ground := G
  completed := hG
  world := world G
  start := ⟨fun _ ↦ zeroStart,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1
  radius := 1
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ 1
  allow_pos := by intros; norm_num
  bound := fun _ ↦ 5*epsilon^2/4
  bound_pos := by intros; norm_num [epsilon]
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c))
    all_goals simp only [mind, loading, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, sq_nonneg]
    all_goals exact pow_le_pow_left₀ (row_pos _).le (row_bounds _).2.le 2

end
end MindFormal.AwarenessBinding
