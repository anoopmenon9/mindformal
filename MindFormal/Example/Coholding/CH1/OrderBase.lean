import MindFormal.Example.Coholding.CH1.NativeFamily
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete admitted/native preparations for CH1's local nonordering
witnesses. The full two-value drive and gain are retained. Delivery reads
the two primary coordinates separately; the third sensed channel is nonprimary.
No state path, successful native record or probability event is supplied. -/
namespace MindFormal.CoholdingCH1.Order
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def scale : ℚ := 1/100

def data (enabled : Bool) : RationalMind 3 2 Unit Unit Sources :=
  { CoholdingCH1.data true scale with
    sensed := Finset.univ
    delivery := fun b i ↦ if (b.val : ℕ) = i.val then 1 else 0
    attentionBar := if enabled then 1/20 else 10 }

theorem data_admissible (enabled : Bool) : (data enabled).Admissible := by
  refine { CoholdingCH1.data_admissible true scale (by norm_num [scale]) (by norm_num [scale]) with
    delivery_nonneg := ?_, primary_sensed := ?_ }
  · intro b i; dsimp only [data]; split_ifs <;> norm_num
  · intro i _; exact Finset.mem_univ i

def instance_ (enabled : Bool) (e : ℝ) : EquationInstance 3 2 Unit Unit Sources :=
  { (data enabled).toInstance (data_admissible enabled) e with
    drive := CoholdingCH1.drive scale
    gain := CoholdingCH1.gain }

theorem admission (enabled : Bool) {e : ℝ} (he : 0 < e) :
    InstanceAdmission (instance_ enabled e) := by
  let A := (data enabled).admission (data_admissible enabled) he
  let B := CoholdingCH1.admission true scale (by norm_num [scale]) (by norm_num [scale]) he
  refine { A with
    regular := { A.regular with
      drive := fun q _ ↦ CoholdingCH1.drive_branch_regular scale q
      gain := lipschitzOnBalls_of_locallyLipschitz CoholdingCH1.gain_regular _
      drive_growth := B.regular.drive_growth
      gain_bound := B.regular.gain_bound }
    drive_bounded_lipschitz := B.drive_bounded_lipschitz
    drive_nonnegative := B.drive_nonnegative
    drive_input_monotone := B.drive_input_monotone
    drive_attended := B.drive_attended
    drive_magnitude_monotone := B.drive_magnitude_monotone
    drive_magnitude_bounded := B.drive_magnitude_bounded
    drive_zero := B.drive_zero
    gain_positive := B.gain_positive
    gain_monotone := B.gain_monotone }

def inputRead (u : Fin 3 → ℝ) (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  fun i ↦ u i + if i = 0 ∧ CoholdingCH1.hasFirstAct h then (scale:ℝ)^2 else 0

theorem input_measurable (u : Fin 3 → ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦ inputRead u (actionPast p.1 p.2)) := by
  have hset : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 3) |
      CoholdingCH1.hasFirstAct (actionPast p.1 p.2)} := by
    simp only [CoholdingCH1.hasFirstAct, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_eq_fun
      (((measurable_pi_apply k).comp
        (measurable_subtype_coe.comp actionPast_measurable)).snd) measurable_const
  apply Measurable.of_eval
  intro i
  by_cases hi : i = 0
  · simp only [inputRead, hi, true_and]
    exact measurable_const.add (Measurable.ite hset measurable_const measurable_const)
  · simp only [inputRead, hi, false_and, ite_false, add_zero]
    exact measurable_const

theorem input_bounds (u : Fin 3 → ℝ) (hu : 0 ≤ u) (hub : ∀ i, u i ≤ 5)
    (h : FiniteActionHistory (Fin 3)) (i : Fin 3) :
    0 ≤ inputRead u h i ∧ inputRead u h i ≤ 6 := by
  have hl : (0:ℝ) ≤ u i := by simpa using hu i
  have hh := hub i
  dsimp only [inputRead]
  split_ifs <;> norm_num [scale] <;> constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω]

def world (enabled : Bool) (e : ℝ) (G : EquationGround Ω Sources)
    (u : Fin 3 → ℝ) (hu : 0 ≤ u) (hub : ∀ i, u i ≤ 5) :
    ConstructedWorld (instance_ enabled e) G where
  world := fun _ h _ ↦ inputRead u h
  causal := {
    joint := (input_measurable u).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (input_measurable u).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨6, by norm_num, fun t _ ↦ by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 6)).mpr
        intro i
        rw [Real.norm_eq_abs]
        change |inputRead u (actionPast t h) i| ≤ 6
        rw [abs_of_nonneg (input_bounds u hu hub _ i).1]
        exact (input_bounds u hu hub (actionPast t h) i).2⟩ }
  nonnegative := fun _ _ _ _ _ i ↦ (input_bounds u hu hub _ i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    simp [instance_, RationalMind.toInstance, data] at hi

def horizon : ℝ≥0 := 1/2

def experiment (enabled : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (s : PhysicalState 3 2 Unit Unit) (u : Fin 3 → ℝ)
    (hu : 0 ≤ u) (hub : ∀ i, u i ≤ 5) : StateExperiment Ω 3 2 Unit Unit Sources where
  mind := instance_ enabled e
  admission := admission enabled he
  ground := G
  completed := hG
  world := world enabled e G u hu hub
  start := ⟨fun _ ↦ s, measurable_const⟩
  start_sq := by
    let := G.probability
    change MemLp (fun _ : Ω ↦ s.val) 2 G.μ
    exact memLp_const _
  horizon := horizon
  radius := 1
  radius_pos := by norm_num
  inputBound := 6
  allow := fun _ _ ↦ 1
  allow_pos := by intros; norm_num
  bound := fun _ ↦ e
  bound_pos := fun _ ↦ he
  amp_bound := by
    intro c z _ _ _
    change (∑ j, (e*(CoholdingCH1.rationalLoading c j:ℝ))^2) ≤ e^2
    rcases c with ij | (i | (iba | il)) <;>
      simp [CoholdingCH1.rationalLoading, apply_ite, sq_nonneg e]

/-- Primitive preparation conditions, not a native-event conclusion. -/
structure InitialZero (s : PhysicalState 3 2 Unit Unit) : Prop where
  activity : mindActivity s.val 0 = 1/10
  maximal : ∀ i, mindActivity s.val i ≤ 1/10
  values : ∀ i b, mindValue s.val i b () = 0

theorem scores (enabled : Bool) (e : ℝ) (z : PhysicalState 3 2 Unit Unit) (c : Bool) (i : Fin 3) :
    (instance_ enabled e).reads.scores c z i =
      mindActivity z.val i+(scale:ℝ)^2*(mindValue z.val i 0 ()+mindValue z.val i 1 ()) := by
  cases c <;> simp [instance_, RationalMind.toInstance, data, CoholdingCH1.data,
    PhysicalNativeReads.scores, RationalMind.readMap, linearRead, physicalReadState,
    Fin.sum_univ_two] <;> ring

theorem guards (e : ℝ) (z : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (instance_ true e).reads.guards true z i =
      min (mindActivity z.val i-1/20)
        (mindActivity z.val i+(scale:ℝ)^2*(mindValue z.val i 0 ()+mindValue z.val i 1 ())-1/20) ∧
    (instance_ true e).reads.guards false z i =
      (if i ≠ 2 then
        mindActivity z.val i+(scale:ℝ)^2*(mindValue z.val i 0 ()+mindValue z.val i 1 ())-1/20
        else -1) := by
  simp [instance_, RationalMind.toInstance, data, CoholdingCH1.data,
    PhysicalNativeReads.guards, RationalMind.readMap, linearRead, physicalReadState,
    Fin.sum_univ_two]
  constructor <;> congr 1 <;> ring

theorem native_initial (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (s : PhysicalState 3 2 Unit Unit)
    (hs : InitialZero s) (u : Fin 3 → ℝ) (hu : 0 ≤ u) (hub : ∀ i, u i ≤ 5)
    (ω : Ω) (c : Bool) :
    ((((experiment true e he G hG s u hu hub).supportHistory ω).native horizon c).search 0).event = some (0,0) := by
  let X := (experiment true e he G hG s u hu hub).supportHistory ω
  let S := X.native horizon c
  have hx : X.state 0 = s.val := physicalGlobal_state_zero X
  have hg : 0 ≤ X.reads.guards c (X.realPath 0) 0 := by
    change 0 ≤ (instance_ true e).reads.guards c (X.realPath 0) 0
    cases c
    · rw [(guards e (X.realPath 0) 0).2]
      change 0 ≤ if (0:Fin 3) ≠ 2 then mindActivity (X.state 0) 0+
        (scale:ℝ)^2*(mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())-1/20 else -1
      rw [hx, hs.activity, hs.values, hs.values]; norm_num
    · rw [(guards e (X.realPath 0) 0).1]
      change 0 ≤ min (mindActivity (X.state 0) 0-1/20)
        (mindActivity (X.state 0) 0+(scale:ℝ)^2*
          (mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())-1/20)
      rw [hx, hs.activity, hs.values, hs.values]; norm_num
  have hm : ∀ i, 0 ≤ X.reads.guards c (X.realPath 0) i →
      X.reads.scores c (X.realPath 0) i ≤ X.reads.scores c (X.realPath 0) 0 := by
    intro i _
    change (instance_ true e).reads.scores c (X.realPath 0) i ≤
      (instance_ true e).reads.scores c (X.realPath 0) 0
    rw [scores, scores]
    change mindActivity (X.state 0) i+(scale:ℝ)^2*
      (mindValue (X.state 0) i 0 ()+mindValue (X.state 0) i 1 ()) ≤
      mindActivity (X.state 0) 0+(scale:ℝ)^2*
      (mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())
    rw [hx, hs.activity, hs.values, hs.values, hs.values, hs.values]
    simpa using hs.maximal i
  have hf := native_search_at_release (S.search 0) 0
    (by rw [S.initial_release]; exact horizon.coe_nonneg)
    (by simpa only [S.initial_release] using hg)
    (by simpa only [S.initial_release] using hm)
    (by intro i _ _; exact Fin.zero_le i)
  simpa only [S.initial_release] using hf

end
end MindFormal.CoholdingCH1.Order
