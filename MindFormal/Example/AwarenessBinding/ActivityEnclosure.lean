import MindFormal.Example.AwarenessBinding.OwnEnclosure
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.AwarenessBinding
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Minimal reflection supplies a strict activity cap from its own innovation.
The argument permits contact with the physical floor. -/
theorem activity_bound (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω)
    (noise : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).driver t.toNNReal xCoord| ≤ epsilon) :
    ∀ t ∈ Icc (0:ℝ) 1,
      ((experiment G hG).supportHistory ω).state t xCoord ≤ 3/4 + 2*epsilon := by
  let R := (experiment G hG).supportHistory ω
  have hs : mindActivity (R.state 0) 0 = 0 := by
    rw [physicalGlobal_state_zero]
    rfl
  have hg : R.data.activity.g = 1/4 := by
    change ((1/4 : ℚ) : ℝ) = 1/4
    norm_num
  intro t ht
  have hc := R.targetConv_le 0 ht.1
  rw [hs, hg] at hc
  have hmax : max (0:ℝ) (1-1/4) = 3/4 := by norm_num
  rw [hmax] at hc
  have hn := R.activity_near_targetConv 0 noise t ht
  change |R.state t xCoord-R.targetConv 0 t| ≤ 2*epsilon at hn
  have hh := (abs_le.mp hn).2
  change R.state t xCoord ≤ 3/4+2*epsilon
  linarith

/-- The actual rational read coefficients, evaluated without unfolding admission. -/
theorem attention_eq (s : PhysicalState 1 1 Unit Unit) :
    mind.reads.attention (physicalReadState 0 s) = s.val xCoord := by
  change linearRead ((1 : ℚ) : ℝ) (fun _ _ ↦ ((0 : ℚ) : ℝ))
    (s.val xCoord, mindValue s.val 0) = s.val xCoord
  rw [linearRead_apply]
  norm_num

theorem output_eq (s : PhysicalState 1 1 Unit Unit) :
    mind.reads.output (physicalReadState 0 s) = s.val xCoord + s.val vCoord := by
  change linearRead ((1 : ℚ) : ℝ) (fun _ _ ↦ ((1 : ℚ) : ℝ))
    (s.val xCoord, mindValue s.val 0) = s.val xCoord + s.val vCoord
  rw [linearRead_apply]
  norm_num [Fin.sum_univ_one, mindValue]

theorem action_guard (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) :
    let R := (experiment G hG).supportHistory ω
    R.reads.guards false (R.realPath t) 0 = R.state t xCoord + R.state t vCoord - 1 := by
  change mind.reads.output (physicalReadState 0 _) - ((1 : ℚ) : ℝ) = _
  rw [output_eq]
  norm_num
  rfl

theorem focus_guard (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) :
    let R := (experiment G hG).supportHistory ω
    R.reads.guards true (R.realPath t) 0 =
      min (R.state t xCoord-1/10) (R.state t xCoord+1) := by
  change min (_-((1/10 : ℚ) : ℝ))
    (mind.reads.attention (physicalReadState 0 _)-((-1 : ℚ) : ℝ)) = _
  rw [attention_eq]
  norm_num
  rfl

/-- D4 has no noise price and inherits the strict activity cap. -/
theorem trace_bound (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω)
    (noise : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).driver t.toNNReal xCoord| ≤ epsilon) :
    ∀ t ∈ Icc (0:ℝ) 1,
      ((experiment G hG).supportHistory ω).state t rCoord ≤ 3/4+2*epsilon := by
  let R := (experiment G hG).supportHistory ω
  have heps := epsilon_pos
  intro t ht
  apply R.trace_le ht.1 le_rfl ?_ ?_ 0 ()
  · intro i l
    rw [physicalGlobal_state_zero]
    change (0:ℝ) ≤ 3/4+2*epsilon
    positivity
  · intro s hs i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact activity_bound G hG ω noise s ⟨hs.1,hs.2.trans ht.2⟩

/-- The complete output stays strictly below its bar, uniformly in the actual pulse. -/
theorem action_guard_neg (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω)
    (noise : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).driver t.toNNReal xCoord| ≤ epsilon)
    (values : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).state t vCoord| ≤ 10*epsilon) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      ((experiment G hG).supportHistory ω).reads.guards false
        (((experiment G hG).supportHistory ω).realPath t) i < 0 := by
  intro t ht i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [action_guard]
  have hx := activity_bound G hG ω noise t ht
  have hv := (abs_le.mp (values t ht)).2
  norm_num [epsilon] at hx hv ⊢
  linarith

/-- Every original native V slot defers through one; no held action is assumed. -/
theorem no_action (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω)
    (noise : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).driver t.toNNReal xCoord| ≤ epsilon)
    (values : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).state t vCoord| ≤ 10*epsilon) :
    ∀ k, ((((experiment G hG).supportHistory ω).native 1 false).search k).event = none := by
  let R := (experiment G hG).supportHistory ω
  have hzero : ((R.native 1 false).search 0).event = none := by
    cases he : ((R.native 1 false).search 0).event with
    | none => rfl
    | some p =>
      have ha := ((R.native 1 false).search 0).attained p.1 p.2 he
      rw [(R.native 1 false).initial_release] at ha
      exact False.elim ((not_lt_of_ge ha.2.2)
        (action_guard_neg G hG ω noise values p.1 ⟨ha.1,ha.2.1⟩ p.2))
  intro k
  exact native_terminal_after (R.native 1 false) 0 k (Nat.zero_le _) hzero

/-- No-V identifies the real strict-past return as one on the entire closed horizon. -/
theorem input_one (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (good : (experiment G hG).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ k, ((((experiment G hG).supportHistory ω).native 1 false).search k).event = none) :
    ∀ t ∈ Icc (0:ℝ) 1, ((experiment G hG).supportHistory ω).input t 0 = 1 := by
  classical
  let : DecidableEq (Fin 1) := fun a b ↦ Classical.propDecidable (a = b)
  let R := (experiment G hG).supportHistory ω
  let D := R.toFinite (1 : ℝ≥0)
  have hf : ((D.observe D.coupledPath false).search 0).event = none := by
    exact (physicalGlobal_native_event R 1 false 0).symm.trans (hn 0)
  have hh := congrArg (fun h : FiniteActionHistory (Fin 1) ↦ h.val 0)
    ((physical_coupled_solution D).2 false)
  simp only [nativeActionHistory, hf] at hh
  intro t ht
  have hp : (actionPast t (D.coupledHistory false).val).val 0 = emptyActionSlot (Fin 1) := by
    simp only [actionPast, hh]
    split_ifs <;> rfl
  have hidx : nextIndex (actionPast t (D.coupledHistory false).val) = 0 :=
    (Nat.find_eq_zero _).mpr (congrArg Prod.snd hp)
  rw [physicalGlobal_input_eq R 1 t ht]
  change (if (experiment G hG).own.data.toPhysicalNoiseData.Good ω then
    inputRead (actionPast (max t 0) (D.coupledHistory false).val) else 0) 0 = 1
  rw [ite_eq_left good, max_eq_left ht.1]
  change (if nextIndex (actionPast t (D.coupledHistory false).val) = 0 then 1 else 2) = 1
  rw [ite_eq_left hidx]

/-- The complete singleton input retains the changing learned link and focus pulse. -/
theorem transformed_input (s : MindState (Fin 1) 1 Unit Unit) (u q : Fin 1 → ℝ) :
    assembledInputs (canonicalPresenceData mind.drift) u q s 0 =
      max (drive (u 0) (q 0) (mindValue s 0) + s wCoord*s xCoord) 0 := by
  change max (drive (u 0) (q 0) (mindValue s 0) +
    (∑ l : Unit, ((0 : ℚ) : ℝ)*mindTrace s 0 l) +
    ∑ j : Fin 1, mindRelation s 0 j*mindActivity s j) 0 = _
  norm_num [Fin.sum_univ_one, mindRelation, mindActivity]

theorem transformed_near_one (s : MindState (Fin 1) 1 Unit Unit)
    (hb : InCorridorBox 0 1 1 (10*epsilon) (10*epsilon) s)
    (u q : Fin 1 → ℝ) (hu : u 0 = 1) (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) :
    |assembledInputs (canonicalPresenceData mind.drift) u q s 0 - 1| ≤ 12*epsilon := by
  have heps := epsilon_pos
  have hx0 : 0 ≤ s xCoord ∧ s xCoord ≤ 1 := hb.1 0
  have hx : |s xCoord| ≤ 1 := abs_le.mpr ⟨by linarith [hx0.1], hx0.2⟩
  have hw : |s wCoord| ≤ 10*epsilon := by simpa [mindRelation] using hb.2.2.1 0 0
  have hd := drive_bounds (by norm_num : (0:ℝ) ≤ 1) (hq 0) (mindValue s 0)
  have hmul := mul_le_mul hw hx (abs_nonneg _) (by positivity : (0:ℝ) ≤ 10*epsilon)
  have hraw : |drive 1 (q 0) (mindValue s 0)+s wCoord*s xCoord-1| ≤ 12*epsilon := by
    have hsum := abs_add_le (drive 1 (q 0) (mindValue s 0)-1) (s wCoord*s xCoord)
    rw [abs_mul] at hsum
    have hd0 : 0 ≤ drive 1 (q 0) (mindValue s 0)-1 := by linarith [hd.1]
    rw [abs_of_nonneg hd0] at hsum
    have heq : drive 1 (q 0) (mindValue s 0)+s wCoord*s xCoord-1 =
        (drive 1 (q 0) (mindValue s 0)-1)+s wCoord*s xCoord := by ring
    rw [heq]
    linarith [hd.2]
  rw [transformed_input, hu]
  calc |max (drive 1 (q 0) (mindValue s 0)+s wCoord*s xCoord) 0-1|
      = |max (drive 1 (q 0) (mindValue s 0)+s wCoord*s xCoord) 0-max 1 0| := by norm_num
    _ ≤ |drive 1 (q 0) (mindValue s 0)+s wCoord*s xCoord-1| :=
      abs_max_sub_max_le_abs _ _ 0
    _ ≤ 12*epsilon := hraw

theorem target_near_quarter (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ)
    (hb : InCorridorBox 0 1 1 (10*epsilon) (10*epsilon)
      (((experiment G hG).supportHistory ω).state t))
    (hu : ((experiment G hG).supportHistory ω).input t 0 = 1) :
    |((experiment G hG).supportHistory ω).target 0 t - 1/4| ≤ 12*epsilon := by
  let R := (experiment G hG).supportHistory ω
  let J := assembledInputs (canonicalPresenceData mind.drift) (R.input t) (R.pulse t) (R.state t)
  have hn (i : Fin 1) : 0 ≤ J i :=
    (canonicalPresenceData mind.drift).transform.nonneg _
  have h := normalizedTarget_lipschitz (g := (1/4:ℝ)) (by norm_num : (0:ℝ) < 1)
    J (fun _ ↦ 1) hn (fun _ ↦ by norm_num) 0
  have hbar : normalizedTarget (1:ℝ) (1/4) (fun _ : Fin 1 ↦ 1) 0 = 1/4 := by
    norm_num [normalizedTarget,pool,Fin.sum_univ_one]
  rw [hbar] at h
  norm_num only [one_div,inv_one,one_mul,Fin.sum_univ_one] at h
  have ht : |J 0-1| ≤ 12*epsilon :=
    transformed_near_one (R.state t) hb (R.input t) (R.pulse t) hu (R.pulse_mem t)
  have hσ : R.data.activity.σ = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
  have hg : R.data.activity.g = 1/4 := by change ((1/4 : ℚ) : ℝ) = 1/4; norm_num
  change |normalizedTarget R.data.activity.σ R.data.activity.g J 0-1/4| ≤ _
  rw [hσ,hg]
  exact h.trans ht

/-- W1 is an activity comparison, not a frozen-writer actual run. -/
def reference (t : ℝ) : ℝ := (1-Real.exp (-t))/4

theorem constant_convolution (c t : ℝ) :
    expConv 1 0 (fun _ ↦ c) t = c*(1-Real.exp (-t)) := by
  rw [expConv_eq]
  simp only [mul_zero,zero_add,one_mul,neg_mul]
  rw [intervalIntegral.integral_mul_const]
  have hk := expKernel_integral (by norm_num : (0:ℝ) < 1) t
  simp only [one_mul,neg_mul] at hk
  rw [hk]
  ring

/-- Full nonlinear target error plus the original reflected innovation. -/
theorem activity_near_reference (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω)
    (noise : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).driver t.toNNReal xCoord| ≤ epsilon)
    (targets : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).target 0 t-1/4| ≤ 12*epsilon) :
    ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).state t xCoord-reference t| ≤ 16*epsilon := by
  let R := (experiment G hG).supportHistory ω
  have heps := epsilon_pos
  have hν : R.data.activity.ν = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
  have hs : mindActivity (R.state 0) 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  intro t ht
  have hTi := R.target_integrable 0 ht.1
  have hc := expConv_sub_le (ν := 1) (x₀ := 0) (xb₀ := 0) (d₀ := 0)
    (by norm_num) ht.1 hTi (intervalIntegrable_const (c := (1/4:ℝ))) (by norm_num)
  have hi : (∫ w in (0:ℝ)..t, Real.exp (-1*(t-w))*|R.target 0 w-1/4|) ≤
      ∫ w in (0:ℝ)..t, Real.exp (-1*(t-w))*(12*epsilon) := by
    apply intervalIntegral.integral_mono_on ht.1
    · exact (hTi.sub intervalIntegrable_const).abs.continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous fun w : ℝ ↦
        Real.exp (-1*(t-w))*(12*epsilon)).intervalIntegrable _ _
    · intro w hw
      exact mul_le_mul_of_nonneg_left (targets w ⟨hw.1,hw.2.trans ht.2⟩)
        (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hi
  have hk := expKernel_integral (by norm_num : (0:ℝ) < 1) t
  simp only [one_mul] at hk
  rw [hk] at hi
  have hmass : (1-Real.exp (-1*t))*(12*epsilon) ≤ 12*epsilon := by
    nlinarith [Real.exp_pos (-1*t)]
  have hconv : |R.targetConv 0 t-reference t| ≤ 12*epsilon := by
    change |expConv R.data.activity.ν (mindActivity (R.state 0) 0) (R.target 0) t-
      reference t| ≤ _
    rw [hν,hs]
    rw [constant_convolution] at hc
    change |expConv 1 0 (R.target 0) t-(1/4:ℝ)*(1-Real.exp (-t))| ≤ _ at hc
    have href : (1/4:ℝ)*(1-Real.exp (-t)) = reference t := by unfold reference; ring
    rw [href] at hc
    simp only [zero_add,one_mul] at hc
    exact hc.trans (hi.trans hmass)
  have hnoise := R.activity_near_targetConv 0 noise t ht
  change |R.state t xCoord-R.targetConv 0 t| ≤ 2*epsilon at hnoise
  exact (abs_sub_le (R.state t xCoord) (R.targetConv 0 t) (reference t)).trans
    ((add_le_add hnoise hconv).trans (by linarith))

theorem reference_early {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/4)) : reference t ≤ 1/16 := by
  have h := Real.add_one_le_exp (-t)
  unfold reference
  linarith [ht.2]

theorem reference_late : 3/20 < reference 1 := by
  have he : (5/2:ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  have hp := Real.exp_pos (1:ℝ)
  have hn : Real.exp (-1:ℝ) < 2/5 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_lt_iff₀ hp).mpr
    linarith
  unfold reference
  linarith

/-- An actual native first IV, with awareness binding and its real attention above bar. -/
theorem first_focus (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω)
    (approximation : ∀ t ∈ Icc (0:ℝ) 1,
      |((experiment G hG).supportHistory ω).state t xCoord-reference t| ≤ 16*epsilon) :
    ∃ t ∈ Ioo (1/4:ℝ) 1,
      ((((experiment G hG).supportHistory ω).native 1 true).search 0).event = some (t,0) ∧
      ((experiment G hG).supportHistory ω).state t xCoord = 1/10 ∧
      mind.reads.attention (physicalReadState 0
        (((experiment G hG).supportHistory ω).realPath t)) = 1/10 ∧
      (∀ s ∈ Ico (0:ℝ) t, ((experiment G hG).supportHistory ω).state s xCoord < 1/10) ∧
      (∀ s ∈ Icc (0:ℝ) (1/4), ((experiment G hG).supportHistory ω).state s xCoord < 1/10) := by
  let R := (experiment G hG).supportHistory ω
  let search := (R.native 1 true).search 0
  have hearly : ∀ s ∈ Icc (0:ℝ) (1/4), R.state s xCoord < 1/10 := by
    intro s hs
    have ha := (abs_le.mp (approximation s ⟨hs.1,by linarith [hs.2]⟩)).2
    have hr := reference_early hs
    norm_num [epsilon] at ha ⊢
    linarith
  have hlate : (1/10:ℝ) < R.state 1 xCoord := by
    have ha := (abs_le.mp (approximation 1 ⟨by norm_num,le_rfl⟩)).1
    have hr := reference_late
    norm_num [epsilon] at ha ⊢
    linarith
  have hqual : 0 ≤ R.reads.guards true (R.realPath 1) 0 := by
    rw [focus_guard]
    exact le_min (by linarith) (by linarith)
  obtain ⟨t,i,he,ht⟩ := native_qualified_by search
    (show 1 ∈ Icc ((R.native 1 true).release 0) 1 from
      ⟨by rw [(R.native 1 true).initial_release]; norm_num,le_rfl⟩) 0 hqual
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hstart : ∀ j, R.reads.guards true
      (R.realPath ((R.native 1 true).release 0)) j < 0 := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [(R.native 1 true).initial_release, focus_guard]
    exact (min_le_left _ _).trans_lt (by linarith [hearly 0 ⟨le_rfl,by norm_num⟩])
  have hc := (native_guard_contact search 0 he hstart).1
  rw [focus_guard] at hc
  have hmin : min (R.state t xCoord-1/10) (R.state t xCoord+1) =
      R.state t xCoord-1/10 := min_eq_left (by linarith)
  rw [hmin] at hc
  have hx : R.state t xCoord = 1/10 := by linarith
  have ha := search.attained t 0 he
  rw [(R.native 1 true).initial_release] at ha
  have htl : (1/4:ℝ) < t := by
    by_contra h
    have hh := hearly t ⟨ha.1,le_of_not_gt h⟩
    linarith
  have htr : t < 1 := by
    apply lt_of_le_of_ne ht
    intro h
    rw [h] at hx
    linarith
  refine ⟨t,⟨htl,htr⟩,he,hx,?_,?_,hearly⟩
  · rw [attention_eq]
    exact hx
  · intro s hs
    have hn := search.earliest t 0 he s
      (by rw [(R.native 1 true).initial_release]; exact hs.1) hs.2 0
    rw [focus_guard,min_eq_left (by linarith)] at hn
    linarith

end
end MindFormal.AwarenessBinding
