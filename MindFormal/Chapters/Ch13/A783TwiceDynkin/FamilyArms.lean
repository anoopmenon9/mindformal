import MindFormal.Chapters.Ch13.A783TwiceDynkin.General
import MindFormal.Chapters.Ch13.A783TwiceDynkin.FamilyMind
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! **The family's three input arms at two centers.** The receiver's input is `u⁰ - 1/5, u⁰,
u⁰ + 1/5`: at `u⁰ = 2` every arm's target is above the floor (`J_* = 1`); at `u⁰ = 9/10` only the
upper arm's target is (`J - h < J < J_* < J + h`). The arms share the entering state, the noise and
the functions; near the entering state every activity and trace is positive, the receiver's raw
input is positive and the primary content's is negative, so the receiver's transformed input moves
exactly by the arm's offset. Both reads are constant below their bars: no focus and no action is
ever recorded. -/

namespace MindFormal.A783TwiceDynkin.Family
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

/-- **No record while every guard is negative on every physical state.** -/
theorem record_empty {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A] {N n : A → ℕ}
    {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹_›} {r : ObservedContinuation μ ℱ A N n V Λ J} (a : A) (c : Bool)
    (hguard : ∀ x : PhysicalState (N a) (n a) (V a) (Λ a), ∀ i,
      (r.member a).reads.guards c x i < 0) (H : ℝ≥0) (ω : Ω) (k : ℕ) :
    (r.records H ω a c).val.val k = emptyActionSlot (Fin (N a)) := by
  rw [r.native_record_slot]
  cases he : (r.nativeSearch H ω a c k).event with
  | none => rfl
  | some p =>
    exfalso
    have ht := (r.nativeSearch H ω a c k).attained p.1 p.2 he
    have h0 : 0 ≤ p.1 := (r.release a ω c).coe_nonneg.trans ((le_max_right _ _).trans ht.1)
    have hg := ht.2.2
    simp only [ObservedContinuation.nativeGuard] at hg
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨h0, ht.2.1⟩] at hg
    exact absurd hg (not_le.mpr (hguard _ p.2))

theorem readMap_zero (z : NativeReadState 1 Unit) :
    RationalMind.readMap (n := 1) (T := Unit) 0 (fun _ _ ↦ 0) z = 0 := by
  simp [RationalMind.readMap, linearRead_apply]

/-- Both reads of the family's mind are below their bars on every physical state. -/
theorem guards_neg (e : ℝ) (c : Bool) (x : PhysicalState 2 1 Unit Unit) (i : Fin 2) :
    (mind e).reads.guards c x i < 0 := by
  change (if c then min (mindActivity x.val i - (data.awarenessBar : ℝ))
      (RationalMind.readMap (n := 1) (T := Unit) 0 (fun _ _ ↦ 0) (physicalReadState i x) -
        (data.attentionBar : ℝ))
    else if data.outputs i then
      RationalMind.readMap (n := 1) (T := Unit) 0 (fun _ _ ↦ 0) (physicalReadState i x) -
        (data.actionBar : ℝ) else -1) < 0
  simp only [readMap_zero]
  cases c
  · simp [data]
  · simp only [ite_true]
    exact (min_le_right _ _).trans_lt (by simp [data])

/-- The center of the receiver's input: `9/10` straddles the floor, `2` lies above it. -/
def center (s : Bool) : ℝ := if s then 9 / 10 else 2

/-- The receiver's input in arm `i`. -/
def armU (s : Bool) (i : Fin 3) : ℝ := center s + armShift (1 / 5) i

theorem armU_ge (s : Bool) (i : Fin 3) : 7 / 10 ≤ armU s i := by
  have := ForecastSetting.armShift_ge (1 / 5 : ℝ) (by norm_num) i
  unfold armU center
  split_ifs <;> linarith

theorem armU_nonneg (s : Bool) (i : Fin 3) : 0 ≤ armU s i := by
  linarith [armU_ge s i]

/-- The radius of the local region around the entering state. -/
def radius : ℝ≥0 := ⟨1 / 100, by norm_num⟩

theorem coord_near {x : State} (hx : x ∈ Metric.closedBall start radius) (c : Coord) :
    |x c - start c| ≤ 1 / 100 := by
  have h := (norm_le_pi_norm (x - start) c).trans (mem_closedBall_iff_norm.mp hx)
  rw [Real.norm_eq_abs] at h
  exact h

theorem region_physical {x : State} (hx : x ∈ Metric.closedBall start radius) :
    PhysicalMindState x := by
  refine ⟨fun i ↦ ?_, fun i l ↦ ?_⟩
  · have := abs_le.mp (coord_near hx (.inr (.inl i)))
    change 0 ≤ x (.inr (.inl i))
    have hs : start (.inr (.inl i)) = 1 / 2 := rfl
    linarith [this.1]
  · have := abs_le.mp (coord_near hx (.inr (.inr (.inr (i, l)))))
    change 0 ≤ x (.inr (.inr (.inr (i, l))))
    have hs : start (.inr (.inr (.inr (i, l)))) = 1 / 2 := rfl
    linarith [this.1]

/-- The transformed inputs of the family's mind. -/
theorem inputs_eq (e : ℝ) (u q : Fin 2 → ℝ) (x : State) (i : Fin 2) :
    assembledInputs (mind e).drift u q x i =
      max (u i + q i + ∑ j, mindRelation x i j * mindActivity x j) 0 := by
  simp [assembledInputs, rawInput, mind, RationalMind.toInstance, EquationInstance.drift, data,
    positivePartTransform, oneContentDriftData]

/-- The declared bounded forecast read: the forecast `r₀ v₀ + r₁ v₁` clipped to `[-10, 10]`. -/
def read (x : State) : ℝ := max (-10) (min (forecast (fun _ ↦ 1) () () x) 10)

theorem read_continuous : Continuous read :=
  continuous_const.max ((forecast_contDiff (N := 2) (fun _ ↦ (1 : ℝ)) () ()).continuous.min
    continuous_const)

theorem read_eq {x : State} (hx : x ∈ Metric.closedBall start radius) :
    read x = forecast (fun _ ↦ 1) () () x := by
  have hb : ∀ c, |x c - start c| ≤ 1 / 100 := coord_near hx
  have r0 := abs_le.mp (hb (.inr (.inr (.inr (0, ())))))
  have r1 := abs_le.mp (hb (.inr (.inr (.inr (1, ())))))
  have v0 := abs_le.mp (hb (.inr (.inr (.inl (0, 0, ())))))
  have v1 := abs_le.mp (hb (.inr (.inr (.inl (1, 0, ())))))
  have hs : ∀ i, start (.inr (.inr (.inr (i, ())))) = 1 / 2 := fun _ ↦ rfl
  have hv : ∀ i, start (.inr (.inr (.inl (i, 0, ())))) = 1 := fun _ ↦ rfl
  simp only [hs, hv] at r0 r1 v0 v1
  have hf : forecast (fun _ ↦ (1 : ℝ)) () () x = x (.inr (.inr (.inr (0, ())))) *
      x (.inr (.inr (.inl (0, 0, ())))) + x (.inr (.inr (.inr (1, ())))) *
        x (.inr (.inr (.inl (1, 0, ())))) := by
    simp [forecast, projValue, mindTrace, mindValue, Fin.sum_univ_two]
  have h1 : forecast (fun _ ↦ (1 : ℝ)) () () x ≤ 10 := by rw [hf]; nlinarith
  have h2 : -10 ≤ forecast (fun _ ↦ (1 : ℝ)) () () x := by rw [hf]; nlinarith
  rw [read, min_eq_left h1, max_eq_right h2]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {e : ℝ} (he : 0 < e)

/-- **The family's arm experiments**: center `s`, arm `i`. -/
abbrev arm (s : Bool) (i : Fin 3) := experiment hB hnull he (armU_nonneg s i)

/-- The common preparation: every arm's path at zero is the entering state. -/
def prep : Set Ω := {ω | ∀ s i, (arm hB hnull he s i).observed.path () 0 ω = start}

theorem prep_measurable : MeasurableSet[ℱ 0] (prep hB hnull he) := by
  have : prep hB hnull he = ⋂ s, ⋂ i, (arm hB hnull he s i).observed.path () 0 ⁻¹' {start} := by
    ext ω
    simp [prep]
  rw [this]
  exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun i ↦
    ((arm hB hnull he s i).observed.adapted () 0).measurable (measurableSet_singleton start)

/-- **The preparation has full probability.** -/
theorem prep_full : μ (prep hB hnull he) = 1 := by
  have h : ∀ᵐ ω ∂μ, ∀ s i, (arm hB hnull he s i).observed.path () 0 ω = start := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro i
    exact experiment_initial hB hnull he (armU_nonneg s i)
  have hm : MeasurableSet (prep hB hnull he) := ℱ.le 0 _ (prep_measurable hB hnull he)
  rw [← measure_univ (μ := μ)]
  exact (ae_iff_measure_eq hm.nullMeasurableSet).mp h

/-- The local protocol of each arm after the start. -/
def protocol (s : Bool) (i : Fin 3) : Protocol (arm hB hnull he s i) () 0 1 where
  input := armInput (armU s i)
  input_nonneg := armInput_nonneg (armU_nonneg s i)
  input_const _ _ _ _ _ := rfl
  mode := 0
  mode_binary _ := by simp
  P := prep hB hnull he
  P_measurable := prep_measurable hB hnull he
  K := {start}
  U := Metric.closedBall start radius
  δ := radius
  δ_pos := by change (0 : ℝ) < 1 / 100; norm_num
  K_compact := isCompact_singleton
  U_compact := isCompact_closedBall _ _
  margin x hx y hy := by
    rw [mem_singleton_iff] at hx
    subst hx
    exact hy
  physical _ hx := region_physical hx
  guard x _ k := guards_neg e true x k
  prep_state ω hω := hω s i
  prep_pulse ω _ t _ _ := by
    funext k
    have hslot := record_empty (r := (arm hB hnull he s i).observed) () true
      (fun x k ↦ guards_neg e true x k) 0 ω
    simp only [residualPulse, historyPulse, hslot, emptyActionSlot, reduceCtorEq, false_and,
      exists_false, ite_false, Pi.zero_apply]
    have : ¬ ((t : ℝ) < (((arm hB hnull he s i).observed.pulseRemaining () ω k : ℝ≥0) : ℝ)) := by
      rw [experiment_pulse]
      exact not_lt.mpr t.coe_nonneg
    simp [this]

theorem raw_pos (s : Bool) (i : Fin 3) {x : State} (hx : x ∈ Metric.closedBall start radius) :
    0 < armU s i + 0 + ∑ j, mindRelation x 0 j * mindActivity x j := by
  have hb : ∀ c, |x c - start c| ≤ 1 / 100 := coord_near hx
  have w0 := abs_le.mp (hb (.inl (0, 0)))
  have w1 := abs_le.mp (hb (.inl (0, 1)))
  have x0 := abs_le.mp (hb (.inr (.inl 0)))
  have x1 := abs_le.mp (hb (.inr (.inl 1)))
  have hw : ∀ j, start (.inl (0, j)) = 0 := fun j ↦ by fin_cases j <;> rfl
  have ha : ∀ j, start (.inr (.inl j)) = 1 / 2 := fun _ ↦ rfl
  simp only [hw, ha] at w0 w1 x0 x1
  have := armU_ge s i
  simp only [Fin.sum_univ_two, mindRelation, mindActivity]
  nlinarith

theorem arm_member (s : Bool) (i : Fin 3) : (arm hB hnull he s i).observed.member () = mind e :=
  rfl

theorem arm_cov (s : Bool) (i : Fin 3) (x : State) :
    (protocol hB hnull he s i).cov x = (protocol hB hnull he s 1).cov x := by
  funext k l
  simp only [Protocol.cov, arm_member]
  rfl

theorem arm_nonprimary : (0 : Fin 2) ∉ (mind e).primary := by
  simp [mind, RationalMind.toInstance, data]

theorem arm_presence : (mind e).presence = fun r ↦ r () := by
  funext r
  simp [mind, RationalMind.toInstance, data]

theorem arm_rate : 0 < (mind e).rate () := by
  simp [mind, RationalMind.toInstance, data]

theorem arm_response (z : Fin 1 → ℝ) : ∑ b, (fun _ ↦ (1 : ℝ)) b * ((mind e).η b *
    (mind e).response z b) = 1 * ∑ b, (fun _ ↦ (1 : ℝ)) b * z b := by
  simp [mind, RationalMind.toInstance, data]

theorem arm_shift (s : Bool) (i : Fin 3) {x : State} (hx : x ∈ Metric.closedBall start radius) :
    assembledInputs (mind e).drift (armInput (armU s i)) 0 x 0 =
      assembledInputs (mind e).drift (armInput (armU s 1)) 0 x 0 + armShift (1 / 5) i := by
  rw [inputs_eq, inputs_eq]
  have h1 := raw_pos s i hx
  have h2 := raw_pos s 1 hx
  simp only [armInput, Matrix.cons_val_zero, Pi.zero_apply] at h1 h2 ⊢
  rw [max_eq_left h1.le, max_eq_left h2.le]
  simp only [armU, armShift, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem arm_face {x : State} (hx : x ∈ Metric.closedBall start radius) (j : Fin 2) :
    mindActivity x j ≠ 0 := by
  have := abs_le.mp (coord_near hx (.inr (.inl j)))
  have hs : start (.inr (.inl j)) = 1 / 2 := rfl
  change x (.inr (.inl j)) ≠ 0
  rw [hs] at this
  intro hj
  rw [hj] at this
  linarith [this.1]

theorem set_nonprimary (s : Bool) :
    (0 : Fin 2) ∉ ((arm hB hnull he s 1).observed.member ()).primary := by
  rw [arm_member]; exact arm_nonprimary

theorem set_presence (s : Bool) :
    ((arm hB hnull he s 1).observed.member ()).presence = fun r ↦ r () := by
  rw [arm_member]; exact arm_presence

theorem set_rate (s : Bool) : 0 < ((arm hB hnull he s 1).observed.member ()).rate () := by
  rw [arm_member]; exact arm_rate

theorem set_response (s : Bool) (z : Fin 1 → ℝ) :
    ∑ b, (fun _ ↦ (1 : ℝ)) b * (((arm hB hnull he s 1).observed.member ()).η b *
      ((arm hB hnull he s 1).observed.member ()).response z b) =
      1 * ∑ b, (fun _ ↦ (1 : ℝ)) b * z b := by
  rw [arm_member]; exact arm_response z

theorem set_shift (s : Bool) (i : Fin 3) {x : State} (hx : x ∈ Metric.closedBall start radius) :
    assembledInputs ((arm hB hnull he s 1).observed.member ()).drift (armInput (armU s i)) 0 x 0 =
      assembledInputs ((arm hB hnull he s 1).observed.member ()).drift (armInput (armU s 1)) 0
        x 0 + armShift (1 / 5) i := by
  rw [arm_member]; exact arm_shift s i hx

theorem armInput_one (u : ℝ) : armInput u 1 = 0 := rfl

theorem set_off (s : Bool) (i : Fin 3) (j : Fin 2) (hj : j ≠ 0) :
    (protocol hB hnull he s i).input j = (protocol hB hnull he s 1).input j := by
  fin_cases j
  · exact absurd rfl hj
  · change armInput (armU s i) 1 = armInput (armU s 1) 1
    rw [armInput_one, armInput_one]

theorem protocol_P (s : Bool) (i : Fin 3) : (protocol hB hnull he s i).P = prep hB hnull he :=
  rfl

theorem protocol_U (s : Bool) (i : Fin 3) :
    (protocol hB hnull he s i).U = Metric.closedBall start radius := rfl

theorem protocol_mode (s : Bool) (i : Fin 3) : (protocol hB hnull he s i).mode = 0 := rfl

/-- **The shared setting of the three arms at center `s`.** -/
def setting (s : Bool) : ForecastSetting (fun i ↦ arm hB hnull he s i) () 0 1 where
  Q i := protocol hB hnull he s i
  m_pos := one_pos
  floor i := experiment_floor hB hnull he _
  mind i := (arm_member hB hnull he s i).trans (arm_member hB hnull he s 1).symm
  prep i := (protocol_P hB hnull he s i).trans (protocol_P hB hnull he s 1).symm
  region i := (protocol_U hB hnull he s i).trans (protocol_U hB hnull he s 1).symm
  mode i := (protocol_mode hB hnull he s i).trans (protocol_mode hB hnull he s 1).symm
  history i ω hω := by
    rw [protocol_P] at hω
    exact (hω s i).trans (hω s 1).symm
  covariance i x _ := arm_cov hB hnull he s i x
  ch := 0
  nonprimary := set_nonprimary hB hnull he s
  off i j hj := set_off hB hnull he s i j hj
  h := 1 / 5
  h_pos := by norm_num
  shift i x hx := set_shift hB hnull he s i hx
  l₀ := ()
  presence := set_presence hB hnull he s
  rate_pos := set_rate hB hnull he s
  τv := ()
  ℓ := fun _ ↦ 1
  ηs := 1
  ηs_pos := one_pos
  response z := set_response hB hnull he s z
  read := read
  read_measurable := read_continuous.measurable
  read_bounded := ⟨10, fun x ↦ abs_le.mpr ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_right _ _)⟩⟩
  read_eq x hx := read_eq hx
  face x hx j hj := absurd hj (arm_face hx j)

theorem start_mem : start ∈ Metric.closedBall start radius :=
  Metric.mem_closedBall_self radius.coe_nonneg

/-- **The family's arm coefficient at the entering state**: `(3/2) (T(J + z) - T(J))`, with
`T(J) = [J/(1 + J) - 1/2]₊`; the primary content's target is zero in every arm. -/
theorem coef_start (s : Bool) (i : Fin 3) :
    (setting hB hnull he s).coef i start = 3 / 2 *
      (max (armU s i / (1 + armU s i) - 1 / 2) 0 - max (center s / (1 + center s) - 1 / 2) 0) := by
  rw [ForecastSetting.coef_targets _ i start_mem]
  change (data.ν : ℝ) * ((data.rate () : ℝ) * (1 + 1 * ∑ k, mindTrace start k () ^ 2)) *
      ∑ j, projValue (fun _ ↦ 1) () start j *
        (normalizedTarget (data.σ : ℝ) (data.g : ℝ)
          (assembledInputs (mind e).drift (armInput (armU s i)) 0 start) j -
          normalizedTarget (data.σ : ℝ) (data.g : ℝ)
            (assembledInputs (mind e).drift (armInput (armU s 1)) 0 start) j) = _
  have hJ : ∀ u, assembledInputs (mind e).drift (armInput u) 0 start = ![max u 0, 0] := by
    intro u
    funext j
    rw [inputs_eq]
    fin_cases j
    · simp [armInput, mindRelation, mindActivity, start]
    · simp [armInput, mindRelation, mindActivity, start]
  rw [hJ, hJ]
  have hu := armU_nonneg s i
  have hc : armU s 1 = center s := by simp [armU, armShift]
  rw [hc, max_eq_left hu, max_eq_left (by rw [← hc]; exact armU_nonneg s 1)]
  have hν : (data.ν : ℝ) = 1 := by norm_num [data]
  have hr : (data.rate () : ℝ) = 1 := by norm_num [data]
  have hS : ∑ k, mindTrace start k () ^ 2 = 1 / 2 := by
    simp [mindTrace, start]
    norm_num
  have hw : ∀ j, projValue (fun _ ↦ (1 : ℝ)) () start j = 1 := fun j ↦ by
    simp [projValue, mindValue, start]
  have hT1 : ∀ v : ℝ, 0 ≤ v →
      normalizedTarget (data.σ : ℝ) (data.g : ℝ) ![v, 0] 1 = 0 := fun v hv ↦ by
    have hp : 0 < (data.σ : ℝ) + (v + 0) := by norm_num [data]; linarith
    simp only [normalizedTarget, pool, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_div, zero_sub]
    exact max_eq_right (by norm_num [data])
  have hT0 : ∀ v : ℝ, normalizedTarget (data.σ : ℝ) (data.g : ℝ) ![v, 0] 0 =
      max (v / (1 + v) - 1 / 2) 0 := fun v ↦ by
    simp only [normalizedTarget, pool, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    norm_num [data]
  rw [hν, hr, hS, Fin.sum_univ_two, hw, hw, hT0, hT0, hT1 _ hu,
    hT1 _ (by rw [← hc]; exact armU_nonneg s 1)]
  ring

end
end MindFormal.A783TwiceDynkin.Family
