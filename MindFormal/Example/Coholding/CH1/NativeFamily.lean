import MindFormal.Equations.RationalMind
import MindFormal.Example.PageFunctions
import MindFormal.Run.AccessibleOutcome.Coordinates
import MindFormal.Run.SupportHistory
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.FiniteReference.Native
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1.9's complete two-value primitive instance. The nonlinear bounded
value drive and full residual gain replace only those two fields of the
finite rational admission; every original scalar innovation remains. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Sources := AccessibleOutcome.Noisy 3 2 Unit
abbrev Coord := CoordinateIndex (Fin 3) 2 Unit Unit
abbrev State := MindState (Fin 3) 2 Unit Unit
abbrev Values := Fin 2 → Unit → ℝ

def initialQ (joint : Bool) (ε : ℚ) : Coord → ℚ
  | .inl (i,j) => if i = 2 then if j = 2 then 1/10 else ε else 0
  | .inr (.inl i) => if joint = true ∨ i = 0 then 1/10 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => if joint = true ∨ i = 0 then 1/10 else 0

def rationalLoading : Coord → Sources → ℚ
  | .inl ij, j => if j = .inl ij then 1 else 0
  | .inr (.inl i), j => if j = .inr (.inl i) then 1 else 0
  | .inr (.inr (.inl iba)), j => if j = .inr (.inr iba) then 1 else 0
  | .inr (.inr (.inr _)), _ => 0

def data (joint : Bool) (ε : ℚ) : RationalMind 3 2 Unit Unit Sources where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := ε/6
  β := 1/2
  η := ![1,2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := ε^2
  residue := fun _ ↦ ε^2
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b = 0 then 1 else if i = 0 then 2 else 3
  response := fun a b ↦ if a = b then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := {0,1}
  primary := {0,1}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ ε^2
  outputActivity := 1
  outputValue := fun _ _ ↦ ε^2
  outputs := fun i ↦ decide (i ≠ 2)
  awarenessBar := 1/20
  attentionBar := 1/20
  actionBar := 1/20
  pause := fun _ ↦ 1
  loading := rationalLoading
  start := initialQ joint ε
  schedule := []

theorem data_admissible (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100) :
    (data joint ε).Admissible := by
  constructor
  · simp [data]
  · intro t; cases t; simp [data]
  · simp [data]
  · intro l; cases l; simp [data]
  · norm_num [data]
  · norm_num [data]
  · change 0 < ε/6; positivity
  · change ε/6 < 1; linarith
  · norm_num [data]
  · norm_num [data]
  · norm_num
  · intro b; fin_cases b <;> norm_num [data]
  · intro t; norm_num [data]
  · intro t t' _; exact Subsingleton.elim _ _
  · intro l; norm_num [data]
  · intro l l' _; exact Subsingleton.elim _ _
  · norm_num [data]
  · change 0 < ε^2; positivity
  · intro l; norm_num [data]
  · intro b i; simp only [data]; split_ifs <;> norm_num
  · norm_num [data]
  · intro t b; norm_num [data]
  · norm_num [data]
  · exact Set.Subset.rfl
  · norm_num [data]
  · norm_num [data]
  · norm_num [data]
  · intro c; norm_num [data]
  · intro i; exact ⟨.inr (.inl i),by simp [data,rationalLoading]⟩
  · intro i j; exact ⟨.inl (i,j),by simp [data,rationalLoading]⟩
  · intro i t; exact ⟨0,.inr (.inr (i,0,t)),by simp [data,rationalLoading]⟩
  · intros; rfl

def drive (ε : ℚ) (u q : ℝ) (v : Values) : ℝ :=
  u+(ε:ℝ)^2*q+(ε:ℝ)^2*Saturation.ratio u*
    (Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ()))

def gain (z : Unit → Fin 2 → ℝ) : ℝ :=
  1+Saturation.ratio (|z () 0|+|z () 1|)

def mind (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100) (e : ℝ) :
    EquationInstance 3 2 Unit Unit Sources :=
  { (data joint ε).toInstance (data_admissible joint ε hε hs) e with
    drive := drive ε
    gain := gain }

theorem drive_regular (ε : ℚ) : LipschitzOnBalls
    (fun p : ℝ × ℝ × Values ↦ drive ε p.1 p.2.1 p.2.2)
    {p | 0 ≤ p.1 ∧ p.2.1 ∈ ({0,1} : Set ℝ)} :=
  PageFamily.drive_regular ((ε:ℝ)^2)

theorem drive_branch_regular (ε : ℚ) (q : ℝ) : LipschitzOnBalls
    (fun p : ℝ × Values ↦ drive ε p.1 q p.2) {p | 0 ≤ p.1} :=
  PageFamily.drive_branch_regular ((ε:ℝ)^2) q

theorem drive_bounds (ε : ℚ) {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v : Values) : u ≤ drive ε u q v ∧ drive ε u q v ≤ u+3*(ε:ℝ)^2 := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hr := Saturation.ratio_bounds hu
  have h0 := Saturation.ratio_bounds (abs_nonneg (v 0 ()))
  have h1 := Saturation.ratio_bounds (abs_nonneg (v 1 ()))
  have hv : 0 ≤ Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ()) ∧
      Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ()) ≤ 2 := by
    dsimp [Saturation.magnitude]; constructor <;> linarith
  have hp := mul_le_mul hr.2.le hv.2 hv.1 (by norm_num : (0:ℝ) ≤ 1)
  have hn := mul_nonneg hr.1 hv.1
  dsimp [drive]
  constructor <;> nlinarith [sq_nonneg (ε:ℝ)]

theorem gain_bounds (z : Unit → Fin 2 → ℝ) : 1 ≤ gain z ∧ gain z < 2 := by
  have h := Saturation.ratio_bounds (add_nonneg (abs_nonneg (z () 0)) (abs_nonneg (z () 1)))
  dsimp [gain]; constructor <;> linarith

theorem gain_regular : LocallyLipschitz gain := by
  have habs : LipschitzWith 1 (abs : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have h0 : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦ |z () 0|) :=
    habs.locallyLipschitz.comp
      ((LipschitzWith.eval 0).comp (LipschitzWith.eval ())).locallyLipschitz
  have h1 : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦ |z () 1|) :=
    habs.locallyLipschitz.comp
      ((LipschitzWith.eval 1).comp (LipschitzWith.eval ())).locallyLipschitz
  exact (LocallyLipschitz.const 1).add (localLipschitz_real_mul (h0.add h1)
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add (h0.add h1))
      (fun _ ↦ ne_of_gt (by positivity))))

set_option maxHeartbeats 800000 in
-- Only the two changed nonlinear fields need fresh admission obligations.
theorem admission (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    {e : ℝ} (he : 0 < e) : InstanceAdmission (mind joint ε hε hs e) := by
  let A := (data joint ε).admission (data_admissible joint ε hε hs) he
  have hεr : (0:ℝ) < ε := by exact_mod_cast hε
  have hsmall : (ε:ℝ) ≤ 1/100 := by
    have h : (ε:ℝ) ≤ ((1/100:ℚ):ℝ) := Rat.cast_le.mpr hs
    norm_num at h ⊢
    exact h
  have hsquare := pow_le_pow_left₀ hεr.le hsmall 2
  have hregular : PresenceIndependentRegularity (mind joint ε hε hs e).drift := {
    A.regular with
    drive := fun q _ ↦ drive_branch_regular ε q
    gain := lipschitzOnBalls_of_locallyLipschitz gain_regular _
    drive_growth := by
      refine ⟨2,by norm_num,fun u hu q hq v ↦ ?_⟩
      have h := drive_bounds ε hu hq v
      change |drive ε u q v| ≤ _
      rw [abs_of_nonneg (hu.trans h.1)]
      nlinarith [norm_nonneg v]
    gain_bound := ⟨2,by norm_num,fun z _ ↦ by
      change |gain z| ≤ _
      rw [abs_of_pos (by linarith [(gain_bounds z).1])]
      exact (gain_bounds z).2.le⟩ }
  refine { A with
    regular := hregular
    drive_bounded_lipschitz := drive_regular ε
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds ε hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := by intro v; simp [mind,drive,Saturation.ratio]
    gain_positive := fun z _ ↦ by change 0 < gain z; linarith [(gain_bounds z).1]
    gain_monotone := ?_ }
  · intro q hq v u hu w hw huw
    have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
    have h0 := (Saturation.ratio_bounds (abs_nonneg (v 0 ()))).1
    have h1 := (Saturation.ratio_bounds (abs_nonneg (v 1 ()))).1
    change drive ε u q v ≤ drive ε w q v
    exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (sq_nonneg (ε:ℝ))) (add_nonneg h0 h1))
  · intro u _ v
    change drive ε u 0 v < drive ε u 1 v
    dsimp [drive]
    nlinarith [sq_pos_of_pos hεr]
  · intro u hu q _ v w hw
    have h0 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
      (abs_nonneg (w 0 ())) (hw 0 ())
    have h1 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ()))
      (abs_nonneg (w 1 ())) (hw 1 ())
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h0 h1)
      (mul_nonneg (sq_nonneg (ε:ℝ)) (Saturation.ratio_bounds hu).1))
  · intro u hu q hq v b t
    refine ⟨u+3*(ε:ℝ)^2,fun r ↦ ?_⟩
    let updated : Values := @Function.update (Fin 2) (fun _ ↦ Unit → ℝ)
      (instDecidableEqFin 2) v b
        (@Function.update Unit (fun _ ↦ ℝ) (Classical.decEq Unit) (v b) t r)
    have h := drive_bounds ε hu hq updated
    change |drive ε u q updated| ≤ u+3*(ε:ℝ)^2
    exact (abs_of_nonneg (hu.trans h.1)).le.trans h.2
  · intro z hz w hw hzw
    have h := Saturation.ratio_strictMono.monotoneOn
      (add_nonneg (hz () 0) (hz () 1)) (add_nonneg (hw () 0) (hw () 1))
      (add_le_add (hzw () 0) (hzw () 1))
    change gain z ≤ gain w
    simpa only [gain,abs_of_nonneg (hz () 0),abs_of_nonneg (hz () 1),
      abs_of_nonneg (hw () 0),abs_of_nonneg (hw () 1)] using add_le_add_right h 1

def start (joint : Bool) (ε : ℚ) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ initialQ joint ε c, by
    constructor
    · intro i; change 0 ≤ ((if joint = true ∨ i = 0 then 1/10 else 0 : ℚ) : ℝ)
      split_ifs <;> norm_num
    · intro i l; change 0 ≤ ((if joint = true ∨ i = 0 then 1/10 else 0 : ℚ) : ℝ)
      split_ifs <;> norm_num⟩

theorem initial_rows (joint : Bool) (ε : ℚ) :
    (∀ j, mindRelation (start joint ε).val 0 j = 0) ∧
    (∀ j, mindRelation (start joint ε).val 1 j = 0) ∧
    mindRelation (start joint ε).val 2 0 = ε ∧
    mindRelation (start joint ε).val 2 1 = ε ∧
    mindRelation (start joint ε).val 2 2 = 1/10 ∧
    (∀ i b t, mindValue (start joint ε).val i b t = 0) := by
  simp [mindRelation,mindValue,start,initialQ]

theorem source_count : Fintype.card Sources = 18 ∧ Fintype.card Coord = 21 := by
  decide +kernel


def hasFirstAct (h : FiniteActionHistory (Fin 3)) : Prop :=
  ∃ k, (h.val k).2 = Sum.inl 0

def inputRead (joint : Bool) (ε : ℚ) (h : FiniteActionHistory (Fin 3)) : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then (ε:ℝ)-(ε:ℝ)^2+(if hasFirstAct h then (ε:ℝ)^2 else 0)
    else if i = 1 then (if joint then (ε:ℝ) else 0) else 0

theorem input_measurable (joint : Bool) (ε : ℚ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin 3) ↦
      inputRead joint ε (actionPast p.1 p.2)) := by
  have hset : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 3) |
      hasFirstAct (actionPast p.1 p.2)} := by
    simp only [hasFirstAct,Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_eq_fun
      (((measurable_pi_apply k).comp
        (measurable_subtype_coe.comp actionPast_measurable)).snd) measurable_const
  apply Measurable.of_eval
  intro i
  by_cases hi : i = 0
  · simp only [inputRead,hi,ite_true]
    exact (measurable_const.sub measurable_const).add
      (Measurable.ite hset measurable_const measurable_const)
  · simp only [inputRead,hi,ite_false]
    exact measurable_const

theorem input_bounds (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (h : FiniteActionHistory (Fin 3)) (i : Fin 3) :
    0 ≤ inputRead joint ε h i ∧ inputRead joint ε h i ≤ 1 := by
  have hp : (0:ℝ) < ε := by exact_mod_cast hε
  have hsmall : (ε:ℝ) ≤ 1/100 := by
    have h : (ε:ℝ) ≤ ((1/100:ℚ):ℝ) := Rat.cast_le.mpr hs
    norm_num at h ⊢
    exact h
  have hsquare := pow_le_pow_left₀ hp.le hsmall 2
  simp only [inputRead]
  split_ifs <;> constructor <;> nlinarith [mul_nonneg hp.le (by linarith : 0 ≤ 1-(ε:ℝ))]

def shortHorizon (ε : ℚ) (hε : 0 < ε) : ℝ≥0 :=
  ⟨40*(ε:ℝ),by
    have h : (0:ℝ) < ε := by exact_mod_cast hε
    positivity⟩

theorem short_horizon_lt_one (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100) :
    (shortHorizon ε hε : ℝ) < 1 := by
  have h : (ε:ℝ) ≤ ((1/100:ℚ):ℝ) := Rat.cast_le.mpr hs
  norm_num at h
  change 40*(ε:ℝ) < 1
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 800000 in
-- The causal-world structure unfolds the admitted three-content instance.
def world (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (G : EquationGround Ω Sources) : ConstructedWorld (mind joint ε hε hs e) G where
  world := fun _ h _ ↦ inputRead joint ε h
  causal := {
    joint := (input_measurable joint ε).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (input_measurable joint ε).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨1,by norm_num,fun t _ ↦ by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
        intro i
        rw [Real.norm_eq_abs]
        change |inputRead joint ε (actionPast t h) i| ≤ 1
        rw [abs_of_nonneg (input_bounds joint ε hε hs (actionPast t h) i).1]
        exact (input_bounds joint ε hε hs (actionPast t h) i).2⟩ }
  nonnegative := by
    intro _ _ _ _ _ i
    exact (input_bounds joint ε hε hs _ i).1
  off_sensed := by
    intro _ _ _ _ _ i hi
    fin_cases i <;> simp [mind,RationalMind.toInstance,data] at hi ⊢
    rfl

theorem squared_row (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (z : InstanceArguments 3 2 Unit Unit) (c : Coord) :
    (∑ j, ((mind joint ε hε hs e).amplitude z c j)^2) =
      (match c with | .inr (.inr (.inr _)) => 0 | _ => e^2) := by
  change (∑ j, (e*(rationalLoading c j:ℝ))^2) = _
  rcases c with ij | (i | (iba | il)) <;>
    simp [rationalLoading,apply_ite]

def experiment (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    StateExperiment Ω 3 2 Unit Unit Sources where
  mind := mind joint ε hε hs e
  admission := admission joint ε hε hs he
  ground := G
  completed := hG
  world := world joint ε hε hs e G
  start := ⟨fun _ ↦ start joint ε,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := shortHorizon ε hε
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := by intros; norm_num
  bound := fun _ ↦ e
  bound_pos := by intros; exact he
  amp_bound := by
    intro c z _ _ _
    rw [squared_row]
    rcases c with ij | (i | (iba | il)) <;> first | exact le_rfl | exact sq_nonneg e

theorem native_scores (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (z : PhysicalState 3 2 Unit Unit) (c : Bool) (i : Fin 3) :
    (mind joint ε hε hs e).reads.scores c z i =
      mindActivity z.val i+(ε:ℝ)^2*(mindValue z.val i 0 ()+mindValue z.val i 1 ()) := by
  cases c <;> simp [mind,RationalMind.toInstance,data,PhysicalNativeReads.scores,
    RationalMind.readMap,linearRead,physicalReadState,Fin.sum_univ_two] <;> ring

theorem native_guards (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (z : PhysicalState 3 2 Unit Unit) (i : Fin 3) :
    (mind joint ε hε hs e).reads.guards true z i =
      min (mindActivity z.val i-1/20)
        (mindActivity z.val i+(ε:ℝ)^2*(mindValue z.val i 0 ()+mindValue z.val i 1 ())-1/20) ∧
    (mind joint ε hε hs e).reads.guards false z i =
      (if i ≠ 2 then
        mindActivity z.val i+(ε:ℝ)^2*(mindValue z.val i 0 ()+mindValue z.val i 1 ())-1/20
        else -1) := by
  simp [mind,RationalMind.toInstance,data,PhysicalNativeReads.guards,
    RationalMind.readMap,linearRead,physicalReadState,Fin.sum_univ_two]
  constructor <;> congr 1 <;> ring


/-- BOTH original clocks select label0 at time0. Values are initially zero;
all qualified rivals, including score ties, are checked. No good-event premise. -/
theorem native_initial (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (c : Bool) :
    ((((experiment joint ε hε hs e he G hG).supportHistory ω).native
      (shortHorizon ε hε) c).search 0).event = some (0,0) := by
  let X := (experiment joint ε hε hs e he G hG).supportHistory ω
  let S := X.native (shortHorizon ε hε) c
  have hx : X.state 0 = (start joint ε).val := physicalGlobal_state_zero X
  have hg : 0 ≤ X.reads.guards c (X.realPath 0) 0 := by
    change 0 ≤ (mind joint ε hε hs e).reads.guards c (X.realPath 0) 0
    cases c
    · rw [(native_guards joint ε hε hs e (X.realPath 0) 0).2]
      change 0 ≤ if (0:Fin 3) ≠ 2 then
        mindActivity (X.state 0) 0+(ε:ℝ)^2*
          (mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())-1/20 else -1
      rw [hx]
      norm_num [mindActivity,mindValue,start,initialQ]
    · rw [(native_guards joint ε hε hs e (X.realPath 0) 0).1]
      change 0 ≤ min (mindActivity (X.state 0) 0-1/20)
        (mindActivity (X.state 0) 0+(ε:ℝ)^2*
          (mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())-1/20)
      rw [hx]
      norm_num [mindActivity,mindValue,start,initialQ]
  have hmax : ∀ i, 0 ≤ X.reads.guards c (X.realPath 0) i →
      X.reads.scores c (X.realPath 0) i ≤ X.reads.scores c (X.realPath 0) 0 := by
    intro i _
    change (mind joint ε hε hs e).reads.scores c (X.realPath 0) i ≤
      (mind joint ε hε hs e).reads.scores c (X.realPath 0) 0
    rw [native_scores,native_scores]
    change mindActivity (X.state 0) i+(ε:ℝ)^2*
        (mindValue (X.state 0) i 0 ()+mindValue (X.state 0) i 1 ()) ≤
      mindActivity (X.state 0) 0+(ε:ℝ)^2*
        (mindValue (X.state 0) 0 0 ()+mindValue (X.state 0) 0 1 ())
    rw [hx]
    fin_cases i <;> cases joint <;> norm_num [mindActivity,mindValue,start,initialQ]
  have hf := native_search_at_release (S.search 0) 0
    (by rw [S.initial_release]; exact (shortHorizon ε hε).coe_nonneg)
    (by simpa only [S.initial_release] using hg)
    (by simpa only [S.initial_release] using hmax)
    (by intro i _ _; exact Fin.zero_le i)
  simpa only [S.initial_release] using hf

/-- Initial events themselves force silence through40ε<1, independent of
state closeness. The actual focus pulse is derived, not prescribed. -/
theorem native_short_window (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) :
    (∀ c, (((experiment joint ε hε hs e he G hG).supportHistory ω).native
      (shortHorizon ε hε) c).release 1 = 1) ∧
    (∀ c m, 0 < m →
      ((((experiment joint ε hε hs e he G hG).supportHistory ω).native
        (shortHorizon ε hε) c).search m).event = none) ∧
    ∀ t ∈ Icc (0:ℝ) (shortHorizon ε hε),
      ((experiment joint ε hε hs e he G hG).supportHistory ω).pulse t = heldMode (some 0) := by
  let X := (experiment joint ε hε hs e he G hG).supportHistory ω
  have hp (c : Bool) : X.pause c = 1 := by change ((1:ℚ):ℝ) = 1; norm_num
  have hh (c : Bool) : (shortHorizon ε hε : ℝ) < X.pause c := by
    rw [hp]; exact short_horizon_lt_one ε hε hs
  have hf (c : Bool) := native_initial joint ε hε hs e he G hG ω c
  have hr (c : Bool) := native_short_records (X.native (shortHorizon ε hε) c) 0 (hf c) (hh c)
  refine ⟨fun c ↦ (hr c).1.trans (hp c),fun c ↦ (hr c).2,?_⟩
  intro t ht
  funext i
  rw [physicalGlobal_native_focus_field X (shortHorizon ε hε) t ht i]
  exact congrFun (native_short_pulse (X.native (shortHorizon ε hε) true) 0
    (hf true) (hh true) t ht) i


/-- Identify EVERY actual finite V record, rather than inserting a world
schedule. The slot0 act is the native threshold/tie consequence above. -/
theorem action_history (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (k : ℕ) :
    ((((experiment joint ε hε hs e he G hG).supportHistory ω).toFinite
      (shortHorizon ε hε)).coupledHistory false).val.val k =
        if k = 0 then (0,Sum.inl 0) else emptyActionSlot (Fin 3) := by
  let X := (experiment joint ε hε hs e he G hG).supportHistory ω
  let D := X.toFinite (shortHorizon ε hε)
  have hh := congrArg (fun h : FiniteActionHistory (Fin 3) ↦ h.val k)
    ((physical_coupled_solution D).2 false)
  by_cases hk : k = 0
  · subst k
    have hf : ((D.observe D.coupledPath false).search 0).event = some (0,0) :=
      (physicalGlobal_native_event X (shortHorizon ε hε) false 0).symm.trans
        (native_initial joint ε hε hs e he G hG ω false)
    simpa only [nativeActionHistory,hf,ite_true] using hh
  · have hf : ((D.observe D.coupledPath false).search k).event = none :=
      (physicalGlobal_native_event X (shortHorizon ε hε) false k).symm.trans
        ((native_short_window joint ε hε hs e he G hG ω).2.1 false k (Nat.pos_of_ne_zero hk))
    simpa only [nativeActionHistory,hf,hk,ite_false] using hh

/-- Strict-past return: at0 the initial act has not yet returned, whereas
at EVERY positive time through40ε its sensory increment is present. -/
theorem actual_input (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω) (good : (experiment joint ε hε hs e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) (shortHorizon ε hε)) :
    ((experiment joint ε hε hs e he G hG).supportHistory ω).input t =
      ![if 0 < t then (ε:ℝ) else (ε:ℝ)-(ε:ℝ)^2,if joint then (ε:ℝ) else 0,0] := by
  let X := (experiment joint ε hε hs e he G hG).supportHistory ω
  let D := X.toFinite (shortHorizon ε hε)
  have hh (k : ℕ) : (D.coupledHistory false).val.val k =
      if k = 0 then (0,Sum.inl 0) else emptyActionSlot (Fin 3) :=
    action_history joint ε hε hs e he G hG ω k
  have hp : hasFirstAct (actionPast t (D.coupledHistory false).val) ↔ 0 < t := by
    by_cases ht' : 0 < t
    · refine iff_of_true ?_ ht'
      exact ⟨0,by simp [actionPast,hh,ht']⟩
    · refine iff_of_false ?_ ht'
      rintro ⟨k,hk⟩
      by_cases hk0 : k = 0
      · subst k
        simp [actionPast,hh,ht',emptyActionSlot] at hk
      · simp [actionPast,hh,hk0,emptyActionSlot] at hk
  rw [physicalGlobal_input_eq X (shortHorizon ε hε) t ht]
  change (if (experiment joint ε hε hs e he G hG).own.data.toPhysicalNoiseData.Good ω then
    inputRead joint ε (actionPast (max t 0) (D.coupledHistory false).val) else 0) = _
  rw [ite_eq_left good,max_eq_left ht.1]
  funext i
  by_cases ht' : 0 < t
  · fin_cases i <;> simp [inputRead,hp,ht']
  · fin_cases i <;> simp [inputRead,hp,ht']

theorem stream_measurable (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    MeasurableSet {ω | (experiment joint ε hε hs e he G hG).own.data.toPhysicalNoiseData.Good ω} :=
  ((experiment joint ε hε hs e he G hG).own.data.toPhysicalNoiseData.filtration.le 0) _
    (physicalBrownian_good_measurable _)

theorem stream_mass (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (he : 0 < e) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    G.μ.real {ω | (experiment joint ε hε hs e he G hG).own.data.toPhysicalNoiseData.Good ω} = 1 := by
  let S := (experiment joint ε hε hs e he G hG).own.data.toPhysicalNoiseData
  have : IsProbabilityMeasure S.μ := G.probability
  change S.μ.real {ω | S.Good ω} = 1
  rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
  simp


/-- Both deliveries, both unequal learning rates, residue and identity
response are those of CH1.9, not the old one-value SourceMind. -/
theorem exact_coefficients (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (r : Unit → ℝ) (z : Fin 2 → ℝ) :
    (mind joint ε hε hs e).η 0 = 1 ∧ (mind joint ε hε hs e).η 1 = 2 ∧
    (mind joint ε hε hs e).residue r = (ε:ℝ)^2*r () ∧
    (mind joint ε hε hs e).presence r = r () ∧
    (mind joint ε hε hs e).response z = z := by
  simp only [mind,RationalMind.toInstance,data]
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · simp
  · simp
  · funext b
    fin_cases b <;> norm_num

theorem exact_delivery (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) (u : Fin 3 → ℝ) :
    (mind joint ε hε hs e).drift.reward u 0 = u 0+u 1 ∧
    (mind joint ε hε hs e).drift.reward u 1 = 2*u 0+3*u 1 := by
  constructor
  · change (∑ i : {i // i ∈ (data joint ε).primary},
        ((data joint ε).delivery 0 i.val:ℝ)*u i.val) = _
    rw [Finset.sum_coe_sort (data joint ε).primary
      (fun i ↦ ((data joint ε).delivery 0 i:ℝ)*u i)]
    simp [data]
  · change (∑ i : {i // i ∈ (data joint ε).primary},
        ((data joint ε).delivery 1 i.val:ℝ)*u i.val) = _
    rw [Finset.sum_coe_sort (data joint ε).primary
      (fun i ↦ ((data joint ε).delivery 1 i:ℝ)*u i)]
    norm_num [data]

def constantNoise (joint : Bool) (ε : ℚ) (hε : 0 < ε) (hs : ε ≤ 1/100)
    (e : ℝ) : ConstantInstanceNoise (mind joint ε hε hs e) :=
  ⟨fun c j ↦ e*(rationalLoading c j:ℝ),fun _ ↦ rfl⟩

end
end MindFormal.CoholdingCH1
