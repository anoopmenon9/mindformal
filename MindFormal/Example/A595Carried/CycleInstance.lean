import MindFormal.Example.A595Carried.ActiveInstance
import MindFormal.Example.ValueWitnesses.CappedPresence
import MindFormal.Run.A595Carried.NativeReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 2) 2 Unit Unit
abbrev Values := PageFamily.Values
abbrev cap := ValueWitnesses.NeutralFocus.cap
abbrev presence := ValueWitnesses.NeutralFocus.presence

def ratioExtension (x : ℝ) : ℝ := Saturation.ratio (max x 0)

theorem ratioExtension_lipschitz : LipschitzWith 1 ratioExtension := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (Saturation.ratio_lipschitz.dist_le_mul (max x 0) (show 0≤ max x 0 from le_max_right _ _)
    (max y 0) (show 0≤ max y 0 from le_max_right _ _)).trans
      (by simpa using (LipschitzWith.id.max_const 0).dist_le_mul x y)

def output (z : ℝ × Values) : ℝ :=
  2+ratioExtension z.1+(1/100)*(Real.tanh (z.2 0 ())-Real.tanh (z.2 1 ()))

theorem output_lipschitz : LipschitzWith (102/100) output := by
  have hv (b : Fin 2) : LipschitzWith 1 (fun z : ℝ × Values ↦ Real.tanh (z.2 b ())) := by
    simpa [Function.comp_def] using Saturation.tanh_lipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd (α := ℝ) (β := Values))))
  have hr := ratioExtension_lipschitz.comp (LipschitzWith.prod_fst (β := Values))
  have hm := (lipschitzWith_smul (β := ℝ) (1/100:ℝ)).comp ((hv 0).sub (hv 1))
  convert ((LipschitzWith.const (2:ℝ)).add hr).add hm using 1
  · norm_num
  · rfl

theorem output_lower (z : NativeReadState 2 Unit) : 198/100<output z.val := by
  have hr := (Saturation.ratio_bounds (le_max_right z.val.1 0)).1
  have h0 := Real.abs_tanh_lt_one (z.val.2 0 ())
  have h1 := Real.abs_tanh_lt_one (z.val.2 1 ())
  dsimp [output,ratioExtension]
  nlinarith [neg_abs_le (Real.tanh (z.val.2 0 ())),le_abs_self (Real.tanh (z.val.2 1 ()))]

theorem output_value_monotone : ReadValueMonotone
    (fun z : NativeReadState 2 Unit ↦ output z.val) := by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    have h := Saturation.tanh_strictMono.monotone hrs
    simp [output]
    linarith
  · right
    intro x v r s hrs
    have h := Saturation.tanh_strictMono.monotone hrs
    simp [output]
    linarith

def data : RationalMind 2 2 Unit Unit Coord where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 100
  g := 1/10
  β := 9999/10000
  η := ![1,2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 100
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b=i then 1/100 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ decide (i=0)
  awarenessBar := 1/20
  attentionBar := 0
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun c j ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => if j=c then 1 else 0
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

def base (ε : ℝ) : EquationInstance 2 2 Unit Unit Coord :=
  Source.withAttention (Source.withGain
    (Source.withDrive (data.toInstance data_admissible ε) 100 (1/2) (1/100) 1) 0 1) (1/10000)

theorem base_admitted {ε : ℝ} (hε : 0<ε) : InstanceAdmission (base ε) := by
  exact Source.withAttention_admitted _
    (Source.withGain_admitted _ (Source.withDrive_admitted _
      (data.admission data_admissible hε) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)

/-- RC9.6's two-content mind, with its exact capped C1 presence and
bounded nonlinear native output. The ratio extension agrees on all
physical read states. No relation or value cap is part of this instance. -/
def mind (ε : ℝ) : EquationInstance 2 2 Unit Unit Coord :=
  {base ε with
    presence := presence
    reads := {(base ε).reads with output := ⟨fun z ↦ output z.val,
      output_lipschitz.continuous.comp continuous_subtype_val⟩}}

theorem admitted {ε : ℝ} (hε : 0<ε) : InstanceAdmission (mind ε) := by
  let A := base_admitted hε
  have hg : ∃ K : ℝ,0≤ K ∧ ∀ z : NativeReadState 2 Unit,
      |output z.val|≤ K*(1+‖z.val‖) := by
    refine ⟨4,by norm_num,fun z ↦ ?_⟩
    have h := output_lipschitz.norm_sub_le z.val 0
    have hz : output 0=2 := by norm_num [output,ratioExtension,Saturation.ratio]
    rw [hz] at h
    have hh := abs_add_le (output z.val-2) 2
    rw [sub_add_cancel] at hh
    norm_num at h hh
    nlinarith [norm_nonneg z.val]
  refine {A with
    regular := {A.regular with
      presence := fun _ _ ↦ ⟨5,ValueWitnesses.NeutralFocus.presence_lipschitz.mono
        (fun _ h ↦ h.1)⟩}
    presence_differentiable := fun r _ ↦
      (ValueWitnesses.NeutralFocus.presence_deriv r).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := ValueWitnesses.NeutralFocus.presence_derivative_regular
    presence_growth := ValueWitnesses.NeutralFocus.presence_growth
    presence_nonnegative := ValueWitnesses.NeutralFocus.presence_order.1
    presence_monotone := ValueWitnesses.NeutralFocus.presence_order.2.1
    presence_zero := ValueWitnesses.NeutralFocus.presence_order.2.2
    output_bounded_lipschitz := fun _ _ ↦ ⟨102/100,LipschitzOnWith.of_dist_le_mul
      fun x _ y _ ↦ output_lipschitz.dist_le_mul x.val y.val⟩
    output_lipschitz := output_lipschitz.locallyLipschitz.comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    output_growth := hg
    output_activity_monotone := ?_
    output_value_monotone := output_value_monotone}
  intro v x y hxy
  change 2+ratioExtension x+_≤ 2+ratioExtension y+_
  exact add_le_add (add_le_add le_rfl (Saturation.ratio_strictMono.monotoneOn
    (show 0≤ max (x:ℝ) 0 from le_max_right _ _)
    (show 0≤ max (y:ℝ) 0 from le_max_right _ _) (max_le_max hxy le_rfl))) le_rfl

theorem activity_eq (ε : ℝ) :
    (mind ε).drift.activity.ν=1 ∧ (mind ε).activity.σ=100 ∧
      (mind ε).activity.g=1/10 ∧ (mind ε).β=9999/10000 := by
  norm_num [mind,base,Source.withDrive,Source.withGain,Source.withAttention,data,
    RationalMind.toInstance,EquationInstance.drift]

theorem residue_eq (ε : ℝ) (r : Unit → ℝ) : (mind ε).drift.residue r=0 := by
  norm_num [mind,base,Source.withDrive,Source.withGain,Source.withAttention,data,
    RationalMind.toInstance,EquationInstance.drift,linearForm_apply]

theorem transform_eq (ε z : ℝ) : (mind ε).drift.transform.ψ z=max z 0 := rfl

theorem rate_eq (ε : ℝ) (l : Unit) : (mind ε).drift.rate l=1 := by
  norm_num [mind,base,Source.withDrive,Source.withGain,Source.withAttention,data,
    RationalMind.toInstance,EquationInstance.drift]

theorem amplitude_eq (ε : ℝ) (z : InstanceArguments 2 2 Unit Unit) :
    (mind ε).amplitude z=PageFamily.matrix ε := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,base,Source.withDrive,Source.withGain,Source.withAttention,data,
      RationalMind.toInstance,PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

def initial : PhysicalState 2 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => if i=0 then 1/5 else 1/10
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1/10,
    by constructor <;> intros <;> simp only [mindActivity,mindTrace]
       <;> (try split_ifs) <;> norm_num⟩

theorem delivery_eq (ε : ℝ) (u : Fin 2 → ℝ) (b : Fin 2) :
    (mind ε).delivery (fun i ↦ u i.val) b=u b/100 := by
  change (∑ i : {i : Fin 2 // i∈data.primary},(data.delivery b i.val:ℝ)*u i.val)=_
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun i ↦ (data.delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data,Fin.sum_univ_succ] <;> ring

end
end MindFormal.A595Carried.Cycle
