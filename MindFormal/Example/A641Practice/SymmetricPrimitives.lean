import MindFormal.Example.A641Practice.PreparationFinite
import MindFormal.Example.A595Carried.SourceGain
import MindFormal.Run.A595Carried.ShortWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
abbrev Coord := CoordinateIndex (Fin 6) 2 Unit Unit
abbrev State := MindState (Fin 6) 2 Unit Unit
abbrev Values := Fin 2 → Unit → ℝ

def duration : ℝ := 1/100000
def horizon : ℝ≥0 := ⟨duration,by norm_num [duration]⟩
def small : ℝ := 1/10000
def allowance : ℝ := 1/1000000000
def magnitude (v : Values) : ℝ := Saturation.magnitude (|v 0 ()|+|v 1 ()|)
def drive (u q : ℝ) (v : Values) : ℝ := u*(1+small*magnitude v)+small*q

theorem magnitude_bounds (v : Values) : magnitude v∈Ico (0:ℝ) 1 := by
  unfold magnitude Saturation.magnitude
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (v 0 ())) (abs_nonneg (v 1 ())))]
  exact Saturation.ratio_bounds (add_nonneg (abs_nonneg (v 0 ())) (abs_nonneg (v 1 ())))

theorem magnitude_regular : LocallyLipschitz magnitude := by
  have hv (b : Fin 2) : LocallyLipschitz (fun v : Values ↦ |v b ()|) :=
    (show LipschitzWith 1 (fun x : ℝ ↦ |x|) from LipschitzWith.of_dist_le_mul
      (fun x y ↦ by simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)).locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp (LipschitzWith.eval b)).locallyLipschitz
  exact Saturation.magnitude_lipschitz.locallyLipschitz.comp ((hv 0).add (hv 1))

theorem drive_regular : LocallyLipschitz
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) := LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ magnitude z.2.2) :=
    magnitude_regular.comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  exact (localLipschitz_real_mul hu ((LocallyLipschitz.const 1).add
    (localLipschitz_real_mul (LocallyLipschitz.const small) hv))).add
      (localLipschitz_real_mul (LocallyLipschitz.const small) hq)

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q∈({0,1}:Set ℝ)) (v : Values) :
    u ≤ drive u q v ∧ drive u q v ≤ (1+small)*u+small := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | h <;> simp_all
  have hv := magnitude_bounds v
  unfold drive
  constructor <;> nlinarith [mul_nonneg hu hv.1,
    mul_le_mul_of_nonneg_left hv.2.le hu,
    show 0 < small by norm_num [small]]

def data : RationalMind 6 2 Unit Unit Coord :=
  {Preparation.data with
    ν:=1,g:=1/10,η:=![1,2],rate:=fun _ ↦ 1,residue:=fun _ ↦ 1/10000,
    presence:=fun _ ↦ 1,attentionValue:=fun b _ ↦ if b=0 then 1/10000 else -1/10000,
    outputValue:=fun b _ ↦ if b=0 then 1/10000 else -1/10000,
    outputs:=fun i ↦ decide (i=3),awarenessBar:=1/10,attentionBar:=1/10,
    pause:=fun c ↦ if c then 1/300000 else 1/100000}

theorem data_admissible : data.Admissible := by
  constructor <;> (try dsimp only [data,Preparation.data]) <;> decide +kernel

def withDrive (I : EquationInstance 6 2 Unit Unit Coord) : EquationInstance 6 2 Unit Unit Coord :=
  {I with drive:=Symmetric.drive}

theorem withDrive_admitted (I : EquationInstance 6 2 Unit Unit Coord) (A : InstanceAdmission I) :
    InstanceAdmission (withDrive I) := by
  have hgrowth : ∃ K : ℝ,0 ≤ K ∧ ∀ u,0 ≤ u → ∀ q∈({0,1}:Set ℝ),∀ v,
      |drive u q v| ≤ K*(1+u+‖v‖) := by
    refine ⟨2,by norm_num,fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds hu hq v
    rw [abs_of_nonneg (hu.trans hb.1)]
    norm_num [small] at hb
    nlinarith [norm_nonneg v]
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
        (drive_regular.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
          ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))) _
      drive_growth := hgrowth}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_regular _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [withDrive,drive]}
  all_goals dsimp only [withDrive]
  · intro q _ v u _ w _ huw
    exact add_le_add (mul_le_mul_of_nonneg_right huw
      (by nlinarith [(magnitude_bounds v).1,show 0 < small by norm_num [small]])) le_rfl
  · intro u _ v
    dsimp only [drive]
    norm_num [small]
  · intro u hu q _ v w h
    have hvw : magnitude v ≤ magnitude w := by
      dsimp only [magnitude,Saturation.magnitude]
      rw [abs_of_nonneg (add_nonneg (abs_nonneg (v 0 ())) (abs_nonneg (v 1 ()))),
        abs_of_nonneg (add_nonneg (abs_nonneg (w 0 ())) (abs_nonneg (w 1 ())))]
      exact Saturation.ratio_strictMono.monotoneOn
        (by change (0:ℝ) ≤ |v 0 ()|+|v 1 ()|;positivity)
        (by change (0:ℝ) ≤ |w 0 ()|+|w 1 ()|;positivity)
        (add_le_add (h 0 ()) (h 1 ()))
    dsimp only [drive]
    nlinarith [mul_le_mul_of_nonneg_left hvw (mul_nonneg hu (by norm_num [small] : (0:ℝ) ≤ small))]
  · intro u hu q hq v b t
    refine ⟨(1+small)*u+small,fun y ↦ ?_⟩
    have hall (w : Values) : |drive u q w| ≤ (1+small)*u+small := by
      have hb := drive_bounds hu hq w
      exact (abs_of_nonneg (hu.trans hb.1)).trans_le hb.2
    exact hall _

def mind (noise : ℝ) : EquationInstance 6 2 Unit Unit Coord :=
  A595Carried.Source.withGain (withDrive (data.toInstance data_admissible noise)) 0 1

theorem admitted {noise : ℝ} (hn : 0 < noise) : InstanceAdmission (mind noise) :=
  A595Carried.Source.withGain_admitted _ (withDrive_admitted _ (data.admission data_admissible hn))
    (by norm_num) (by norm_num)

theorem amplitude_eq (noise : ℝ) (z : InstanceArguments 6 2 Unit Unit) :
    (mind noise).amplitude z=PageFamily.matrix noise := by
  funext c j
  rcases c with c | (c | (c | c)) <;>
    simp only [mind,A595Carried.Source.withGain,withDrive,data,RationalMind.toInstance,
      Preparation.data,PageFamily.matrix]
  all_goals first | (split_ifs <;> norm_num) | norm_num

end
end MindFormal.A641Practice.Symmetric
