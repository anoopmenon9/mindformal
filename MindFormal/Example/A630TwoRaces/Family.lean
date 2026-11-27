import MindFormal.Example.A595Carried.Nonidentification
import MindFormal.Run.A617Judgment.PreparedNative
import MindFormal.Run.A595Finite.Template
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The unmodified TR1.19 family. The drive is multiplicative, with both
bounded value magnitudes. The gain reads the complete surprise vector. -/
namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev RaceCoord := CoordinateIndex (Fin 3) 2 Unit Unit
abbrev RaceValues := Fin 2 → Unit → ℝ

def magnitudeSum (v : RaceValues) :=
  Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ())

def raceDrive (e f u q : ℝ) (v : RaceValues) : ℝ :=
  (u + f * q) * (1 + e * magnitudeSum v)

theorem raceDrive_joint (e f : ℝ) : LocallyLipschitz
    (fun z : ℝ × ℝ × RaceValues ↦ raceDrive e f z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × RaceValues ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × RaceValues ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × RaceValues ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact localLipschitz_real_mul
    (hu.add (localLipschitz_real_mul (LocallyLipschitz.const f) hq))
    ((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul (LocallyLipschitz.const e) ((hv 0).add (hv 1))))

theorem magnitudeSum_bounds (v : RaceValues) : 0 ≤ magnitudeSum v ∧ magnitudeSum v < 2 :=
  PageFamily.value_bounds v

def withRaceDrive {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (e f : ℝ) : EquationInstance N 2 Unit Unit J := {I with drive := raceDrive e f}

theorem raceDrive_bounds {e f u q : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f)
    (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : RaceValues) :
    0 ≤ raceDrive e f u q v ∧ raceDrive e f u q v ≤ (u + f) * (1 + 2 * e) := by
  have hq0 : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hv := magnitudeSum_bounds v
  have hV := hv.1
  have hqnn := hq0.1
  have hF : 0 ≤ 1 + e * magnitudeSum v := by positivity
  refine ⟨mul_nonneg (by positivity) hF, ?_⟩
  change (u + f * q) * (1 + e * magnitudeSum v) ≤ _
  exact mul_le_mul (by nlinarith [mul_le_of_le_one_right hf hq0.2])
    (by nlinarith) hF (by positivity)

theorem withRaceDrive_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {e f : ℝ} (he : 0 ≤ e) (hf : 0 < f) : InstanceAdmission (withRaceDrive I e f) := by
  classical
  have hgrowth : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ),
      ∀ v : RaceValues, |raceDrive e f u q v| ≤ K * (1 + u + ‖v‖) := by
    refine ⟨(1 + f) * (1 + 2 * e), by positivity, ?_⟩
    intro u hu q hq v
    have hb := raceDrive_bounds he hf.le hu hq v
    rw [abs_of_nonneg hb.1]
    have hh : u + f ≤ (1 + f) * (1 + u + ‖v‖) := by
      nlinarith [norm_nonneg v, mul_nonneg hf.le hu,
        mul_nonneg hf.le (norm_nonneg v)]
    calc raceDrive e f u q v ≤ (u + f) * (1 + 2 * e) := hb.2
      _ ≤ ((1 + f) * (1 + u + ‖v‖)) * (1 + 2 * e) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hbranch q : LocallyLipschitz
      (fun z : ℝ × RaceValues ↦ raceDrive e f z.1 q z.2) :=
    (raceDrive_joint e f).comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (hbranch q) _
      drive_growth := hgrowth}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz (raceDrive_joint e f) _
    drive_nonnegative := fun u hu q hq v ↦ (raceDrive_bounds he hf.le hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := ?_}
  · intro q hq v u _ w _ huw
    exact mul_le_mul_of_nonneg_right (by linarith : u + f * q ≤ w + f * q)
      (by have := (magnitudeSum_bounds v).1; positivity)
  · intro u hu v
    have hv := (magnitudeSum_bounds v).1
    change (u + f * 0) * (1 + e * magnitudeSum v) <
      (u + f * 1) * (1 + e * magnitudeSum v)
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  · intro u hu q hq v w hvw
    have hq0 : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
    have hm (b) := Saturation.ratio_strictMono.monotoneOn
      (abs_nonneg (v b ())) (abs_nonneg (w b ())) (hvw b ())
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ u + f * q)
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hm 0) (hm 1)) he
    change 1 + e * magnitudeSum v ≤ 1 + e * magnitudeSum w
    dsimp [magnitudeSum, Saturation.magnitude]
    linarith
  · intro u hu q hq v b t
    refine ⟨(u + f) * (1 + 2 * e), fun y ↦ ?_⟩
    have hb := raceDrive_bounds he hf.le hu hq
      (Function.update v b
        (@Function.update Unit (fun _ ↦ ℝ) (Classical.decEq _) (v b) t y))
    simpa only [withRaceDrive] using (abs_of_nonneg hb.1).le.trans hb.2
  · intro v; simp [withRaceDrive, raceDrive]

def raceSmall : ℚ := 1 / 100000000

def raceData : RationalMind 3 2 Unit Unit RaceCoord :=
  {A595Carried.Nonidentification.data with
    g := 1/10
    η := ![raceSmall, 2 * raceSmall]
    driveFocus := 100
    residue := fun _ ↦ raceSmall
    delivery := fun b i ↦ if i = 2 then (if b = 0 then 1 else 1/2) else 0
    gainFloor := raceSmall
    gainCap := 0
    attentionValue := fun b _ ↦ if b = 1 then 1 else 0
    outputValue := fun b _ ↦ if b = 0 then raceSmall else -raceSmall
    outputs := fun i ↦ decide (i ≠ 2)
    primary := {2}
    awarenessBar := 1/100
    attentionBar := 21/20
    actionBar := 1/5
    pause := fun _ ↦ 1}

theorem raceData_admissible : raceData.Admissible := by decide +kernel

def raceMind (noise f bar : ℝ) : EquationInstance 3 2 Unit Unit RaceCoord :=
  let I := raceData.toInstance raceData_admissible noise
  let I' := A595Carried.Source.withGain (withRaceDrive I raceSmall f) 0 raceSmall
  {I' with reads := {I'.reads with attentionBar := bar}}

theorem raceMind_admitted {noise f bar : ℝ} (hn : 0 < noise) (hf : 0 < f) :
    InstanceAdmission (raceMind noise f bar) := by
  have A : InstanceAdmission (A595Carried.Source.withGain
      (withRaceDrive (raceData.toInstance raceData_admissible noise) raceSmall f)
      0 raceSmall) := A595Carried.Source.withGain_admitted _
    (withRaceDrive_admitted _ (raceData.admission raceData_admissible hn)
      (by norm_num [raceSmall]) hf) (by norm_num) (by norm_num [raceSmall])
  exact {A with}

/-- All three activity/trace starts and links are zero. The two output
value banks are exactly (2,0) and (0,1), with a zero primary value bank. -/
def raceInitial : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inr (.inl (i, b, _))) => if i = 0 ∧ b = 0 then 2 else
        if i = 1 ∧ b = 1 then 1 else 0
    | _ => 0,
    by constructor <;> intros <;> simp [mindActivity, mindTrace]⟩

theorem raceMind_gain_nonconstant (noise f bar : ℝ) :
    (raceMind noise f bar).gain 0 < (raceMind noise f bar).gain (fun _ _ ↦ 1) :=
by
  change 0 + PageFamily.gain (raceSmall : ℝ) 0 <
    0 + PageFamily.gain (raceSmall : ℝ) (fun _ _ ↦ 1)
  simpa only [zero_add] using PageFamily.gain_nonconstant
    (m := (raceSmall : ℝ)) (by norm_num [raceSmall])

end
end MindFormal.A630TwoRaces
