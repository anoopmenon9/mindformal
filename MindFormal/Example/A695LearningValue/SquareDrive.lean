import MindFormal.Example.A595Carried.SourceGain
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.ValueFamily
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

def squareMass (v : Values) : ℝ := (v 0 ()) ^ 2 + (v 1 ()) ^ 2

theorem squareMass_nonneg (v : Values) : 0 ≤ squareMass v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The exact bounded multiplicative value feedback of 13.13 paragraph 2. -/
def drive (f epsilon u q : ℝ) (v : Values) : ℝ :=
  (u + f * q) * (1 + epsilon * Saturation.ratio (squareMass v))

theorem drive_local (f epsilon : ℝ) :
    LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ drive f epsilon z.1 z.2.1 z.2.2) := by
  have hu := (LipschitzWith.prod_fst : LipschitzWith 1 (fun z : ℝ × ℝ × Values ↦ z.1)).locallyLipschitz
  have hq := (LipschitzWith.prod_fst.comp
    (LipschitzWith.prod_snd : LipschitzWith 1 (fun z : ℝ × ℝ × Values ↦ z.2))).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.2 b ()) :=
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  have hm : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ squareMass z.2.2) := by
    simpa only [squareMass, pow_two] using
      (localLipschitz_real_mul (hv 0) (hv 0)).add (localLipschitz_real_mul (hv 1) (hv 1))
  have hr : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ Saturation.ratio (squareMass z.2.2)) :=
    localLipschitz_real_mul hm (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hm)
      (fun z ↦ ne_of_gt (by linarith [squareMass_nonneg z.2.2])))
  exact localLipschitz_real_mul
    (hu.add (localLipschitz_real_mul (LocallyLipschitz.const f) hq))
    ((LocallyLipschitz.const 1).add (localLipschitz_real_mul (LocallyLipschitz.const epsilon) hr))

theorem drive_bounds {f epsilon u q : ℝ} (hf : 0 ≤ f) (he : 0 ≤ epsilon)
    (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :
    u ≤ drive f epsilon u q v ∧ drive f epsilon u q v ≤ (u + f) * (1 + epsilon) := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hr := Saturation.ratio_bounds (squareMass_nonneg v)
  have hbase : u ≤ u + f * q ∧ u + f * q ≤ u + f := by
    constructor
    · linarith [mul_nonneg hf hq'.1]
    · linarith [mul_le_mul_of_nonneg_left hq'.2 hf]
  have hfactor : 1 ≤ 1 + epsilon * Saturation.ratio (squareMass v) ∧
      1 + epsilon * Saturation.ratio (squareMass v) ≤ 1 + epsilon := by
    constructor
    · linarith [mul_nonneg he hr.1]
    · linarith [mul_le_mul_of_nonneg_left hr.2.le he]
  refine ⟨?_, mul_le_mul hbase.2 hfactor.2 (by linarith) (by linarith)⟩
  exact hbase.1.trans (by
    have hh := mul_le_mul_of_nonneg_left hfactor.1 (hu.trans hbase.1)
    simpa only [mul_one, drive] using hh)

theorem squareMass_mono {v w : Values} (h : ∀ b t, |v b t| ≤ |w b t|) :
    squareMass v ≤ squareMass w := by
  have h0 := mul_self_le_mul_self (abs_nonneg (v 0 ())) (h 0 ())
  have h1 := mul_self_le_mul_self (abs_nonneg (v 1 ())) (h 1 ())
  simpa only [← sq, sq_abs, squareMass] using add_le_add h0 h1

def withDrive {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (f epsilon : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with drive := drive f epsilon}

theorem withDrive_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {f epsilon : ℝ} (hf : 0 < f) (he : 0 ≤ epsilon) :
    InstanceAdmission (withDrive I f epsilon) := by
  have hb {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :
      u ≤ drive f epsilon u q v ∧ drive f epsilon u q v ≤ (u + f) * (1 + epsilon) :=
    drive_bounds hf.le he hu hq v
  have hr (v : Values) := Saturation.ratio_bounds (squareMass_nonneg v)
  have hfac (v : Values) : 0 < 1 + epsilon * Saturation.ratio (squareMass v) := by
    linarith [mul_nonneg he (hr v).1]
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
        ((drive_local f epsilon).comp
          (LipschitzWith.prod_fst.locallyLipschitz.prodMk
            ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))) _
      drive_growth := ?_}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz (drive_local f epsilon) _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (hb hu hq v).1
    drive_input_monotone := fun q _ v u _ w _ huw ↦
      mul_le_mul_of_nonneg_right (add_le_add huw le_rfl) (hfac v).le
    drive_attended := fun u _ v ↦ ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [withDrive, drive]}
  · refine ⟨(1 + f) * (1 + epsilon), by positivity, fun u hu q hq v ↦ ?_⟩
    change |drive f epsilon u q v| ≤ _
    rw [abs_of_nonneg (hu.trans (hb hu hq v).1)]
    apply (hb hu hq v).2.trans
    have hh : u + f ≤ (1 + f) * (1 + u + ‖v‖) := by
      nlinarith [norm_nonneg v, mul_nonneg hf.le hu, mul_nonneg hf.le (norm_nonneg v)]
    nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ 1 + epsilon)]
  · change (u + f * 0) * _ < (u + f * 1) * _
    exact mul_lt_mul_of_pos_right (by linarith) (hfac v)
  · intro u hu q hq v w h
    have hq0 : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
    have hm := Saturation.ratio_strictMono.monotoneOn (squareMass_nonneg v)
      (squareMass_nonneg w) (squareMass_mono h)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm he))
      (add_nonneg hu (mul_nonneg hf.le hq0))
  · intro u hu q hq v b t
    refine ⟨(u + f) * (1 + epsilon), fun s ↦ ?_⟩
    change |drive f epsilon u q _| ≤ _
    rw [abs_of_nonneg (hu.trans (hb hu hq _).1)]
    exact (hb hu hq _).2

end
end MindFormal.A695LearningValue.ValueFamily
