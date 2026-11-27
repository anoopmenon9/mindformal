import MindFormal.Example.A695LearningValue.SquareDrive
import MindFormal.Example.A595Trade.Functions

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

def valueMass (v : Values) : ℝ :=
  Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ())

theorem valueMass_bounds (v : Values) : 0 ≤ valueMass v ∧ valueMass v < 2 :=
  PageFamily.value_bounds v

/-- The exact multiplicative drive of CC9 part 2. -/
def drive (epsilon u q : ℝ) (v : Values) : ℝ :=
  (u + epsilon * q) * (1 + epsilon * valueMass v)

theorem drive_local (epsilon : ℝ) :
    LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ drive epsilon z.1 z.2.1 z.2.2) := by
  have hu := (LipschitzWith.prod_fst : LipschitzWith 1 (fun z : ℝ × ℝ × Values ↦ z.1)).locallyLipschitz
  have hq := (LipschitzWith.prod_fst.comp
    (LipschitzWith.prod_snd : LipschitzWith 1 (fun z : ℝ × ℝ × Values ↦ z.2))).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact localLipschitz_real_mul
    (hu.add (localLipschitz_real_mul (LocallyLipschitz.const epsilon) hq))
    ((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul (LocallyLipschitz.const epsilon) ((hv 0).add (hv 1))))

theorem drive_bounds {epsilon u q : ℝ} (he : 0 ≤ epsilon)
    (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :
    u ≤ drive epsilon u q v ∧
      drive epsilon u q v ≤ (u + epsilon) * (1 + 2 * epsilon) := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hr := valueMass_bounds v
  have hbase : u ≤ u + epsilon * q ∧ u + epsilon * q ≤ u + epsilon := by
    constructor
    · linarith [mul_nonneg he hq'.1]
    · linarith [mul_le_mul_of_nonneg_left hq'.2 he]
  have hfactor : 1 ≤ 1 + epsilon * valueMass v ∧
      1 + epsilon * valueMass v ≤ 1 + 2 * epsilon := by
    constructor
    · linarith [mul_nonneg he hr.1]
    · nlinarith [mul_le_mul_of_nonneg_left hr.2.le he]
  refine ⟨?_, mul_le_mul hbase.2 hfactor.2 (by linarith) (by linarith)⟩
  exact hbase.1.trans (by
    have hh := mul_le_mul_of_nonneg_left hfactor.1 (hu.trans hbase.1)
    simpa only [mul_one, drive] using hh)

theorem valueMass_mono {v w : Values} (h : ∀ b t, |v b t| ≤ |w b t|) :
    valueMass v ≤ valueMass w := by
  exact add_le_add
    (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ())) (abs_nonneg (w 0 ())) (h 0 ()))
    (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ())) (abs_nonneg (w 1 ())) (h 1 ()))

def withDrive {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (epsilon : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with drive := drive epsilon}

theorem withDrive_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {epsilon : ℝ} (he : 0 < epsilon) : InstanceAdmission (withDrive I epsilon) := by
  have hb {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :=
    drive_bounds he.le hu hq v
  have hfac (v : Values) : 0 < 1 + epsilon * valueMass v := by
    linarith [mul_nonneg he.le (valueMass_bounds v).1]
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
        ((drive_local epsilon).comp
          (LipschitzWith.prod_fst.locallyLipschitz.prodMk
            ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))) _
      drive_growth := ?_}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz (drive_local epsilon) _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (hb hu hq v).1
    drive_input_monotone := fun q _ v u _ w _ huw ↦
      mul_le_mul_of_nonneg_right (add_le_add huw le_rfl) (hfac v).le
    drive_attended := fun u _ v ↦ ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [withDrive, drive]}
  · refine ⟨(1 + epsilon) * (1 + 2 * epsilon), by positivity, fun u hu q hq v ↦ ?_⟩
    change |drive epsilon u q v| ≤ _
    rw [abs_of_nonneg (hu.trans (hb hu hq v).1)]
    apply (hb hu hq v).2.trans
    have hh : u + epsilon ≤ (1 + epsilon) * (1 + u + ‖v‖) := by
      nlinarith [norm_nonneg v, mul_nonneg he.le hu, mul_nonneg he.le (norm_nonneg v)]
    nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ 1 + 2 * epsilon)]
  · change (u + epsilon * 0) * _ < (u + epsilon * 1) * _
    exact mul_lt_mul_of_pos_right (by linarith) (hfac v)
  · intro u hu q hq v w h
    have hq0 : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (valueMass_mono h) he.le))
      (add_nonneg hu (mul_nonneg he.le hq0))
  · intro u hu q hq v b t
    refine ⟨(u + epsilon) * (1 + 2 * epsilon), fun s ↦ ?_⟩
    change |drive epsilon u q _| ≤ _
    rw [abs_of_nonneg (hu.trans (hb hu hq _).1)]
    exact (hb hu hq _).2

/-- The installed affine-gain constructor also admits a negative offset
when its positive lower endpoint is retained. -/
theorem withGain_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {offset m : ℝ} (hm : 0 < m) (hlo : 0 < offset + m) :
    InstanceAdmission (A595Carried.Source.withGain I offset m) := by
  have hg : LipschitzOnBalls (fun z ↦ offset + PageFamily.gain m z) {z | 0 ≤ z} := by
    intro R hR
    obtain ⟨K, hK⟩ := PageFamily.gain_regular m R hR
    exact ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using hK.dist_le_mul x hx y hy⟩
  have hpos (z) (hz : 0 ≤ z) : 0 < offset + PageFamily.gain m z := by
    linarith [(PageFamily.gain_bounds hm z hz).1]
  refine {A with
    regular := {A.regular with
      gain := hg
      gain_bound := ⟨offset + 2 * m, by linarith, fun z hz ↦ ?_⟩}
    gain_positive := hpos
    gain_monotone := fun _ hx _ hy hxy ↦
      add_le_add le_rfl (PageFamily.gain_mono hm.le hx hy hxy)}
  change |offset + PageFamily.gain m z| ≤ offset + 2 * m
  rw [abs_of_pos (hpos z hz)]
  exact add_le_add le_rfl (PageFamily.gain_bounds hm z hz).2.le

def residue (epsilon : ℝ) (r : Unit → ℝ) : ℝ := epsilon * Saturation.ratio (r ())

def withResidue {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (epsilon : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with residue := residue epsilon}

theorem withResidue_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {epsilon : ℝ} (he : 0 ≤ epsilon) : InstanceAdmission (withResidue I epsilon) := by
  have hlocal : LocallyLipschitz (fun r : Unit → ℝ ↦
      epsilon * Saturation.ratio (max (r ()) 0)) :=
    localLipschitz_real_mul (LocallyLipschitz.const epsilon)
      (A595Trade.Exclusion.ratio_extension.comp (LipschitzWith.eval ()).locallyLipschitz)
  refine {A with
    regular := {A.regular with residue := ?_}
    residue_growth := ?_}
  · intro R hR
    obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hlocal {r | 0 ≤ r} R hR
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
    change dist (epsilon * Saturation.ratio (r ())) (epsilon * Saturation.ratio (s ())) ≤ _
    have hr' : 0 ≤ r () := hr.1 ()
    have hs' : 0 ≤ s () := hs.1 ()
    simpa only [max_eq_left hr', max_eq_left hs'] using hK.dist_le_mul r hr s hs
  · refine ⟨epsilon, he, fun r hr ↦ ?_⟩
    change ‖epsilon * Saturation.ratio (r ())‖ ≤ epsilon * (1 + ‖r‖)
    have hb := Saturation.ratio_bounds (hr ())
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he hb.1)]
    nlinarith [norm_nonneg r, mul_le_mul_of_nonneg_left hb.2.le he]

end
end MindFormal.A695LearningValue.Concept
