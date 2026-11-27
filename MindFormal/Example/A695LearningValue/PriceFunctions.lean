import MindFormal.Example.A695LearningValue.ConceptFunctions

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set
open scoped NNReal

abbrev Values := Concept.Values

/-- VH5.8's bounded positive value gain, with u*=1, ha=G=epsilon.
The two-element magnitude is divided by n=2. -/
def drive (epsilon u q : ℝ) (v : Values) : ℝ :=
  u+epsilon*q+epsilon*min u 1*(Concept.valueMass v/2)

theorem drive_local (epsilon : ℝ) :
    LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ drive epsilon z.1 z.2.1 z.2.2) := by
  have hu := (LipschitzWith.prod_fst :
    LipschitzWith 1 (fun z : ℝ × ℝ × Values ↦ z.1)).locallyLipschitz
  have hq := (LipschitzWith.prod_fst.comp
    (LipschitzWith.prod_snd : LipschitzWith 1 (fun z : ℝ × ℝ × Values ↦ z.2)))
    |>.locallyLipschitz
  have hm := ((LipschitzWith.id.min_const (1:ℝ)).comp
    (LipschitzWith.prod_fst : LipschitzWith 1 (fun z : ℝ × ℝ × Values ↦ z.1)))
    |>.locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const epsilon) hq)).add
    (localLipschitz_real_mul
      (localLipschitz_real_mul (LocallyLipschitz.const epsilon) hm)
      (localLipschitz_real_mul ((hv 0).add (hv 1)) (LocallyLipschitz.const ((2:ℝ)⁻¹))))

theorem drive_bounds {epsilon u q : ℝ} (he : 0 ≤ epsilon)
    (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :
    u ≤ drive epsilon u q v ∧ drive epsilon u q v ≤ u+2*epsilon := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hv := Concept.valueMass_bounds v
  have hmin : 0 ≤ min u 1 ∧ min u 1 ≤ 1 := ⟨le_min hu (by norm_num),min_le_right _ _⟩
  have hmass : 0 ≤ Concept.valueMass v/2 ∧ Concept.valueMass v/2 ≤ 1 := by
    constructor <;> linarith
  have hgain := mul_le_mul hmin.2 hmass.2 hmass.1 (by norm_num)
  unfold drive
  constructor
  · have h0 := mul_nonneg he hq'.1
    have h1 := mul_nonneg (mul_nonneg he hmin.1) hmass.1
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hgain he,
      mul_le_mul_of_nonneg_left hq'.2 he]

def withDrive {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (epsilon : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with drive := drive epsilon}

theorem withDrive_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {epsilon : ℝ} (he : 0 < epsilon) : InstanceAdmission (withDrive I epsilon) := by
  have hb {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :=
    drive_bounds he.le hu hq v
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
        ((drive_local epsilon).comp
          (LipschitzWith.prod_fst.locallyLipschitz.prodMk
            ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))) _
      drive_growth := ?_}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz (drive_local epsilon) _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (hb hu hq v).1
    drive_input_monotone := ?_
    drive_attended := fun u _ v ↦ ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [withDrive,drive]}
  · refine ⟨1+2*epsilon,by positivity,fun u hu q hq v ↦ ?_⟩
    change |drive epsilon u q v| ≤ _
    rw [abs_of_nonneg (hu.trans (hb hu hq v).1)]
    apply (hb hu hq v).2.trans
    nlinarith [norm_nonneg v,mul_nonneg he.le hu,
      mul_nonneg he.le (norm_nonneg v)]
  · intro q _ v u _ w _ huw
    unfold withDrive
    change drive epsilon u q v ≤ drive epsilon w q v
    unfold drive
    exact add_le_add (add_le_add huw le_rfl)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_min huw le_rfl) he.le)
        (div_nonneg (Concept.valueMass_bounds v).1 (by norm_num)))
  · change drive epsilon u 0 v < drive epsilon u 1 v
    unfold drive
    linarith
  · intro u hu q _ v w hvw
    change drive epsilon u q v ≤ drive epsilon u q w
    unfold drive
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Concept.valueMass_mono hvw)
          (by norm_num : (0:ℝ) ≤ 2))
        (mul_nonneg he.le (le_min hu (by norm_num : (0:ℝ) ≤ 1))))
  · intro u hu q hq v b t
    refine ⟨u+2*epsilon,fun s ↦ ?_⟩
    change |drive epsilon u q _| ≤ _
    rw [abs_of_nonneg (hu.trans (hb hu hq _).1)]
    exact (hb hu hq _).2

end
end MindFormal.A695LearningValue.Price
