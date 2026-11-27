import MindFormal.Run.A641Practice.SaturationAdmission

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open Set
abbrev TwoValues := Fin 2 → Unit → ℝ

def squaredBank (v : TwoValues) : ℝ := (v 0 ())^2+(v 1 ())^2
def smoothMagnitude (v : TwoValues) : ℝ := squaredBank v/(1+squaredBank v)
def smoothDrive (u q : ℝ) (v : TwoValues) : ℝ := (u+q)*(1+smoothMagnitude v)

theorem squared_bank_nonnegative (v : TwoValues) : 0 ≤ squaredBank v := by
  dsimp only [squaredBank]
  positivity

theorem smooth_magnitude_bounds (v : TwoValues) : 0 ≤ smoothMagnitude v ∧ smoothMagnitude v < 1 := by
  have hv := squared_bank_nonnegative v
  dsimp only [smoothMagnitude]
  exact ⟨div_nonneg hv (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem smooth_drive_contDiff (k : ℕ∞) :
    ContDiff ℝ k (fun z : ℝ×ℝ×TwoValues ↦ smoothDrive z.1 z.2.1 z.2.2) := by
  have hs : ContDiff ℝ k (fun z : ℝ×ℝ×TwoValues ↦ squaredBank z.2.2) := by
    unfold squaredBank
    fun_prop
  have hr := hs.div (contDiff_const.add hs) (fun z ↦ (show 0 < 1+squaredBank z.2.2 by
    linarith [squared_bank_nonnegative z.2.2]).ne')
  exact (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).mul (contDiff_const.add hr)

theorem smooth_magnitude_mono (v w : TwoValues) (h : ∀ b t, |v b t| ≤ |w b t|) :
    smoothMagnitude v ≤ smoothMagnitude w := by
  have hs : squaredBank v ≤ squaredBank w := by
    dsimp only [squaredBank]
    exact add_le_add (sq_le_sq.mpr (h 0 ())) (sq_le_sq.mpr (h 1 ()))
  have hv := squared_bank_nonnegative v
  have hw := squared_bank_nonnegative w
  dsimp only [smoothMagnitude]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem smooth_drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (v : TwoValues) :
    0 ≤ smoothDrive u q v ∧ smoothDrive u q v ≤ 2*(u+q) := by
  have hm := smooth_magnitude_bounds v
  dsimp only [smoothDrive]
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_left hm.2.le (show 0 ≤ u+q by linarith)]

variable {N : ℕ} {J : Type*} [Fintype J]

def smoothDriveInstance (I : EquationInstance N 2 Unit Unit J) : EquationInstance N 2 Unit Unit J :=
  {I with drive := smoothDrive}

/-- MS1.4's squared-magnitude drive, with all admission fields proved;
the replacement preserves every other primitive and every original
loading. In particular its value derivative at the zero bank is zero. -/
theorem smooth_drive_admission (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I) :
    InstanceAdmission (smoothDriveInstance I) := by
  classical
  have hll := (smooth_drive_contDiff 1).locallyLipschitz
  have hb q : LipschitzOnBalls (fun z : ℝ×TwoValues ↦ smoothDrive z.1 q z.2) {z | 0 ≤ z.1} := by
    apply lipschitzOnBalls_of_locallyLipschitz
    exact hll.comp (LipschitzWith.prod_fst.prodMk
      ((LipschitzWith.const q).prodMk LipschitzWith.prod_snd)).locallyLipschitz
  have hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ u, 0 ≤ u → ∀ q ∈ ({0,1}:Set ℝ), ∀ v : TwoValues,
      |smoothDrive u q v| ≤ K*(1+u+‖v‖) := by
    refine ⟨2,by norm_num,?_⟩
    intro u hu q hq v
    have hq0 : 0 ≤ q := by rcases hq with rfl|hq <;> simp_all
    have hq1 : q ≤ 1 := by rcases hq with rfl|hq <;> simp_all
    have hh := smooth_drive_bounds hu hq0 v
    rw [abs_of_nonneg hh.1]
    nlinarith [norm_nonneg v]
  refine {A with
    regular := {A.regular with drive := fun q _ ↦ hb q,drive_growth := hg}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz hll _
    drive_nonnegative := ?_
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := ?_}
  · intro u hu q hq v
    apply (smooth_drive_bounds hu _ v).1
    rcases hq with rfl|hq <;> simp_all
  · intro q hq v u hu w hw huw
    change smoothDrive u q v ≤ smoothDrive w q v
    exact mul_le_mul_of_nonneg_right (add_le_add huw le_rfl)
      (show 0 ≤ 1+smoothMagnitude v by linarith [(smooth_magnitude_bounds v).1])
  · intro u hu v
    change smoothDrive u 0 v < smoothDrive u 1 v
    unfold smoothDrive
    have hm := (smooth_magnitude_bounds v).1
    nlinarith
  · intro u hu q hq v w h
    have hq0 : 0 ≤ q := by rcases hq with rfl|hq <;> simp_all
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (smooth_magnitude_mono v w h)) (by linarith)
  · intro u hu q hq v b t
    have hq0 : 0 ≤ q := by rcases hq with rfl|hq <;> simp_all
    have hall (w : TwoValues) : |(smoothDriveInstance I).drive u q w|≤2*(u+q) := by
      have hh := smooth_drive_bounds hu hq0 w
      exact (abs_of_nonneg hh.1).le.trans hh.2
    exact ⟨2*(u+q),fun _ ↦ hall _⟩
  · intro v
    change smoothDrive 0 0 v=0
    simp only [smoothDrive,zero_add,zero_mul]

end
end MindFormal.A640Settings
