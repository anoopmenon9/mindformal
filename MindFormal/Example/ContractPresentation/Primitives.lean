import MindFormal.Example.PageFunctions
import MindFormal.Example.ResponsiveSearch.Primitives
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! 17.15 paragraph 4: exact scalar coefficients, real parameter and logarithmic
release. The drive is the already proved PageFamily drive, not a new interface. -/
namespace MindFormal.ContractPresentation
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ
abbrev Coord := CoordinateIndex (Fin 12) 2 Unit Unit

def horizon : ℝ := Real.log 16

theorem horizon_pos : 0 < horizon := Real.log_pos (by norm_num)

theorem horizon_lt_three : horizon < 3 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<16)).2
  have he := Real.exp_one_gt_d9
  have hid : Real.exp (3:ℝ) = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hid]
  have hc : (8/3:ℝ)^3 < Real.exp 1^3 := by
    gcongr
    linarith
  norm_num at hc
  linarith

theorem exp_neg_horizon : Real.exp (-horizon) = (1/16:ℝ) := by
  rw [horizon,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

/-- The separately saturated two-coordinate gain of (1.6). -/
def gain (ε : ℝ) (z : Unit → Fin 2 → ℝ) : ℝ :=
  (10000*ε)*ResponsiveSearch.gain z

theorem gain_formula (ε : ℝ) (z : Unit → Fin 2 → ℝ) : gain ε z =
    ε*(1+Saturation.magnitude (z () 0)+Saturation.magnitude (z () 1)) := by
  unfold gain ResponsiveSearch.gain
  ring

theorem gain_bounds {ε : ℝ} (hε : 0 < ε) (z : Unit → Fin 2 → ℝ) :
    ε ≤ gain ε z ∧ gain ε z < 3*ε := by
  have h := ResponsiveSearch.gain_bounds z
  dsimp [gain]
  constructor <;> nlinarith

theorem gain_regular (ε : ℝ) : LocallyLipschitz (gain ε) :=
  localLipschitz_real_mul (LocallyLipschitz.const _) ResponsiveSearch.gain_local

theorem gain_mono {ε : ℝ} (hε : 0 ≤ ε) : MonotoneOn (gain ε) {z | 0 ≤ z} := by
  intro z hz w hw hzw
  exact mul_le_mul_of_nonneg_left (ResponsiveSearch.gain_monotone hz hw hzw)
    (mul_nonneg (by norm_num) hε)

theorem gain_nonconstant {ε : ℝ} (hε : 0 < ε) : gain ε 0 < gain ε (fun _ _ ↦ 1) := by
  rw [gain_formula,gain_formula]
  norm_num [Saturation.magnitude,Saturation.ratio]
  linarith

/-- Affine physical read; only the coefficient differs between IV and V. -/
def read (a : ℝ) : C(NativeReadState 2 Unit,ℝ) :=
  ⟨fun z ↦ linearRead 1 (fun b _ ↦ if b=0 then a else -a) z.val,
    (linearRead _ _).continuous.comp continuous_subtype_val⟩

theorem read_eq (a : ℝ) (z : NativeReadState 2 Unit) :
    read a z = z.val.1+a*(z.val.2 0 ()-z.val.2 1 ()) := by
  simp [read,linearRead_apply,Fin.sum_univ_succ]
  ring

theorem read_lipschitz (a : ℝ) :
    LipschitzWith (‖linearRead 1 (fun b (_ : Unit) ↦ if b=(0:Fin 2) then a else -a)‖₊*1)
      (read a) := by
  let L := linearRead 1 (fun b (_ : Unit) ↦ if b=(0:Fin 2) then a else -a)
  exact L.lipschitzWith.comp
    (LipschitzWith.subtype_val (fun z : ℝ × Values ↦ 0 ≤ z.1))

theorem read_growth (a : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ z : NativeReadState 2 Unit, |read a z| ≤ K*(1+‖z.val‖) := by
  let L := linearRead 1 (fun b (_ : Unit) ↦ if b=(0:Fin 2) then a else -a)
  refine ⟨‖L‖,norm_nonneg _,fun z ↦ ?_⟩
  change |L z.val| ≤ _
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm z.val).trans
    (mul_le_mul_of_nonneg_left (by linarith : ‖z.val‖ ≤ 1+‖z.val‖) (norm_nonneg _))

theorem read_activity (a : ℝ) (v : Values) :
    Monotone (fun x : ℝ≥0 ↦ read a ⟨(x,v),x.coe_nonneg⟩) := by
  intro x y hxy
  simp only [read_eq]
  exact add_le_add hxy le_rfl

theorem read_value {a : ℝ} (ha : 0 ≤ a) : ReadValueMonotone (read a) := by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    simp [read_eq]
    nlinarith
  · right
    intro x v r s hrs
    simp [read_eq]
    nlinarith

end
end MindFormal.ContractPresentation
