import MindFormal.Example.AstraCarried.ShortAperture
import MindFormal.Example.AstraCarried.IdealActivity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {N : ℕ}

/-- All reference features move at a uniformly bounded speed when
they start in [0,1]. This supplies an aperture uniform over small
recipient deficits, rather than choosing the deficit before an
uncontrolled local existence interval. -/
theorem idealActivity_speed (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (a : Fin N → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖idealActivity P W U hU a ha t-a‖ ≤ (P.ν : ℝ)*t := by
  let C := Calendar.constant U hU
  let z : PhysicalState N 1 Unit Unit := ⟨seedState W a 0,
    seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩
  let R := C.reference P z
  have hν : (0 : ℝ) < P.ν := by exact_mod_cast P.ν_pos
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hν.le ht)).mpr
  intro i
  have he := reference_activity_integral C P z i ht
  change mindActivity (R.state t) i = a i + ∫ s in (0 : ℝ)..t,
    (P.ν : ℝ)*(heldTarget W U (mindActivity (R.state s)) i-mindActivity (R.state s) i) at he
  change ‖mindActivity (R.state t) i-a i‖ ≤ _
  rw [he,add_sub_cancel_left]
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) t,
      ‖(P.ν : ℝ)*(heldTarget W U (mindActivity (R.state s)) i-mindActivity (R.state s) i)‖ ≤
        P.ν := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    have hx0 := ((physicalGlobal_coordinate_fields R).2 s hs.1.le).1 i
    have hx1 := reference_activity_le_one C P z ha1 hs.1.le i
    have hT := R.target_bounds i s
    have htarget : R.target i s = heldTarget W U (mindActivity (R.state s)) i := by
      rw [reference_target C P z hs.1.le]
      rfl
    rw [htarget] at hT
    have h1 : heldTarget W U (mindActivity (R.state s)) i ≤ 1 :=
      hT.2.le.trans (sub_le_self _ R.data.activity.g_pos.le)
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos hν]
    apply mul_le_of_le_one_right hν.le
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hT.1]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [sub_zero,abs_of_nonneg ht,mul_comm] using hi

/-- Joint continuity of the entire pool in every signed bank entry
and every activity, with no omitted receiver charge. -/
theorem heldTarget_joint_continuous (U : Fin N → ℝ) (i : Fin N) :
    Continuous (fun p : RelationBank N × (Fin N → ℝ) ↦ heldTarget p.1 U p.2 i) := by
  have hden (p : RelationBank N × (Fin N → ℝ)) :
      pool (17/1000) (fun j ↦ max (U j+∑ k, p.1 (j,k)*p.2 k) 0) ≠ 0 :=
    (pool_pos _ _ (by norm_num) (fun j ↦ le_max_right _ _)).ne'
  unfold heldTarget normalizedTarget
  apply Continuous.max _ continuous_const
  apply Continuous.sub _ continuous_const
  apply Continuous.div _ _ hden
  · fun_prop
  · unfold pool
    fun_prop

end
end MindFormal.A699Shared
