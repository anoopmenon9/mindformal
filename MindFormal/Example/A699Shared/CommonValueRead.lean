import MindFormal.Example.A699Shared.CommonPrimitives
import MindFormal.Tools.Saturation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.CommonNoise
noncomputable section
open Set MeasureTheory
open scoped NNReal

def valueScore (γ : ℝ≥0) (z : ℝ × (Fin 1 → Unit → ℝ)) : ℝ :=
  z.1 + γ * Real.tanh (z.2 0 ())

theorem valueScore_lipschitz (γ : ℝ≥0) : ∃ K, LipschitzWith K (valueScore γ) := by
  have hx := (LipschitzWith.prod_fst :
    LipschitzWith 1 (Prod.fst : ℝ × (Fin 1 → Unit → ℝ) → ℝ))
  have hv := Saturation.tanh_lipschitz.comp
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval (0 : Fin 1)).comp
      (LipschitzWith.prod_snd :
        LipschitzWith 1 (Prod.snd : ℝ × (Fin 1 → Unit → ℝ) → (Fin 1 → Unit → ℝ)))))
  let L : ℝ →L[ℝ] ℝ := (γ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  exact ⟨_, hx.add (L.lipschitzWith.comp hv)⟩

def valueRead (γ : ℝ≥0) : C(NativeReadState 1 Unit, ℝ) :=
  ⟨fun z ↦ valueScore γ z.val,
    (Classical.choose_spec (valueScore_lipschitz γ)).continuous.comp continuous_subtype_val⟩

theorem valueRead_bounds (γ : ℝ≥0) (z : NativeReadState 1 Unit) :
    z.val.1 - γ ≤ valueRead γ z ∧ valueRead γ z ≤ z.val.1 + γ := by
  have h := abs_lt.mp (Real.abs_tanh_lt_one (z.val.2 0 ()))
  change z.val.1 - γ ≤ z.val.1 + γ * Real.tanh (z.val.2 0 ()) ∧
    z.val.1 + γ * Real.tanh (z.val.2 0 ()) ≤ z.val.1 + γ
  constructor <;> nlinarith [γ.coe_nonneg]

def valueMind (P : Parameters) (γ : ℝ≥0) : EquationInstance 2 1 Unit Unit Coord :=
  { mind P with reads := { (mind P).reads with output := valueRead γ } }

theorem valueMind_admission (P : Parameters) (γ : ℝ≥0) :
    InstanceAdmission (valueMind P γ) := by
  obtain ⟨K, hK⟩ := valueScore_lipschitz γ
  have hl : LipschitzWith _ (valueRead γ) := hK.comp (LipschitzWith.subtype_val _)
  refine { admission P with
    output_bounded_lipschitz := fun _ _ ↦ ⟨_, hl.lipschitzOnWith⟩
    output_lipschitz := hl.locallyLipschitz
    output_growth := ?_
    output_activity_monotone := ?_
    output_value_monotone := ?_ }
  · refine ⟨1 + γ, by positivity, fun z ↦ ?_⟩
    change |z.val.1 + γ * Real.tanh (z.val.2 0 ())| ≤ (1 + γ) * (1 + ‖z.val‖)
    have hx : |z.val.1| ≤ ‖z.val‖ := by
      simpa only [Real.norm_eq_abs] using norm_fst_le z.val
    have hv := (Real.abs_tanh_lt_one (z.val.2 0 ())).le
    have hb := abs_add_le z.val.1 (γ * Real.tanh (z.val.2 0 ()))
    rw [abs_mul, abs_of_nonneg γ.coe_nonneg] at hb
    nlinarith [γ.coe_nonneg, norm_nonneg z.val]
  · intro v x y hxy
    change (x : ℝ) + _ ≤ (y : ℝ) + _
    exact add_le_add (show (x : ℝ) ≤ y from hxy) le_rfl
  · intro b t
    left
    intro x v r s hrs
    cases t
    fin_cases b
    have ht := Saturation.tanh_strictMono.monotone hrs
    change (x : ℝ) + γ * Real.tanh _ ≤ (x : ℝ) + γ * Real.tanh _
    simpa using add_le_add (le_rfl (a := (x : ℝ)))
      (mul_le_mul_of_nonneg_left ht γ.coe_nonneg)

/-- Opposite signed value offsets leave the activity/trace physical domain
unchanged. Their sum is zero, as used in the full III drift substitution. -/
def valueOffset (δ : ℝ) : State
  | .inr (.inr (.inl (i, _, _))) => if i = 0 then δ else -δ
  | _ => 0

theorem valueOffset_activity (δ : ℝ) (i : Fin 2) : mindActivity (valueOffset δ) i = 0 := rfl
theorem valueOffset_trace (δ : ℝ) (i : Fin 2) (l : Unit) :
    mindTrace (valueOffset δ) i l = 0 := rfl

def valueStart (P : Parameters) (δ : ℝ) : PhysicalState 2 1 Unit Unit :=
  ⟨startValue P + valueOffset δ, ⟨by intro i; change (0 : ℝ) ≤ 0 + 0; norm_num,
    by intro i l; change 0 ≤ P.r₀ + 0; simpa only [add_zero] using P.r₀_nonnegative⟩⟩

end
end MindFormal.A699Shared.CommonNoise
