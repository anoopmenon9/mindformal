import MindFormal.Example.A630NativeMargins.ReferenceDerivatives

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

def referenceActivity {γ : ℝ} (hγ : 0 < γ) (negative : Bool) (t : ℝ) : ℝ :=
  mindActivity ((reference hγ negative).state t) 0

def taylorCoefficient (γ : ℝ) (negative : Bool) : ℝ :=
  if negative then -γ / 512 else γ / 256

theorem reference_initial_derivatives {γ H : ℝ} (hγ : 0 < γ) (negative : Bool)
    (hH : 0 < H)
    (branch : ∀ t ∈ Icc 0 H, 0 < referenceActivity hγ negative t ∧
      1 / 3 < raw negative ((reference hγ negative).state t)) :
    referenceActivity hγ negative 0 = 1 / 4 ∧
      iteratedDerivWithin 1 (referenceActivity hγ negative) (Icc 0 H) 0 = 0 ∧
      iteratedDerivWithin 2 (referenceActivity hγ negative) (Icc 0 H) 0 =
        2 * taylorCoefficient γ negative := by
  let R := reference hγ negative
  let f := referenceActivity hγ negative
  let b := fun t ↦ mindActivity (smoothField γ negative (R.state t)) 0
  have h0 : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, hH.le⟩
  have hdiff t (ht : t ∈ Icc 0 H) :=
    hasDerivWithinAt_pi.mp (reference_derivative hγ negative hH branch ht)
  have hx t (ht : t ∈ Icc 0 H) : HasDerivWithinAt f (b t) (Icc 0 H) t :=
    hdiff t ht (.inr (.inl 0))
  have heq t (ht : t ∈ Icc 0 H) : derivWithin f (Icc 0 H) t = b t :=
    (hx t ht).derivWithin ((uniqueDiffOn_Icc hH) t ht)
  have hw := hdiff 0 h0 (.inl (0,0))
  have hr := hdiff 0 h0 (.inr (.inr (.inr (0,()))))
  have hd := ((hasDerivWithinAt_const 0 (Icc 0 H) (input negative)).add
    (hw.mul (hx 0 h0))).add hr
  change HasDerivWithinAt (fun t ↦ raw negative (R.state t)) _ (Icc 0 H) 0 at hd
  have hden : 1 + raw negative (R.state 0) ≠ 0 := by
    rw [show R.state 0 = (start negative).val from reference_start hγ negative, initial_raw]
    norm_num
  have hb := ((hd.div ((hasDerivWithinAt_const 0 (Icc 0 H) (1 : ℝ)).add hd)
    hden).sub_const (1 / 4)).sub (hx 0 h0)
  change HasDerivWithinAt b _ (Icc 0 H) 0 at hb
  have hb0 : b 0 = 0 := by
    dsimp [b]
    rw [show R.state 0 = (start negative).val from reference_start hγ negative,
      initial_smoothField]
    rfl
  have hf0 : f 0 = 1 / 4 := by
    dsimp [f, referenceActivity]
    rw [reference_start]
    norm_num [mindActivity, start]
  have hacc : HasDerivWithinAt b (2 * taylorCoefficient γ negative) (Icc 0 H) 0 := by
    apply hb.congr_deriv
    rw [hf0]
    dsimp [b]
    rw [show R.state 0 = (start negative).val from reference_start hγ negative,
      initial_smoothField, initial_raw]
    cases negative <;>
      norm_num [taylorCoefficient, start, mindActivity, mindRelation, mindTrace] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · unfold referenceActivity
    rw [reference_start]
    norm_num [mindActivity, start]
  · rw [iteratedDerivWithin_one, heq 0 h0, hb0]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
      iteratedDerivWithin_one]
    exact (hacc.congr heq (heq 0 h0)).derivWithin ((uniqueDiffOn_Icc hH) 0 h0)

/-- A finite, calculated bound obtained from the third derivative of
the complete native smooth ODE on its derived compact positive interval.
The factor three converts the vector-valued Taylor bound with denominator
2! to the printed denominator 3!. No remainder or moment bound is a premise. -/
def thirdDerivativeBound {γ : ℝ} (hγ : 0 < γ) (negative : Bool) (H : ℝ) : ℝ :=
  3 * sSup ((fun t ↦ ‖iteratedDerivWithin 3 (referenceActivity hγ negative)
    (Icc 0 H) t‖) '' Icc 0 H)

theorem reference_taylor {γ H : ℝ} (hγ : 0 < γ) (negative : Bool)
    (hH : 0 < H)
    (branch : ∀ t ∈ Icc 0 H, 0 < referenceActivity hγ negative t ∧
      1 / 3 < raw negative ((reference hγ negative).state t)) :
    0 ≤ thirdDerivativeBound hγ negative H ∧
      (∀ t ∈ Icc 0 H,
        ‖iteratedDerivWithin 3 (referenceActivity hγ negative) (Icc 0 H) t‖ ≤
          thirdDerivativeBound hγ negative H) ∧
      ∀ t ∈ Icc 0 H,
        |referenceActivity hγ negative t - 1 / 4 - taylorCoefficient γ negative * t ^ 2| ≤
          thirdDerivativeBound hγ negative H * t ^ 3 / 6 := by
  let f := referenceActivity hγ negative
  have hf : ContDiffOn ℝ 3 f (Icc 0 H) :=
    contDiffOn_pi.mp (reference_contDiffOn hγ negative hH branch 3) (.inr (.inl 0))
  let C := sSup ((fun t ↦ ‖iteratedDerivWithin 3 f (Icc 0 H) t‖) '' Icc 0 H)
  have hC t (ht : t ∈ Icc 0 H) : ‖iteratedDerivWithin 3 f (Icc 0 H) t‖ ≤ C :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc hH)).norm.le_sSup_image_Icc ht
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,hH.le⟩)
  have hK : thirdDerivativeBound hγ negative H = 3 * C := rfl
  refine ⟨by rw [hK]; positivity, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hK]
    exact (hC t ht).trans (by linarith)
  · have hb := taylor_mean_remainder_bound (n := 2) hH.le hf ht hC
    obtain ⟨hx0,hx1,hx2⟩ := reference_initial_derivatives hγ negative hH branch
    have hp : taylorWithinEval f 2 (Icc 0 H) 0 t =
        1 / 4 + taylorCoefficient γ negative * t ^ 2 := by
      rw [taylor_within_apply]
      norm_num [Finset.sum_range_succ, iteratedDerivWithin_zero, f, hx0, hx1, hx2]
      ring
    rw [hp] at hb
    rw [hK]
    norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one,
      sub_zero, Real.norm_eq_abs] at hb
    change |f t - 1 / 4 - taylorCoefficient γ negative * t ^ 2| ≤ 3 * C * t ^ 3 / 6
    calc
      _ = |f t - (1 / 4 + taylorCoefficient γ negative * t ^ 2)| := by congr 1; ring
      _ ≤ C * t ^ 3 / 2 := hb
      _ = _ := by ring

end
end MindFormal.A630NativeMargins.Learning
