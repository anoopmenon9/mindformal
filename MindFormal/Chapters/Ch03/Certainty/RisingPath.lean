import MindFormal.Run.AccessibleOutcome.Consequences
set_option linter.style.header false

namespace MindFormal.Certainty
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*}

/-- 03.19 OC17: only the separately movable rival is raised, at a fixed
positive speed; every other proposed activity is held at its initial level. -/
def velocity (j : Fin N) (speed : ℝ) (i : Fin N) : ℝ := if i = j then speed else 0

/-- 03.19 OC17: the explicit D4 solution driven by a linear activity.
The rate is a source primitive and is positive in every application. -/
def linearTrace (x₀ r₀ speed rate t : ℝ) : ℝ :=
  x₀ + speed * t - speed / rate + (r₀ - x₀ + speed / rate) * Real.exp (-rate * t)

/-- 03.19 OC17: the D4 trace enters at the actual initial trace. -/
theorem linearTrace_zero (x₀ r₀ speed rate : ℝ) :
    linearTrace x₀ r₀ speed rate 0 = r₀ := by
  simp only [linearTrace, mul_zero, Real.exp_zero, mul_one]
  ring

/-- 03.19 OC17: solve D4 for the proposed linear activity, without
supplying a trace equation or freezing the actual trace writer. -/
theorem linearTrace_hasDerivAt (x₀ r₀ speed : ℝ) {rate : ℝ} (hr : 0 < rate) (t : ℝ) :
    HasDerivAt (linearTrace x₀ r₀ speed rate)
      (rate * (x₀ + speed * t - linearTrace x₀ r₀ speed rate t)) t := by
  have he := (((hasDerivAt_id t).const_mul (-rate)).exp).const_mul
    (r₀ - x₀ + speed / rate)
  have hd := (((hasDerivAt_const t x₀).add
    ((hasDerivAt_id t).const_mul speed)).sub_const (speed / rate)).add he
  convert hd using 1
  · rfl
  · dsimp only [linearTrace, id_eq]
    field_simp [hr.ne']
    ring

/-- 03.19 OC17: D4 remains physical for nonnegative entering activity,
trace and rising speed. The exponential inequality proves positivity even
when the reference enters from an activity floor. -/
theorem linearTrace_nonneg {x₀ r₀ speed rate t : ℝ} (hx : 0 ≤ x₀) (hr₀ : 0 ≤ r₀)
    (hv : 0 ≤ speed) (hr : 0 < rate) (ht : 0 ≤ t) :
    0 ≤ linearTrace x₀ r₀ speed rate t := by
  have he : Real.exp (-rate * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he' := Real.add_one_le_exp (-rate * t)
  have hrep : linearTrace x₀ r₀ speed rate t =
      r₀ * Real.exp (-rate * t) + x₀ * (1 - Real.exp (-rate * t)) +
        (speed / rate) * (rate * t - 1 + Real.exp (-rate * t)) := by
    dsimp only [linearTrace]
    field_simp [hr.ne']
    ring
  rw [hrep]
  exact add_nonneg (add_nonneg (mul_nonneg hr₀ (Real.exp_pos _).le)
    (mul_nonneg hx (sub_nonneg.mpr he)))
    (mul_nonneg (div_nonneg hv hr.le) (by linarith))

/-- 03.19 OC17: construct the full reference, holding every relation
and value coordinate ONLY on this proposed path, raising j linearly and
solving every deterministic trace coordinate. -/
def risingState (s₀ : MindState (Fin N) n T Λ) (rate : Λ → ℝ)
    (j : Fin N) (speed t : ℝ) : MindState (Fin N) n T Λ
  | .inl ij => s₀ (.inl ij)
  | .inr (.inl i) => mindActivity s₀ i + velocity j speed i * t
  | .inr (.inr (.inl iba)) => s₀ (.inr (.inr (.inl iba)))
  | .inr (.inr (.inr il)) => linearTrace (mindActivity s₀ il.1)
      (mindTrace s₀ il.1 il.2) (velocity j speed il.1) (rate il.2) t

/-- 03.19 OC17: all coordinates of the constructed rising path are C1,
so absolute continuity is derived rather than a corridor certificate field. -/
theorem risingState_contDiff (s₀ : MindState (Fin N) n T Λ) (rate : Λ → ℝ)
    (j : Fin N) (speed : ℝ) (c : CoordinateIndex (Fin N) n T Λ) :
    ContDiff ℝ 1 (fun t ↦ risingState s₀ rate j speed t c) := by
  rcases c with ij | (i | (iba | il))
  · exact contDiff_const
  · dsimp only [risingState]
    fun_prop
  · exact contDiff_const
  · dsimp only [risingState, linearTrace]
    fun_prop

/-- 03.19 OC17: the proposed full path starts at the actual fixed
physical information, including nonzero entering D4 traces. -/
theorem risingState_initial (s₀ : MindState (Fin N) n T Λ) (rate : Λ → ℝ)
    (j : Fin N) (speed : ℝ) : risingState s₀ rate j speed 0 = s₀ := by
  funext c
  rcases c with ij | (i | (iba | il))
  · rfl
  · simp [risingState, mindActivity]
  · rfl
  · exact linearTrace_zero _ _ _ _

/-- 03.19 OC17: the proposed path is physical throughout nonnegative
time. Signed initial relations and values are unrestricted. -/
theorem risingState_physical (s₀ : PhysicalState N n T Λ) (rate : Λ → ℝ)
    (hr : ∀ l, 0 < rate l) (j : Fin N) {speed : ℝ} (hv : 0 ≤ speed)
    {t : ℝ} (ht : 0 ≤ t) : PhysicalMindState (risingState s₀.val rate j speed t) := by
  have hv' (i : Fin N) : 0 ≤ velocity j speed i := by
    unfold velocity
    split_ifs <;> positivity
  constructor
  · intro i
    exact add_nonneg (s₀.property.1 i) (mul_nonneg (hv' i) ht)
  · intro i l
    exact linearTrace_nonneg (s₀.property.1 i) (s₀.property.2 i l) (hv' i) (hr l) ht

/-- 03.19 OC17: the actual derivative of every proposed trace solves
D4 with the prescribed activity, at all real times. -/
theorem risingState_d4 (s₀ : MindState (Fin N) n T Λ) (rate : Λ → ℝ)
    (hr : ∀ l, 0 < rate l) (j : Fin N) (speed t : ℝ) (i : Fin N) (l : Λ) :
    deriv (fun s ↦ risingState s₀ rate j speed s (.inr (.inr (.inr (i, l))))) t =
      rate l * (mindActivity (risingState s₀ rate j speed t) i -
        mindTrace (risingState s₀ rate j speed t) i l) :=
  (linearTrace_hasDerivAt _ _ _ (hr l) t).deriv

end
end MindFormal.Certainty
