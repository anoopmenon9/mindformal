import MindFormal.Equations.Foundations
set_option linter.style.header false

/-!
02.12: the complete I--III and D4 drift, with both II writers and the
self-including pool. These are deterministic coefficient calculations for the
constant-additive-amplitude application. They do not construct a run.
The growth estimates are staged: bounds on activity, traces and input give
linear growth in the learned coordinates. Global linear growth in the entire
physical state is neither assumed nor inferred from C1.
-/

namespace MindFormal
noncomputable section
open scoped BigOperators

/-- 02.12: scalar-coordinate representation of the full physical state. -/
abbrev MindState (C : Type*) (n : ℕ) (T Λ : Type*) := CoordinateIndex C n T Λ → ℝ

/-- 02.12: typed coefficient data, before the separate admission hypotheses.
dc is the derivative of c in applications, not an independently chosen writer.
reward includes the instance's restriction to primary channels; drive still
receives the complete input array. -/
structure MindDriftData (C : Type*) (n : ℕ) (T Λ : Type*) where
  activity : ActivityParameters
  transform : InputTransform
  β : ℝ
  η : Fin n → ℝ
  τ : T → ℝ
  rate : Λ → ℝ
  drive : ℝ → ℝ → (Fin n → T → ℝ) → ℝ
  residue : (Λ → ℝ) → ℝ
  presence : (Λ → ℝ) → ℝ
  presenceDerivative : (Λ → ℝ) → Λ → ℝ
  reward : (C → ℝ) → Fin n → ℝ
  response : (Fin n → ℝ) → Fin n → ℝ
  gain : (T → Fin n → ℝ) → ℝ

/-- 02.12: the activity projection; traces and learned coordinates are retained. -/
def mindActivity {C T Λ : Type*} {n : ℕ} (s : MindState C n T Λ) (i : C) : ℝ :=
  s (.inr (.inl i))

/-- 02.12: the full relation row, including its diagonal. -/
def mindRelation {C T Λ : Type*} {n : ℕ} (s : MindState C n T Λ) (i j : C) : ℝ :=
  s (.inl (i, j))

/-- 02.12: all value components at all declared horizons. -/
def mindValue {C T Λ : Type*} {n : ℕ} (s : MindState C n T Λ)
    (i : C) (b : Fin n) (a : T) : ℝ := s (.inr (.inr (.inl (i, b, a))))

/-- 02.12: every D4 trace coordinate. -/
def mindTrace {C T Λ : Type*} {n : ℕ} (s : MindState C n T Λ) (i : C) (l : Λ) : ℝ :=
  s (.inr (.inr (.inr (i, l))))

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- 02.12: the actual presence rate dc(r) applied to the D4 trace velocity. -/
def assembledPresenceRate (d : MindDriftData C n T Λ) (s : MindState C n T Λ)
    (i : C) : ℝ := ∑ l, d.presenceDerivative (mindTrace s i) l *
      d.rate l * (mindActivity s i - mindTrace s i l)

/-- 02.12: III's complete residual, including every contributor and horizon. -/
def assembledResidual (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (a : T) (b : Fin n) : ℝ :=
  d.reward u b + ∑ j, (assembledPresenceRate d s j -
    d.presence (mindTrace s j) / d.τ a) * mindValue s j b a

/-- 02.12: every transformed raw input, with the full self-including row. -/
def assembledInputs (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) : ℝ :=
  d.transform.ψ (rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
    (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i)

/-- 02.12: the complete drift of I, II, III and D4. The mode/history enter
through q and the fixed-history input u; native recursion is a later obligation.
Only activity coordinates are to be reflected in the ordinary-floor class. -/
def assembledDrift (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) : MindState C n T Λ :=
  Sum.elim
    (fun ij ↦ ((1 - d.β) * d.presence (mindTrace s ij.2) *
      (d.drive (u ij.1) (q ij.1) (mindValue s ij.1) -
        ∑ l, mindRelation s ij.1 l * mindActivity s l) +
      d.β * mindActivity s ij.1 *
        (d.presence (mindTrace s ij.2) - mindRelation s ij.1 ij.2)) *
      d.gain (fun a b ↦ |assembledResidual d u s a b|))
    (Sum.elim
      (fun i ↦ d.activity.ν * (normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d u q s) i - mindActivity s i))
      (Sum.elim
        (fun iba ↦ d.presence (mindTrace s iba.1) * d.η iba.2.1 *
          d.response (assembledResidual d u s iba.2.2) iba.2.1)
        (fun il ↦ d.rate il.2 * (mindActivity s il.1 - mindTrace s il.1 il.2))))

omit [Fintype Λ] in
/-- 02.12, constant-amplitude coefficient step. For finite content and arbitrary
horizon and trace index types, any full state and input/mode arrays, the assembled pool gives
each target in [0,1-g). Only the declared activity signs and transform's
nonnegativity are used; this bounds the target, not noisy activity itself. -/
theorem assembledTarget_bounds (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) :
    0 ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i ∧
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i <
        1 - d.activity.g := by
  exact normalizedTarget_bounds _ _ _ i d.activity.σ_pos d.activity.g_pos
    d.activity.g_lt_one (fun _ ↦ d.transform.nonneg _)

variable [Fintype T]

/-- 02.12, constant-amplitude second-stage algebra. For a finite full
relation row, activity magnitudes bounded by a real X bound the absolute prediction
sum by card(C)*X*norm(s), in the full state's maximum norm. Both diagonal and
off-diagonal relations are retained; no learned-coordinate bound is assumed. -/
theorem assembledPrediction_bound (s : MindState C n T Λ) {X : ℝ}
    (hx : ∀ j, |mindActivity s j| ≤ X) (i : C) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ Fintype.card C * X * ‖s‖ := by
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : C, ‖s‖ * X := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm s (.inl (i, j))) (hx j)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- 02.12, constant-amplitude second-stage algebra. For finite coordinates,
reward bounded by a real A, presence P>=0, presence rate Q>=0 and reciprocal horizon
U>=0, the complete residual magnitude is at most A+card(C)*(Q+P*U)*norm(s).
These are bounds on the primitive evaluated coefficients after the activity,
trace and input stop; no bound on values or on the residual is assumed. -/
theorem assembledResidual_bound (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (a : T) (b : Fin n) {A P Q U : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hU : 0 ≤ U)
    (hrew : |d.reward u b| ≤ A)
    (hp : ∀ j, |d.presence (mindTrace s j)| ≤ P)
    (hc : ∀ j, |assembledPresenceRate d s j| ≤ Q) (hu : |(d.τ a)⁻¹| ≤ U) :
    |assembledResidual d u s a b| ≤ A + Fintype.card C * (Q + P * U) * ‖s‖ := by
  have hh (j : C) : |assembledPresenceRate d s j -
      d.presence (mindTrace s j) / d.τ a| ≤ Q + P * U := by
    apply (abs_sub _ _).trans
    rw [div_eq_mul_inv, abs_mul]
    exact add_le_add (hc j) (mul_le_mul (hp j) hu (abs_nonneg _) hP)
  calc
    _ ≤ |d.reward u b| + ∑ j, |(assembledPresenceRate d s j -
        d.presence (mindTrace s j) / d.τ a) * mindValue s j b a| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ A + ∑ _ : C, (Q + P * U) * ‖s‖ := by
      gcongr with j
      rw [abs_mul]
      exact mul_le_mul (hh j) (norm_le_pi_norm s (.inr (.inr (.inl (j, b, a)))))
        (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.12: the physical activity/trace orthant; W and v remain signed. -/
def PhysicalMindState {C T Λ : Type*} {n : ℕ} (s : MindState C n T Λ) : Prop :=
  (∀ i, 0 ≤ mindActivity s i) ∧ ∀ i l, 0 ≤ mindTrace s i l

end
end MindFormal
