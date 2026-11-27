import MindFormal.Run.A705SupportChoices.Event
import MindFormal.Run.A695LearningValue.DirectActivity
import MindFormal.Tools.A617Choice.Memory
import MindFormal.Equations.ComparisonLoad
import MindFormal.Tools.PiecewiseComparison

set_option linter.style.header false

/-! 16.24 DW4.4--DW4.5 and the DW1.5--DW1.6 substitution, on the DW4.3 event.
A fully enumerated constant comparison support vector holds only the algebraic
comparison; the actual mind keeps all five equations and D4. The support errors
are bounds on the complete pool over the closed box, every input of the envelope
and every binary focus mode. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- DW4's constant comparison supports `z̄` and complete support errors `d`, valid
for every pool member on the closed box, envelope and binary focus modes. -/
structure Supports (D : Box E a H) where
  zbar : Fin (N a) → ℝ
  zbar_nonneg : ∀ j, 0 ≤ zbar j
  d : Fin (N a) → ℝ
  support : ∀ s : MindState (Fin (N a)) (n a) (V a) (Λ a),
    InCorridorBox 0 D.X D.Xr D.W D.v s → ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ D.inputs →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ j,
      |assembledInputs (E.observed.member a).drift u q s j - zbar j| ≤ d j

namespace Supports
variable {D : Box E a H} (S : Supports D)

/-- `T̄_i = [z̄_i/P̄ - g]_+` with `P̄ = σ + Σ z̄_j`. -/
def targetBar (i : Fin (N a)) : ℝ :=
  normalizedTarget (E.observed.member a).activity.σ (E.observed.member a).activity.g S.zbar i

/-- DW4.4's lower pool `P_- = σ + Σ_j [z̄_j - d_j]_+`. -/
def lowerPool : ℝ := comparisonPool (E.observed.member a).activity.σ S.zbar S.d

/-- DW4.4's `d_{Ti} = (d_i + (z̄_i/P̄) Σ_j d_j)/P_-`. -/
def targetError (i : Fin (N a)) : ℝ :=
  comparisonTargetError (E.observed.member a).activity.σ S.zbar S.d i

/-- DW4.5's comparison from any chosen start `x̄_i(0)`. -/
def comparison (x0 : ℝ) (i : Fin (N a)) (t : ℝ) : ℝ :=
  S.targetBar i + (x0 - S.targetBar i) * Real.exp (-(E.observed.member a).activity.ν * t)

/-- DW4.5's `E_{xi}(t)` with the actual entering discrepancy. -/
def activityError (x0 : ℝ) (ω : Ω) (i : Fin (N a)) (t : ℝ) : ℝ :=
  Real.exp (-(E.observed.member a).activity.ν * t) *
      |mindActivity (E.observed.path a 0 ω) i - x0| +
    (1 - Real.exp (-(E.observed.member a).activity.ν * t)) * S.targetError i +
    2 * D.allowance (.inr (.inl i))

theorem lowerPool_pos : 0 < S.lowerPool :=
  comparisonPool_pos (E.observed.member a).activity.σ_pos _ _

theorem targetError_eq (i : Fin (N a)) : S.targetError i =
    (S.d i + S.zbar i / ((E.observed.member a).activity.σ + ∑ j, S.zbar j) * ∑ j, S.d j) /
      ((E.observed.member a).activity.σ + ∑ j, max (S.zbar j - S.d j) 0) := rfl

/-- DW4.4: the complete-pool target error, across the cutoff. -/
theorem target_close {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) : |actualTarget E a ω i t - S.targetBar i| ≤ S.targetError i := by
  have htH := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hb := S.support _ (h.box _ htH) _ _ (E.observed.input_nonnegative _ ω a)
    (D.input ω h.stream.1 _ htH) (E.observed.rawMode_binary t.toNNReal ω a)
  exact comparison_target_bound (E.observed.member a).activity.σ_pos _ S.zbar S.d
    (fun _ ↦ (E.observed.member a).drift.transform.nonneg _) S.zbar_nonneg hb i

omit S in
theorem target_integrable {ω : Ω} (h : D.Closed ω) (i : Fin (N a)) :
    IntervalIntegrable (actualTarget E a ω i) volume 0 (H : ℝ) := by
  obtain ⟨R⟩ := h.realized
  rw [← realization_target R i]
  exact R.path.target_integrable i H.coe_nonneg

theorem weight_eq {ν t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    comparisonWeight ν t 0 H = 1 - Real.exp (-ν * t) := by
  unfold comparisonWeight
  rw [min_eq_left ht.2, min_eq_right ht.1]
  simp

/-- DW4.5: the actual activity against any comparison start, with the entering
discrepancy discounted, the target error, and the reflected innovation. -/
theorem activity_close {ω : Ω} (h : D.Closed ω) (x0 : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) :
    |mindActivity (E.observed.path a t.toNNReal ω) i - S.comparison x0 i t| ≤
      S.activityError x0 ω i t := by
  let cut : ℕ → ℝ := fun k ↦ if k = 0 then 0 else H
  have hmono : Monotone cut := by
    intro k l hkl
    by_cases hk : k = 0
    · simp only [cut, hk, ite_true]; split_ifs <;> simp
    · have hl : l ≠ 0 := fun hl ↦ hk (Nat.le_zero.mp (hl ▸ hkl))
      simp [cut, hk, hl]
  have hconv := piecewiseComparison_error (E.observed.member a).activity.ν_pos ht cut 1 hmono
    (by simp [cut]) (by simp [cut]) (fun _ ↦ S.targetBar i) (fun _ ↦ S.targetError i)
    (target_integrable h i) (xb0 := x0) (le_refl |mindActivity (E.observed.path a 0 ω) i - x0|)
    (by
      intro k hk s hs
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      simp only [cut, ite_true, zero_add, one_ne_zero, ite_false] at hs
      exact S.target_close h ⟨hs.1.le, hs.2.le⟩ i)
  simp only [Finset.range_one, Finset.sum_singleton, piecewiseComparison] at hconv
  have hw : comparisonWeight (E.observed.member a).activity.ν t (cut 0) (cut (0 + 1)) =
      1 - Real.exp (-(E.observed.member a).activity.ν * t) := by
    simpa [cut] using weight_eq (ν := (E.observed.member a).activity.ν) ht
  rw [hw] at hconv
  have hm := (h.activity i t ht).1
  change |expConv (E.observed.member a).activity.ν _ (actualTarget E a ω i) t -
    (Real.exp (-(E.observed.member a).activity.ν * t) * x0 +
      (1 - Real.exp (-(E.observed.member a).activity.ν * t)) * S.targetBar i)| ≤ _ at hconv
  change |_ - expConv (E.observed.member a).activity.ν _ (actualTarget E a ω i) t| ≤ _ at hm
  have heq : S.comparison x0 i t = Real.exp (-(E.observed.member a).activity.ν * t) * x0 +
      (1 - Real.exp (-(E.observed.member a).activity.ν * t)) * S.targetBar i := by
    unfold comparison; ring
  rw [heq]
  unfold activityError
  have htri := abs_sub_le (mindActivity (E.observed.path a t.toNNReal ω) i)
    (expConv (E.observed.member a).activity.ν (mindActivity (E.observed.path a 0 ω) i)
      (actualTarget E a ω i) t)
    (Real.exp (-(E.observed.member a).activity.ν * t) * x0 +
      (1 - Real.exp (-(E.observed.member a).activity.ν * t)) * S.targetBar i)
  linarith

theorem activityError_continuous (x0 : ℝ) (ω : Ω) (i : Fin (N a)) :
    Continuous (S.activityError x0 ω i) := by
  unfold activityError; fun_prop

/-- DW1.5: the retained trace error against the constant target, with the
actual entering trace discounted and DW4.5's activity error convolved. -/
theorem trace_close {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (i : Fin (N a)) (l : Λ a) :
    |mindTrace (E.observed.path a t.toNNReal ω) i l - S.targetBar i| ≤
      Real.exp (-(E.observed.member a).rate l * t) *
          |mindTrace (E.observed.path a 0 ω) i l - S.targetBar i| +
        (E.observed.member a).rate l * ∫ s in 0..t,
          Real.exp (-(E.observed.member a).rate l * (t - s)) *
            S.activityError (S.targetBar i) ω i s := by
  obtain ⟨R⟩ := h.realized
  have hs := A695LearningValue.Direct.sharp_trace_expConv R.path i l ht.1
  rw [R.state, R.state, Real.toNNReal_zero] at hs
  have hrate : R.path.data.rate l = (E.observed.member a).rate l := by rw [R.data]; rfl
  rw [hrate] at hs
  rw [hs]
  have hx : Continuous fun s ↦ mindActivity (R.path.state s) i :=
    (continuous_apply _).comp R.path.state.continuous
  refine A617Choice.retained_trace_error ((E.admitted a).rate_positive l) ht.1 _ _ hx
    ((S.activityError_continuous _ ω i).intervalIntegrable 0 t) ?_
  intro s hs'
  have hc := S.activity_close h (S.targetBar i) ⟨hs'.1, hs'.2.trans ht.2⟩ i
  rw [R.state]
  have hcmp : S.comparison (S.targetBar i) i s = S.targetBar i := by unfold comparison; ring
  rwa [hcmp] at hc

end Supports
end
end MindFormal.A705SupportChoices
