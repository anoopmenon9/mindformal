import MindFormal.Example.A617Choice.Countercases
import MindFormal.Run.A617Choice.ShortContinuation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Facts about the constructed original continuation, including both
native clocks, the nonconstant gain, unequal writers and strict-past
return. The finite initial maximum is proved separately for each example. -/
structure Continuing (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (focus act : Fin N) : Prop where
  admitted : Nonempty (InstanceAdmission (mind P convex activityOnly))
  unequal : (mind P convex activityOnly).η 0 ≠ (mind P convex activityOnly).η 1
  gain_changes : (mind P convex activityOnly).gain 0 <
    (mind P convex activityOnly).gain (fun _ _ ↦ 1)
  noise : ∀ z, (∀ i, 0 < (mind P convex activityOnly).amplitude z
    (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind P convex activityOnly).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
    (∀ i b t, 0 < (mind P convex activityOnly).amplitude z
      (.inr (.inr (.inl (i, b, t)))) (.inr (.inr (.inl (i, b, t)))))
  native : ∀ ω (H : ℝ≥0),
    ((((experiment P convex activityOnly X u hu G hG).supportHistory ω).native H true).search
      0).event = some (0, focus) ∧
    ((((experiment P convex activityOnly X u hu G hG).supportHistory ω).native H false).search
      0).event = some (0, act)
  pulse : ∀ ω, ((experiment P convex activityOnly X u hu G hG).supportHistory ω).pulse 0 =
    heldMode (some focus)
  returned : ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ P.pause false →
    ((experiment P convex activityOnly X u hu G hG).supportHistory ω).input t act =
      u act + P.a
  short : ∀ {r ε : ℝ}, 0 < r → 0 < ε →
    ∃ H : ℝ≥0, 0 < H ∧ H ≤ 1 ∧ ∃ good : Set Ω,
      MeasurableSet good ∧ 1 - ε ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ t : ℝ≥0, t ≤ H →
        ‖((experiment P convex activityOnly X u hu G hG).supportHistory ω).state t - X.val‖ < r

theorem continuing (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (focus act : Fin N)
    (hf : NativeWinner ((mind P convex activityOnly).reads.guards true X)
      ((mind P convex activityOnly).reads.scores true X) focus)
    (ha : NativeWinner ((mind P convex activityOnly).reads.guards false X)
      ((mind P convex activityOnly).reads.scores false X) act) :
    Continuing P convex activityOnly X u hu G hG focus act where
  admitted := ⟨admission P convex activityOnly⟩
  unequal := rates_differ P convex activityOnly
  gain_changes := PageFamily.gain_nonconstant P.m_pos
  noise := noise_positive P convex activityOnly
  native := fun ω H ↦ ⟨own_initial_event P convex activityOnly X u hu G hG true focus hf ω H,
    own_initial_event P convex activityOnly X u hu G hG false act ha ω H⟩
  pulse := own_initial_pulse P convex activityOnly X u hu G hG focus hf
  returned := own_return_changes P convex activityOnly X u hu G hG act ha
  short := fun hr hε ↦ native_short_continuation _ X.val
    (own_start P convex activityOnly X u hu G hG) hr hε

/-- Activity cannot remain constant on a positive native interval. The
row norm is computed from the original independent positive loading. -/
theorem activity_not_constant (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (i : Fin N) {H : ℝ≥0} (hH : 0 < H) (hH1 : H ≤ 1) :
    ∀ᵐ ω ∂G.μ, ∀ c : ℝ, ¬ ∀ t ∈ Icc (0 : ℝ≥0) H,
      mindActivity
        (((experiment P convex activityOnly X u hu G hG).supportHistory ω).state t) i = c := by
  have hr : loadNormSq ((constantNoise P convex activityOnly).matrix (.inr (.inl i))) =
      P.s ^ 2 := by
    simp [loadNormSq, constantNoise, PageFamily.matrix]
  have h := native_activity_not_constant (experiment P convex activityOnly X u hu G hG)
    (constantNoise P convex activityOnly) i
    (by rw [hr]; exact sq_pos_of_pos P.s_pos) 0 H hH
    (by change 0 + H ≤ 1; simpa only [zero_add] using hH1)
  rw [show (experiment P convex activityOnly X u hu G hG).ground.μ = G.μ from rfl] at h
  simpa only [nativeActivity, zero_add, mindActivity] using h

end
end MindFormal.A617Choice.DescriptionFamily
