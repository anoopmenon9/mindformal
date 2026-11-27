import MindFormal.Run.A630TwoRaces.Focus
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]

/-- 03.20.11. P: the full physical coefficients. H: precisely the named branch conditions.
C: The same-state pulse changes precisely one transformed pool coordinate.
Admission proves its nonnegative increment. The exact fractions and clipped
own/rival bounds retain every pool content. -/
@[clause "03.20" 11]
theorem result_03_20_11_L633 {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (s : MindState (Fin N) n T Λ) (i : Fin N) :
    let K := assembledInputs I.drift u 0 s
    let q : Fin N → ℝ := fun j ↦ if j = i then 1 else 0
    let d := assembledInputs I.drift u q s i - K i
    0 ≤ d ∧ assembledInputs I.drift u q s = Function.update K i (K i + d) ∧
      pool I.activity.σ (assembledInputs I.drift u q s) = pool I.activity.σ K + d ∧
      (0 ≤ normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i -
        normalizedTarget I.activity.σ I.activity.g K i ∧
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i -
          normalizedTarget I.activity.σ I.activity.g K i ≤
            d * (pool I.activity.σ K - K i) / (pool I.activity.σ K * (pool I.activity.σ K + d))) ∧
      (∀ j, j ≠ i →
        -K j * d / (pool I.activity.σ K * (pool I.activity.σ K + d)) ≤
          normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j -
            normalizedTarget I.activity.σ I.activity.g K j ∧
        normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) j -
          normalizedTarget I.activity.σ I.activity.g K j ≤ 0) :=
  native_focus_fractions A u hu s i

/-- 03.20.30. P: the full physical coefficients. H: precisely the named branch conditions.
C: At D4 balance, the complete III zero set is exactly horizon times
delivery. The named positive-presence and injective-response conditions
solve the aggregate; individual values remain subject to the fixed point. -/
@[clause "03.20" 30]
theorem result_03_20_30_L633 {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hr : ∀ i l, mindTrace s i l = mindActivity s i) (a : T)
    (hp : ∃ i, 0 < I.presence (mindTrace s i)) (hk : Function.Injective I.response) :
    (∀ i b, assembledDrift I.drift u q s (.inr (.inr (.inl (i, b, a)))) = 0) ↔
      ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) =
        I.τ a * I.drift.reward u b :=
  native_value_balance A u q s hr a hp hk

/-- 03.20.29. P: complete II, including its nonconstant positive gain and
both writers. H: an admitted mind and a physical state. C: the positive
activity row has exactly TR1.22's explicit solution, while the zero-activity
row retains its positive-presence and all-zero-presence alternatives. -/
@[clause "03.20" 29]
theorem result_03_20_29_L633 {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hs : PhysicalMindState s) (i : Fin N) :
    (0 < mindActivity s i →
      ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
        ∀ j, mindRelation s i j = solvedRow I.β (mindActivity s i)
          (I.presence (mindTrace s j))
          (∑ l, I.presence (mindTrace s l) * mindActivity s l)
          (I.drive (u i) (q i) (mindValue s i)))) ∧
    (mindActivity s i = 0 →
      ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
        (∀ j, I.presence (mindTrace s j) = 0) ∨
          (∑ l, mindRelation s i l * mindActivity s l) =
            I.drive (u i) (q i) (mindValue s i))) :=
  ⟨fun hi ↦ positive_relation_row A u q s hs i hi, zero_relation_row A u q s i⟩

/-- 03.20.49. P: III under TR1.23's injective response and positive presence.
H: D4 balance and a fixed positive horizon. C: every zero writer aggregate
is horizon times delivery, and increasing one delivered coordinate raises
that coordinate linearly, with the exact positive derivative. -/
@[clause "03.20" 49]
theorem result_03_20_49_L633 {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (s : MindState (Fin N) n T Λ) (a : T)
    (hp : ∃ i, 0 < I.presence (mindTrace s i)) (hk : Function.Injective I.response)
    (r : Fin n → ℝ) :
    ((∀ i b, I.presence (mindTrace s i) * I.η b *
      I.response (fun b' ↦ r b' - (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) /
        I.τ a) b = 0) ↔
      ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) = I.τ a * r b) ∧
    (∀ b (e : ℝ), HasDerivAt (fun z : ℝ ↦ I.τ a * (Function.update r b z) b)
      (I.τ a) e) ∧
    (∀ (r' : Fin n → ℝ), r ≤ r' → ∀ b, I.τ a * r b ≤ I.τ a * r' b) := by
  classical
  refine ⟨injective_value_balance A s a r hp hk, ?_, ?_⟩
  · intro b e
    simpa only [Function.update_self, mul_one, id_eq] using (hasDerivAt_id e).const_mul (I.τ a)
  · intro r' hr b
    exact mul_le_mul_of_nonneg_left (hr b) (A.horizon_positive a).le

/-- 03.20.50. P: the same injective-response, positive-presence aggregate.
H: the delivered vector is fixed, and horizons are positive. C: TR1.23
solves each element to horizon times delivery, a linear function with its
horizon derivative exactly that fixed element of the delivered vector. -/
@[clause "03.20" 50]
theorem result_03_20_50_L633 {I : EquationInstance N n T Λ J}
    (A : DeterministicAdmission I) (s : MindState (Fin N) n T Λ) (a : T)
    (hp : ∃ i, 0 < I.presence (mindTrace s i)) (hk : Function.Injective I.response)
    (r : Fin n → ℝ) :
    ((∀ i b, I.presence (mindTrace s i) * I.η b *
      I.response (fun b' ↦ r b' - (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) /
        I.τ a) b = 0) ↔
      ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) = I.τ a * r b) ∧
    (∀ b t, HasDerivAt (fun z : ℝ ↦ z * r b) (r b) t) := by
  refine ⟨injective_value_balance A s a r hp hk, ?_⟩
  intro b t
  simpa only [one_mul, id_eq] using (hasDerivAt_id t).mul_const (r b)

end
end MindFormal.A630TwoRaces
