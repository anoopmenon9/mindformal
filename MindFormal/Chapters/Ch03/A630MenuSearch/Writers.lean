import MindFormal.Run.A630MenuSearch.Writers
import MindFormal.Run.A630TwoRaces.Settled
import MindTag
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld A630TwoRaces CountableContinuationRepair
open scoped BigOperators
/-- 03.21.14 / SF1.8. The affine read's positive-requirement branch has
the exact integrated III increment. The signed weight sum retains all
value kinds, rates, horizons, the moving full residual and original
innovations. At value at least the bar, zero_requirement applies instead. -/
@[clause "03.21" 14]
theorem result_03_21_14_L634 {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : SharpPath N n T Λ) (w : Fin n → T → ℝ)
    (i : Fin N) {bar γ s t : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hUs : declaredValue w (G.state s) i < bar)
    (hUt : declaredValue w (G.state t) i < bar) :
    requiredActivity bar γ (declaredValue w (G.state t) i) -
      requiredActivity bar γ (declaredValue w (G.state s) i) =
      -(∑ z, ∑ b, w b z *
        ((∫ r in s..t, G.data.presence (mindTrace (G.state r) i) * G.data.η b *
          G.data.response (assembledResidual G.data (G.input r) (G.state r) z) b) +
        (G.driver t.toNNReal (.inr (.inr (.inl (i, b, z)))) -
          G.driver s.toNNReal (.inr (.inr (.inl (i, b, z))))))) / γ := by
  exact requirement_increment G w i hγ hs hst hUs hUt
/-- 03.21.15 / SF1.10. The actual complete II coefficient is acquisition
minus damping times the current signed link. Damping is nonnegative at
physical states; the exact negative-onset test retains binding and changing
competing prediction. acquisition_increment retains the original noise. -/
@[clause "03.21" 15]
theorem result_03_21_15_L634 {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
    {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (i j : Fin N) :
    assembledDrift I.drift u q s (.inl (i, j)) =
      acquisition I.drift u q s i j - damping I.drift u s i j * mindRelation s i j ∧
    0 ≤ damping I.drift u s i j ∧
    (mindRelation s i j = 0 →
      (assembledDrift I.drift u q s (.inl (i, j)) < 0 ↔
        0 < I.presence (mindTrace s j) ∧ I.β * mindActivity s i / (1 - I.β) <
          otherPrediction I.drift s i j - I.drive (u i) (q i) (mindValue s i))) :=
  ⟨acquisition_identity _ u q s i j, damping_nonnegative A u s hs i j,
    negative_acquisition_iff A u q s hs i j⟩
/-- 03.21.28 / SF1.14. The complete drift balance, solved positive
relation rows, both zero-row cases and the injective-response value
aggregate. These are drift identities, not stationary-mean equations.
Native constant-mode compatibility is characterized separately by
constant_schedule_selection; incompatible returns/modes supply no state. -/
@[clause "03.21" 28]
theorem result_03_21_28_L634 {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
    {I : EquationInstance N n T Λ J} (A : DeterministicAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    (assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i j, rowBracket I.drift u q s i j = 0) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a) b = 0)) ∧
    (∀ i, 0 < mindActivity s i →
      ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
        ∀ j, mindRelation s i j = solvedRow I.β (mindActivity s i)
          (I.presence (mindTrace s j)) (∑ l, I.presence (mindTrace s l) * mindActivity s l)
          (I.drive (u i) (q i) (mindValue s i)))) ∧
    (∀ i, mindActivity s i = 0 →
      ((∀ j, assembledDrift I.drift u q s (.inl (i, j)) = 0) ↔
        (∀ j, I.presence (mindTrace s j) = 0) ∨
          (∑ l, mindRelation s i l * mindActivity s l) = I.drive (u i) (q i) (mindValue s i))) ∧
    (∀ a, (∃ i, 0 < I.presence (mindTrace s i)) → Function.Injective I.response →
      ((∀ i b, I.presence (mindTrace s i) * I.η b *
        I.response (fun b' ↦ I.drift.reward u b' -
          (∑ j, I.presence (mindTrace s j) * mindValue s j b' a) / I.τ a) b = 0) ↔
        ∀ b, (∑ j, I.presence (mindTrace s j) * mindValue s j b a) = I.τ a * I.drift.reward u b)) :=
  ⟨full_drift_balance A u q s, positive_relation_row A u q s hs,
    zero_relation_row A u q s,
    fun a hp hk ↦ injective_value_balance A s a (I.drift.reward u) hp hk⟩
end
end MindFormal.A630MenuSearch
