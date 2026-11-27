import MindFormal.Chapters.Ch12.ConditionalNewsChain.News
import MindFormal.Tools.StationaryWriterRows.Reference
set_option linter.style.header false

/-! Complete coefficient balance conditions, independent of the cardinality
of the original innovation bank. No equilibrium or learned table is assumed
to exist. These tests retain all the native writers at the same full state. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

def balanceConditions (M : EquationInstance N n T Λ J) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) : Prop :=
  (∀ i, mindActivity s i = normalizedTarget M.activity.σ M.activity.g
    (assembledInputs M.drift u q s) i) ∧
  (∀ i l, mindTrace s i l = mindActivity s i) ∧
  (∀ i j, structuralBracket M.drift u q s i j = 0) ∧
  (∀ i b a, M.presence (mindTrace s i) *
    M.response (assembledResidual M.drift u s a) b = 0)

theorem complete_balance_iff (M : EquationInstance N n T Λ J)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hM : 0 < currentGain M.drift u s) (hrate : ∀ l, 0 < M.rate l)
    (hη : ∀ b, 0 < M.η b) :
    assembledDrift M.drift u q s = 0 ↔ balanceConditions M u q s := by
  constructor
  · intro hz
    have hc (c) := congrFun hz c
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have h := hc (.inr (.inl i))
      change M.activity.ν * (normalizedTarget M.activity.σ M.activity.g
        (assembledInputs M.drift u q s) i - mindActivity s i) = 0 at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left M.activity.ν_pos.ne')).symm
    · intro i l
      have h := hc (.inr (.inr (.inr (i,l))))
      change M.rate l * (mindActivity s i - mindTrace s i l) = 0 at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hrate l).ne')).symm
    · intro i j
      have h := hc (.inl (i,j))
      rw [relation_drift_eq] at h
      exact (mul_eq_zero.mp h).resolve_left hM.ne'
    · intro i b a
      have h := hc (.inr (.inr (.inl (i,b,a))))
      change M.presence (mindTrace s i) * M.η b *
        M.response (assembledResidual M.drift u s a) b = 0 at h
      have hh : M.η b * (M.presence (mindTrace s i) *
          M.response (assembledResidual M.drift u s a) b) = 0 := by nlinarith [h]
      exact (mul_eq_zero.mp hh).resolve_left (hη b).ne'
  · rintro ⟨hx, hr, hw, hv⟩
    funext c
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
    · rw [relation_drift_eq, hw, mul_zero]
      rfl
    · change M.activity.ν * (normalizedTarget M.activity.σ M.activity.g
        (assembledInputs M.drift u q s) i - mindActivity s i) = 0
      rw [hx, sub_self, mul_zero]
    · change M.presence (mindTrace s i) * M.η b *
        M.response (assembledResidual M.drift u s a) b = 0
      calc
        _ = M.η b * (M.presence (mindTrace s i) *
          M.response (assembledResidual M.drift u s a) b) := by ring
        _ = 0 := mul_eq_zero_of_right _ (hv i b a)
    · change M.rate l * (mindActivity s i - mindTrace s i l) = 0
      rw [hr, sub_self, mul_zero]

/-- The acquired row must satisfy the complete correction/binding balance.
At an inactive receiver the undivided condition is retained. -/
structure LearningConditions (M : EquationInstance N n T Λ J) : Prop where
  complete : ∀ u q s, 0 < currentGain M.drift u s →
    (∀ l, 0 < M.rate l) → (∀ b, 0 < M.η b) →
      (assembledDrift M.drift u q s = 0 ↔ balanceConditions M u q s)
  positive_row : ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ),
    0 < M.β → M.β < 1 → (∀ j, 0 ≤ M.presence (mindTrace s j)) →
    (∀ j, 0 ≤ mindActivity s j) →
    (∀ i j, structuralBracket M.drift u q s i j = 0) → ∀ i, 0 < mindActivity s i →
      ∀ j, mindRelation s i j = M.presence (mindTrace s j) *
        ((1 - M.β) * M.drive (u i) (q i) (mindValue s i) + M.β * mindActivity s i) /
        (M.β * mindActivity s i + (1 - M.β) *
          (∑ k, M.presence (mindTrace s k) * mindActivity s k))
  inactive_row : ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), M.β < 1 →
    (∀ i j, structuralBracket M.drift u q s i j = 0) → ∀ i, mindActivity s i = 0 →
      ∀ j, M.presence (mindTrace s j) * (M.drive (u i) (q i) (mindValue s i) -
        ∑ k, mindActivity s k * mindRelation s i k) = 0

theorem learning_conditions (M : EquationInstance N n T Λ J) : LearningConditions M := by
  refine ⟨complete_balance_iff M, ?_, ?_⟩
  · intro u q s hβ hβ1 hC hx hb i hi
    apply (StationaryWriterRows.positive_reference
      (fun j ↦ M.presence (mindTrace s j)) (mindActivity s) (mindRelation s i)
      hβ hβ1 hi hC hx ?_).2
    intro j
    convert hb i j using 1
    unfold StationaryWriterRows.bracket structuralBracket
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  · intro u q s hβ1 hb i hi
    apply (StationaryWriterRows.zero_reference
      (fun j ↦ M.presence (mindTrace s j)) (mindActivity s) (mindRelation s i) hβ1).mp
    intro j
    have hh := hb i j
    unfold StationaryWriterRows.bracket structuralBracket at *
    rw [hi] at hh
    convert hh using 1
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _

end
end MindFormal.ConditionalNewsChain
