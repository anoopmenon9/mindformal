import Mathlib
set_option linter.style.header false

namespace MindFormal.FiniteDecision
noncomputable section
open scoped BigOperators
variable {A : Type*} [Fintype A]

/-- A finite distribution, with omissions included as labels when scored. -/
def Probability (p : A → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1
def mean (p u : A → ℝ) := ∑ a, p a * u a
def BestReply (p u : A → ℝ) : Prop := ∀ q, Probability q → mean q u ≤ mean p u

/-- Testing every pure deviation is equivalent to testing every mixed
deviation. This is the payoff test; product play and an actual payoff
calibration remain separate obligations in a game application. -/
theorem bestReply_iff (p u : A → ℝ) : BestReply p u ↔ ∀ a, u a ≤ mean p u := by
  classical
  constructor
  · intro h a
    have hq : Probability (fun b ↦ if b = a then (1 : ℝ) else 0) := by
      constructor
      · intro b; dsimp; split_ifs <;> norm_num
      · simp
    simpa [mean] using h _ hq
  · intro h q hq
    calc
      mean q u ≤ ∑ a, q a * mean p u := Finset.sum_le_sum
        (fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (hq.1 a))
      _ = mean p u := by rw [← Finset.sum_mul, hq.2, one_mul]

/-- OM2.2: zero payoff regret is exactly the complete best-response test. -/
theorem zero_regret_iff [Nonempty A] (p u : A → ℝ) (hp : Probability p) :
    Finset.univ.sup' Finset.univ_nonempty u - mean p u = 0 ↔ BestReply p u := by
  have havg : mean p u ≤ Finset.univ.sup' Finset.univ_nonempty u := by
    calc
      _ ≤ ∑ a, p a * Finset.univ.sup' Finset.univ_nonempty u :=
        Finset.sum_le_sum (fun a _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' u (Finset.mem_univ a)) (hp.1 a))
      _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  rw [bestReply_iff]
  constructor
  · intro h a
    have := Finset.le_sup' u (Finset.mem_univ a)
    linarith
  · intro h
    have hmax : Finset.univ.sup' Finset.univ_nonempty u ≤ mean p u :=
      (Finset.sup'_le_iff _ _).mpr (fun a _ ↦ h a)
    linarith

omit [Fintype A] in
/-- Calibrating all payoff contrasts is equivalent to a common offset;
absolute value levels need not match. -/
theorem contrasts_iff_offset [Nonempty A] (u v : A → ℝ) :
    (∀ a b, u a - u b = v a - v b) ↔ ∃ c, ∀ a, u a = v a + c := by
  constructor
  · intro h
    let b : A := Classical.choice inferInstance
    exact ⟨u b - v b, fun a ↦ by linarith [h a b]⟩
  · rintro ⟨c, h⟩ a b
    rw [h a, h b]; ring

/-- OM2.6: one-recommendation replacements suffice for every deterministic
signal-dependent deviation, and are necessary. The diagonal gains are zero.
The entries can be the unnormalized expectations from a dependent joint law. -/
theorem obedience_iff (gain : A → A → ℝ) (hdiag : ∀ a, gain a a = 0) :
    (∀ a b, 0 ≤ gain a b) ↔ ∀ f : A → A, 0 ≤ ∑ a, gain a (f a) := by
  classical
  constructor
  · intro h f; exact Finset.sum_nonneg (fun a _ ↦ h a (f a))
  · intro h a b
    have ht := h (Function.update id a b)
    have he : (∑ c, gain c (Function.update id a b c)) = gain a b := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        simp [Function.update_of_ne hca, hdiag]
      · simp
    rwa [he] at ht

/-- Randomized deviations are convex combinations at each actual signal. -/
theorem randomized_obedience (gain : A → A → ℝ) (hg : ∀ a b, 0 ≤ gain a b)
    (q : A → A → ℝ) (hq : ∀ a b, 0 ≤ q a b) :
    0 ≤ ∑ a, ∑ b, q a b * gain a b :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hq a b) (hg a b)

/-- OM2.5: feedback equality retains exactly the declared linear channel's
kernel fiber. This says nothing about unobserved off-path optimality. -/
theorem feedback_fiber {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (b t : V) :
    L b = L t ↔ b - t ∈ LinearMap.ker L := by
  simp [LinearMap.mem_ker, map_sub, sub_eq_zero]

end
end MindFormal.FiniteDecision
