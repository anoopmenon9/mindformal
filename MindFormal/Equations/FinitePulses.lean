import MindFormal.Tools.StepConvolution
import MindFormal.Equations.Basic
set_option linter.style.header false

/-! Finite disjoint displays, represented by the existing finite-step functions. -/
namespace MindFormal.Page
noncomputable section
open Set
open scoped BigOperators
variable {K : Type*} [Fintype K] {N : ℕ}

def pulseCut (a b : K → ℝ) (k : K × Bool) : ℝ := if k.2 then b k.1 else a k.1

def pulseJump (v : K → Fin N → ℝ) (k : K × Bool) (i : Fin N) : ℝ :=
  if k.2 then -v k.1 i else v k.1 i

theorem pulse_steps (a b : K → ℝ) (v : K → Fin N → ℝ)
    (hab : ∀ k, a k ≤ b k) (t : ℝ) (i : Fin N) :
    stepSignal (pulseCut a b) (pulseJump v) t i =
      ∑ k, if t ∈ Ioc (a k) (b k) then v k i else 0 := by
  classical
  simp only [stepSignal, Fintype.sum_prod_type, Fintype.sum_bool, pulseCut, pulseJump,
    Bool.false_eq_true, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ha : a k < t <;> by_cases hb : b k < t
  · simp [stepJump, ha, hb, not_le.mpr hb]
  · simp [stepJump, ha, hb, not_lt.mp hb]
  · exact False.elim (ha ((hab k).trans_lt hb))
  · simp [stepJump, ha, hb]

theorem pulse_value (a b : K → ℝ) (v : K → Fin N → ℝ)
    (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    {k : K} {t : ℝ} (ht : t ∈ Ioc (a k) (b k)) :
    stepSignal (pulseCut a b) (pulseJump v) t = v k := by
  classical
  funext i
  rw [pulse_steps a b v hab t i]
  rw [Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hj
    have hn : t ∉ Ioc (a j) (b j) :=
      fun h ↦ Set.disjoint_left.mp (hdis hj) h ht
    simp [hn]
  · simp

theorem pulse_zero (a b : K → ℝ) (v : K → Fin N → ℝ)
    (hab : ∀ k, a k ≤ b k) {t : ℝ} (ht : ∀ k, t ∉ Ioc (a k) (b k)) :
    stepSignal (pulseCut a b) (pulseJump v) t = 0 := by
  funext i
  simp [pulse_steps a b v hab t i, ht]

theorem pulse_model (a b : K → ℝ) (v : K → Fin N → ℝ) {σ g : ℝ}
    (hg : 0 ≤ g) (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l))) (t : ℝ) :
    normalizedTarget σ g (stepSignal (pulseCut a b) (pulseJump v) t) =
      stepSignal (pulseCut a b) (pulseJump (fun k ↦ normalizedTarget σ g (v k))) t := by
  classical
  by_cases ht : ∃ k, t ∈ Ioc (a k) (b k)
  · obtain ⟨k, hk⟩ := ht
    rw [pulse_value a b v hab hdis hk, pulse_value a b _ hab hdis hk]
  · have hn : ∀ k, t ∉ Ioc (a k) (b k) := by simpa using ht
    rw [pulse_zero a b v hab hn, pulse_zero a b _ hab hn]
    ext i
    simp [normalizedTarget, pool, max_eq_right (neg_nonpos.mpr hg)]

theorem pulse_bounds (a b : K → ℝ) (v : K → Fin N → ℝ) {U : ℝ}
    (hU : 0 ≤ U) (hab : ∀ k, a k ≤ b k)
    (hdis : Pairwise fun k l ↦ Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (hv : ∀ k i, 0 ≤ v k i ∧ v k i ≤ U) (t : ℝ) (i : Fin N) :
    0 ≤ stepSignal (pulseCut a b) (pulseJump v) t i ∧
      stepSignal (pulseCut a b) (pulseJump v) t i ≤ U := by
  classical
  by_cases ht : ∃ k, t ∈ Ioc (a k) (b k)
  · obtain ⟨k, hk⟩ := ht
    rw [pulse_value a b v hab hdis hk]
    exact hv k i
  · have hn : ∀ k, t ∉ Ioc (a k) (b k) := by simpa using ht
    rw [pulse_zero a b v hab hn]
    exact ⟨le_rfl, hU⟩

theorem pulse_variation (a b : K → ℝ) (v : K → Fin N → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ k, ‖v k‖ ≤ C) (t : ℝ) :
    jumpVariation (pulseCut a b) (pulseJump v) t ≤ 2 * Fintype.card K * C := by
  classical
  calc
    _ ≤ ∑ _k : K × Bool, C := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs
      · have he : ‖pulseJump v k‖ = ‖v k.1‖ := by
          rcases k with ⟨k, b⟩
          cases b
          · rfl
          · change ‖-v k‖ = ‖v k‖
            exact norm_neg _
        rw [he]
        exact hv k.1
      · exact hC
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

end
end MindFormal.Page
