import MindFormal.Chapters.Ch17.A640Standards.HeldPool
import MindFormal.Tools.A640Standards.BinaryCoupling

set_option linter.style.header false

namespace MindFormal.A640Standards.HeldPool
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

def matching (_ : Fin 2) (s : Fin 2 → Bool) : ℝ := if s 0=s 1 then 1 else 0
def dominant (i : Fin 2) (s : Fin 2 → Bool) : ℝ := if s i then 1 else 0

theorem matching_pure (s : Fin 2 → Bool) :
    (∀ i d, matching i (Function.update s i d) ≤ matching i s) ↔ s 0=s 1 := by
  constructor
  · intro h
    have he := h 0 (s 1)
    by_contra hn
    norm_num [matching,hn] at he
  · intro h i d
    simp only [matching,h,ite_true]
    split_ifs <;> norm_num

theorem dominant_pure (s : Fin 2 → Bool) :
    (∀ i d, dominant i (Function.update s i d) ≤ dominant i s) ↔ ∀ i, s i=true := by
  constructor
  · intro h i
    have he := h i true
    cases hi : s i
    · norm_num [dominant,hi] at he
    · rfl
  · intro h i d
    cases d <;> simp [dominant,h]

/-- SM3's settled interpretation is explicitly conditional on the
reached deterministic response law and its product marginals. The law
itself passes exactly the calculated pure-game tests. -/
@[clause "19.63" 4]
theorem result_19_63_4_L641 (c₁ c₂ l : ℝ) (hc : c₁ < c₂)
    (s : Fin 2 → Bool)
    (response₁ : s 0 = decide (l ≤ c₁)) (response₂ : s 1 = decide (l ≤ c₂)) :
    (Games.NashTest (point s) (fun j ↦ point (s j))
      (Games.gamePayoff (fun j ↦ point (s j)) matching) ↔ l≤c₁ ∨ c₂<l) ∧
    (Games.NashTest (point s) (fun j ↦ point (s j))
      (Games.gamePayoff (fun j ↦ point (s j)) dominant) ↔ l≤c₁) := by
  rw [point_nash_iff,point_nash_iff,matching_pure,dominant_pure]
  constructor
  · rw [response₁,response₂]
    by_cases h₁ : l≤c₁ <;> by_cases h₂ : l≤c₂ <;> simp [h₁,h₂] <;> linarith
  · constructor
    · intro h
      have := h 0
      simpa [response₁] using this
    · intro h i
      fin_cases i
      · simp [response₁,h]
      · simp [response₂,h.trans hc.le]

end
end MindFormal.A640Standards.HeldPool
