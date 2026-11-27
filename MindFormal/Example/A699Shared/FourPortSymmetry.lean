import MindFormal.Example.A699Shared.FourPortMap
import MindFormal.Example.A699Shared.QuietClocks
import MindFormal.Tools.A699Shared.NoTieRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried
open scoped NNReal ENNReal

def parents : Fin 2 ↪ Fin 10 where
  toFun := fun i ↦ ⟨8+i,by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

theorem feature_ne_parent (j : Fin 4) (i : Fin 2) : feature j ≠ parents i := by
  intro h
  have := congrArg Fin.val h
  dsimp [feature,parents] at this
  omega

theorem cue_permute (p : Fin 10 ≃ Fin 10) (j k : Fin 10)
    (hp : p k = j) (U : ℝ) (i : Fin 10) :
    cueActivity {k} U i = cueActivity {j} U (p i) := by
  simp only [cueActivity,Finset.mem_singleton]
  simp only [← hp,p.injective.eq_iff]

theorem probe_permute (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (j k : Fin 4)
    (p : Fin 10 ≃ Fin 10) (hp : p (feature k) = feature j) (t : ℝ) (i : Fin 10) :
    (probe U hU τ (k : ℝ)).input t i = (probe U hU τ (j : ℝ)).input t (p i) := by
  rw [probe_integer,probe_integer]
  simp only [Calendar.pulseThen]
  split_ifs
  · exact cue_permute p _ _ hp U i
  · exact cue_permute p _ _ hp (1/20) i
  · rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- All four integer probes have the same joint L/R clock distribution
at the native plain start. This is full-state covariance, including all
relation and value innovations, under the fixed triangular input map. -/
theorem plain_views_identDistrib (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (H : ℝ≥0) (α : ℝ) (j k : Fin 4) :
    IdentDistrib (quietClocks (probe U hU τ (j : ℝ)) P he G hG parents H α)
      (quietClocks (probe U hU τ (k : ℝ)) P he G hG parents H α) G.μ G.μ := by
  let p := Equiv.swap (feature j) (feature k)
  have hp : p ∘ parents = parents := by
    funext i
    exact Equiv.swap_apply_of_ne_of_ne (feature_ne_parent j i).symm
      (feature_ne_parent k i).symm
  have h := quietClocks_permutation (probe U hU τ (j : ℝ))
    (probe U hU τ (k : ℝ)) P p he G hG parents H α
    (fun t _ i ↦ probe_permute U hU τ j k p (Equiv.swap_apply_right _ _) t i)
  rw [hp] at h
  exact h

/-- Exchanging the unfed parent labels preserves the native joint clock
distribution. Neither label independence nor frozen learning is used. -/
theorem plain_parent_exchange (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (H : ℝ≥0) (α : ℝ) (j : Fin 4) :
    IdentDistrib
      (fun ω i ↦ quietClocks (probe U hU τ (j : ℝ)) P he G hG parents H α ω
        (Equiv.swap 0 1 i))
      (quietClocks (probe U hU τ (j : ℝ)) P he G hG parents H α) G.μ G.μ := by
  let p : Fin 10 ≃ Fin 10 := Equiv.swap 8 9
  have hp : p (feature j) = feature j := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h
    · have := congrArg Fin.val h; dsimp [feature] at this; omega
    · have := congrArg Fin.val h; dsimp [feature] at this; omega
  have h := quietClocks_permutation (probe U hU τ (j : ℝ))
    (probe U hU τ (j : ℝ)) P p he G hG parents H α
    (fun t _ i ↦ probe_permute U hU τ j j p hp t i)
  have hc : p ∘ parents = parents ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> decide
  rw [hc] at h
  exact h

end
end MindFormal.A699Shared.FourPort
