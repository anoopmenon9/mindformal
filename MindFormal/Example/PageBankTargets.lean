import MindFormal.Example.PageBankArithmetic
set_option linter.style.header false

/-! The four gate patterns' actual normalized targets, retaining every pool term. -/
namespace MindFormal.PageBank
noncomputable section
open Set

/-- The correct native labels; in 11 either A or B decodes to zero. This is
the specification, never a computation used by the received-world router. -/
def correct : Bool → Bool → Fin 3 → Prop
  | false, false, i => i = 2
  | true, false, i => i = 0
  | false, true, i => i = 1
  | true, true, i => i = 0 ∨ i = 1

def targetFloor : Bool → Bool → ℝ
  | false, false => 7852 / 10000
  | true, true => 3725 / 10000
  | _, _ => 7985 / 10000

theorem correct_exists (b₁ b₂ : Bool) : ∃ i, correct b₁ b₂ i := by
  cases b₁ <;> cases b₂ <;> simp [correct]

theorem correct_decodes (b₁ b₂ : Bool) (i : Fin 3) (hi : correct b₁ b₂ i) :
    (i == 2) = !(b₁ || b₂) := by
  cases b₁ <;> cases b₂ <;> fin_cases i <;> simp_all [correct]

theorem targetFloor_gt (b₁ b₂ : Bool) : (37 / 100 : ℝ) < targetFloor b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num [targetFloor]

/-- Positive-part transformation preserves the raw perturbation estimate. -/
theorem input_perturbation {s : ℝ} (hs : 0 < s) (z : MindState (Fin 3) 2 Unit Unit)
    (u q : Fin 3 → ℝ) {W : ℝ} (hz : PhysicalMindState z)
    (hx : ∀ i, mindActivity z i ≤ 1) (hr : ∀ i, mindTrace z i () ≤ 1)
    (hW : ∀ i j, |mindRelation z i j| ≤ W) (hu : 0 ≤ u)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 3) :
    |assembledInputs (canonicalPresenceData (PageFamily.mind (parameters s hs)).drift)
      u q z i - u i| ≤ 3 * W + 1 / 250 := by
  simpa only [parameters, Nat.cast_ofNat, mul_one, add_zero, show
    (1 / 1000 : ℝ) + 3 * (1 / 1000) = 1 / 250 by norm_num, add_assoc] using
    PageFamily.input_perturbation (parameters s hs) z u u q hz hx hr hW hu hu
      (ε := 0) (fun k ↦ by simp) hq i

/-- Every correct target exceeds the entry's printed constant for its
pattern, for every sensory scale U≥600 and every allowed perturbation. -/
theorem gate_target_correct {U : ℝ} (hU : 600 ≤ U) (b₁ b₂ : Bool)
    (J : Fin 3 → ℝ) (hJ : 0 ≤ J)
    (hpert : ∀ i, |J i - PageDelivery.gateInput U b₁ b₂ i| ≤ (31 / 1000) * U)
    (i : Fin 3) (hi : correct b₁ b₂ i) :
    targetFloor b₁ b₂ < normalizedTarget 1 (1 / 10) J i := by
  have hp := pool_pos 1 J (by norm_num) hJ
  have h0 := abs_le.mp (hpert 0)
  have h1 := abs_le.mp (hpert 1)
  have h2 := abs_le.mp (hpert 2)
  have hc : (targetFloor b₁ b₂ + 1 / 10) * pool 1 J < J i := by
    cases b₁ <;> cases b₂ <;> fin_cases i <;> norm_num [correct] at hi <;>
      norm_num [targetFloor, PageDelivery.gateInput, pool, Fin.sum_univ_succ]
        at h0 h1 h2 ⊢ <;> linarith
  have hshare := (lt_div_iff₀ hp).mpr hc
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- The largest wrong share is bounded by the printed 1.031/(11−.062),
including the 00 case with two zero offered inputs. -/
theorem gate_wrong_share {U : ℝ} (hU : 600 ≤ U) (b₁ b₂ : Bool)
    (J : Fin 3 → ℝ) (hJ : 0 ≤ J)
    (hpert : ∀ i, |J i - PageDelivery.gateInput U b₁ b₂ i| ≤ (31 / 1000) * U)
    (i : Fin 3) (hi : ¬ correct b₁ b₂ i) :
    J i / pool 1 J ≤ (1031 / 1000) / (11 - 2 * (31 / 1000)) := by
  apply (div_le_iff₀ (pool_pos 1 J (by norm_num) hJ)).mpr
  have h0 := abs_le.mp (hpert 0)
  have h1 := abs_le.mp (hpert 1)
  have h2 := abs_le.mp (hpert 2)
  have hn0 : (0 : ℝ) ≤ J 0 := hJ 0
  have hn1 : (0 : ℝ) ≤ J 1 := hJ 1
  have hn2 : (0 : ℝ) ≤ J 2 := hJ 2
  cases b₁ <;> cases b₂ <;> fin_cases i <;> norm_num [correct] at hi <;>
    norm_num [PageDelivery.gateInput, pool, Fin.sum_univ_succ]
      at h0 h1 h2 ⊢ <;> linarith

/-- Every wrong actual target is zero, despite recurrence, focus and value. -/
theorem gate_target_wrong {U : ℝ} (hU : 600 ≤ U) (b₁ b₂ : Bool)
    (J : Fin 3 → ℝ) (hJ : 0 ≤ J)
    (hpert : ∀ i, |J i - PageDelivery.gateInput U b₁ b₂ i| ≤ (31 / 1000) * U)
    (i : Fin 3) (hi : ¬ correct b₁ b₂ i) : normalizedTarget 1 (1 / 10) J i = 0 := by
  apply max_eq_right
  have hh := (gate_wrong_share hU b₁ b₂ J hJ hpert i hi).trans_lt target_numbers.2.2.2
  linarith

end
end MindFormal.PageBank
