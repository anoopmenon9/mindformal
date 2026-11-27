/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.AdmittedMind
set_option linter.style.header false

/-! Paper 2, attention timing, §7: the prepared readout (24). For finitely many value points `P ℓ`
in `ℝ²` with assigned scores `υ ℓ`, `Y(v) = min_{ℓ'} {υ ℓ' + L_Y Σ_d [P ℓ' d − v_d]₊}` with
`L_Y = max(1, max_{υ ℓ > υ ℓ'} (υ ℓ − υ ℓ')/Σ_d [P ℓ' d − P ℓ d]₊)`. When every higher-scored point
has a positive deficit, `Y` interpolates the scores, is globally Lipschitz, nonincreasing in each
value element and constant in activity: IV's signature, nothing added. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The coordinate deficit `Σ_d [P ℓ' d − v_d]₊`. -/
def deficit (p v : Fin 2 → ℝ) : ℝ := ∑ d, max (p d - v d) 0

/-- (24)'s constant `L_Y`. -/
def readConst (P : I → Fin 2 → ℝ) (υ : I → ℝ) : ℝ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty fun q : I × I ↦
    if υ q.2 < υ q.1 then (υ q.1 - υ q.2) / deficit (P q.2) (P q.1) else 0)

/-- (24)'s readout on value pairs. -/
def readValue (P : I → Fin 2 → ℝ) (υ : I → ℝ) (v : Fin 2 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun ℓ ↦ υ ℓ + readConst P υ * deficit (P ℓ) v

theorem deficit_nonneg (p v : Fin 2 → ℝ) : 0 ≤ deficit p v :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

theorem readConst_pos (P : I → Fin 2 → ℝ) (υ : I → ℝ) : 0 < readConst P υ :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- A positive part moves by at most the change of its argument. -/
theorem deficit_change (p v w : Fin 2 → ℝ) :
    deficit p v ≤ deficit p w + ∑ d, |v d - w d| := by
  unfold deficit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  have := le_abs_self (v d - w d)
  have := neg_abs_le (v d - w d)
  simp only [max_def]
  split_ifs <;> linarith

/-- **Interpolation (lower half).** If every higher-scored point has a positive deficit, every term
of `Y` at `v` is at least `υ ℓ − L_Y Σ_d |v_d − P ℓ d|`. -/
theorem readValue_lower (P : I → Fin 2 → ℝ) (υ : I → ℝ)
    (hdef : ∀ ℓ ℓ', υ ℓ' < υ ℓ → 0 < deficit (P ℓ') (P ℓ)) (ℓ : I) (v : Fin 2 → ℝ) :
    υ ℓ - readConst P υ * ∑ d, |v d - P ℓ d| ≤ readValue P υ v := by
  unfold readValue
  apply Finset.le_inf'
  intro ℓ' _
  have hL := readConst_pos P υ
  have hpair : υ ℓ ≤ υ ℓ' + readConst P υ * deficit (P ℓ') (P ℓ) := by
    by_cases h : υ ℓ' < υ ℓ
    · have hd := hdef ℓ ℓ' h
      have hle : (υ ℓ - υ ℓ') / deficit (P ℓ') (P ℓ) ≤ readConst P υ := by
        refine le_trans ?_ (le_max_right _ _)
        refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (ℓ, ℓ')))
        simp only [h, ite_true, le_refl]
      rw [div_le_iff₀ hd] at hle
      linarith
    · push Not at h
      have := mul_nonneg hL.le (deficit_nonneg (P ℓ') (P ℓ))
      linarith
  have hch := deficit_change (P ℓ') (P ℓ) v
  have hsym : ∑ d, |P ℓ d - v d| = ∑ d, |v d - P ℓ d| :=
    Finset.sum_congr rfl fun d _ ↦ abs_sub_comm _ _
  rw [hsym] at hch
  have := mul_le_mul_of_nonneg_left hch hL.le
  nlinarith

/-- **Interpolation (upper half).** `Y(v) ≤ υ ℓ + L_Y Σ_d |v_d − P ℓ d|`. -/
theorem readValue_upper (P : I → Fin 2 → ℝ) (υ : I → ℝ) (ℓ : I) (v : Fin 2 → ℝ) :
    readValue P υ v ≤ υ ℓ + readConst P υ * ∑ d, |v d - P ℓ d| := by
  unfold readValue
  refine (Finset.inf'_le _ (Finset.mem_univ ℓ)).trans ?_
  have hL := readConst_pos P υ
  have : deficit (P ℓ) v ≤ ∑ d, |v d - P ℓ d| := by
    unfold deficit
    apply Finset.sum_le_sum
    intro d _
    exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
  nlinarith

/-- Exact interpolation at the data. -/
theorem readValue_data (P : I → Fin 2 → ℝ) (υ : I → ℝ)
    (hdef : ∀ ℓ ℓ', υ ℓ' < υ ℓ → 0 < deficit (P ℓ') (P ℓ)) (ℓ : I) :
    readValue P υ (P ℓ) = υ ℓ := by
  have h1 := readValue_lower P υ hdef ℓ (P ℓ)
  have h2 := readValue_upper P υ ℓ (P ℓ)
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero, sub_zero, add_zero] at h1 h2
  linarith

/-- `Y` is globally Lipschitz in the value pair, with constant `L_Y` for the ℓ¹ distance. -/
theorem readValue_lipschitz (P : I → Fin 2 → ℝ) (υ : I → ℝ) (v w : Fin 2 → ℝ) :
    |readValue P υ v - readValue P υ w| ≤ readConst P υ * ∑ d, |v d - w d| := by
  have hL := readConst_pos P υ
  have key : ∀ a b : Fin 2 → ℝ, readValue P υ a ≤ readValue P υ b +
      readConst P υ * ∑ d, |a d - b d| := by
    intro a b
    obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun ℓ ↦ υ ℓ + readConst P υ * deficit (P ℓ) b)
    have h1 : readValue P υ a ≤ υ ℓ + readConst P υ * deficit (P ℓ) a :=
      Finset.inf'_le _ (Finset.mem_univ ℓ)
    have h2 := deficit_change (P ℓ) a b
    have h3 : readValue P υ b = υ ℓ + readConst P υ * deficit (P ℓ) b := hℓ
    have := mul_le_mul_of_nonneg_left h2 hL.le
    linarith
  rw [abs_le]
  constructor
  · have := key w v
    have hsym : ∑ d, |w d - v d| = ∑ d, |v d - w d| :=
      Finset.sum_congr rfl fun d _ ↦ abs_sub_comm _ _
    rw [hsym] at this
    linarith
  · linarith [key v w]

/-- `Y` is nonincreasing in each value element. -/
theorem readValue_antitone (P : I → Fin 2 → ℝ) (υ : I → ℝ) (d : Fin 2) (v : Fin 2 → ℝ) :
    Antitone (fun r : ℝ ↦ readValue P υ (Function.update v d r)) := by
  intro r r' hrr
  unfold readValue
  apply Finset.le_inf'
  intro ℓ _
  refine (Finset.inf'_le _ (Finset.mem_univ ℓ)).trans ?_
  have hL := readConst_pos P υ
  have : deficit (P ℓ) (Function.update v d r') ≤ deficit (P ℓ) (Function.update v d r) := by
    unfold deficit
    apply Finset.sum_le_sum
    intro e _
    by_cases he : e = d
    · subst he
      simp only [Function.update_self]
      exact max_le_max (by linarith) le_rfl
    · simp only [Function.update_of_ne he, le_refl]
  nlinarith

/-- `Y` is nonincreasing in the coordinatewise order of value pairs. -/
theorem readValue_anti (P : I → Fin 2 → ℝ) (υ : I → ℝ) {w w' : Fin 2 → ℝ}
    (h : ∀ d, w d ≤ w' d) : readValue P υ w' ≤ readValue P υ w := by
  unfold readValue
  apply Finset.le_inf'
  intro ℓ _
  refine (Finset.inf'_le _ (Finset.mem_univ ℓ)).trans ?_
  have hL := readConst_pos P υ
  have : deficit (P ℓ) w' ≤ deficit (P ℓ) w :=
    Finset.sum_le_sum fun d _ ↦ max_le_max (by linarith [h d]) le_rfl
  nlinarith

/-- The value pair read from IV's argument. -/
def readPair (z : NativeReadState 2 Unit) : Fin 2 → ℝ := fun d ↦ z.val.2 d ()

theorem readPair_dist (z z' : NativeReadState 2 Unit) :
    ∑ d, |readPair z d - readPair z' d| ≤ 2 * dist z z' := by
  have h (d : Fin 2) : |readPair z d - readPair z' d| ≤ dist z z' := by
    have h1 : dist (z.val.2 d ()) (z'.val.2 d ()) ≤ dist z.val.2 z'.val.2 :=
      (dist_le_pi_dist _ _ d).trans' (dist_le_pi_dist (z.val.2 d) (z'.val.2 d) ())
    have h2 : dist z.val.2 z'.val.2 ≤ dist z.val z'.val :=
      (le_max_right _ _).trans_eq Prod.dist_eq.symm
    rw [← Real.dist_eq]
    exact h1.trans (h2.trans (le_of_eq rfl))
  rw [Fin.sum_univ_two]
  linarith [h 0, h 1]

/-- (24) as IV's attention read: constant in activity. -/
def scheduleRead (P : I → Fin 2 → ℝ) (υ : I → ℝ) : C(NativeReadState 2 Unit, ℝ) :=
  ⟨fun z ↦ readValue P υ (readPair z), by
    apply LipschitzWith.continuous (K := (2 * readConst P υ).toNNReal)
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [Real.dist_eq, Real.coe_toNNReal _ (by have := readConst_pos P υ; positivity)]
    refine (readValue_lipschitz P υ _ _).trans ?_
    have := readPair_dist z z'
    have hL := readConst_pos P υ
    nlinarith⟩

theorem scheduleRead_lipschitz (P : I → Fin 2 → ℝ) (υ : I → ℝ) :
    LipschitzWith (2 * readConst P υ).toNNReal (scheduleRead P υ) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [Real.dist_eq, Real.coe_toNNReal _ (by have := readConst_pos P υ; positivity)]
  refine (readValue_lipschitz P υ _ _).trans ?_
  have := readPair_dist z z'
  have hL := readConst_pos P υ
  nlinarith

end
end MindFormal.A1029AttentionTiming
