import MindFormal.Example.PageRoleArithmetic
import MindFormal.Equations.FinitePulses
set_option linter.style.header false

/-! The two old examples, the novel example and the ready blank. -/
namespace MindFormal.PageRole
noncomputable section
open Set Page PageFamily
open scoped NNReal BigOperators

def startTick : Fin 17 → ℕ := ![0,1,2,3,4,5,16,17,18,19,20,21,32,33,34,35,36]
def endTick : Fin 17 → ℕ := ![1,2,3,4,5,15,17,18,19,20,21,31,33,34,35,36,37]
def pulseStart (k : Fin 17) : ℝ := startTick k / 10
def pulseEnd (k : Fin 17) : ℝ := endTick k / 10

def roleName (right : Bool) : Fin 11 := if right then 4 else 3
def novelName (right : Bool) : Fin 11 := if right then 10 else 9
def demoMask (taught : Option Bool) (a b : Fin 11) : Finset (Fin 11) :=
  match taught with
  | none => ∅
  | some r => {2, if r then b else a, roleName r}

def mask (taught : Option Bool) : Fin 17 → Finset (Fin 11) :=
  ![{0},{5},{1},{6},{5},demoMask taught 5 6,
    {0},{7},{1},{8},{7},demoMask taught 7 8,{0},{9},{1},{10},{9}]

def displayVector (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (k : Fin 17) (i : Fin 11) : ℝ := if π.symm i ∈ mask taught k then 1 else 0

def cut : Fin 17 × Bool → ℝ := pulseCut pulseStart pulseEnd
def inputJump (π : Equiv.Perm (Fin 11)) (taught : Option Bool) :=
  pulseJump (displayVector π taught)
def targetJump (π : Equiv.Perm (Fin 11)) (taught : Option Bool) :=
  pulseJump (fun k ↦ normalizedTarget 1 (parameters π).activity.g (displayVector π taught k))
def display (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (t : ℝ) : Fin 11 → ℝ :=
  stepSignal cut (inputJump π taught) t
def target (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (t : ℝ) : Fin 11 → ℝ :=
  stepSignal cut (targetJump π taught) t
def demoStart (k : Fin 2) : ℝ := if k = 0 then 1 / 2 else 21 / 10
def demoIndex (k : Fin 2) : Fin 17 := if k = 0 then 5 else 11

theorem ticks : (∀ k, startTick k < endTick k) ∧
    (∀ k l, k < l → endTick k ≤ startTick l) ∧ (∀ k, endTick k ≤ 37) := by
  decide

theorem pulseStart_nonneg (k : Fin 17) : 0 ≤ pulseStart k := by
  unfold pulseStart
  positivity

theorem pulse_order (k : Fin 17) : pulseStart k ≤ pulseEnd k := by
  unfold pulseStart pulseEnd
  exact div_le_div_of_nonneg_right (by exact_mod_cast (ticks.1 k).le) (by norm_num)

theorem pulse_disjoint : Pairwise fun k l ↦
    Disjoint (Ioc (pulseStart k) (pulseEnd k)) (Ioc (pulseStart l) (pulseEnd l)) := by
  intro k l hkl
  have hordered {k l : Fin 17} (h : k < l) : pulseEnd k ≤ pulseStart l := by
    unfold pulseEnd pulseStart
    exact div_le_div_of_nonneg_right (by exact_mod_cast ticks.2.1 k l h) (by norm_num)
  rcases lt_or_gt_of_ne hkl with h | h
  · exact Set.disjoint_left.mpr fun t ht hl ↦ (not_lt_of_ge (ht.2.trans (hordered h))) hl.1
  · exact Set.disjoint_left.mpr fun t ht hl ↦ (not_lt_of_ge (hl.2.trans (hordered h))) ht.1

theorem cut_nonneg (k : Fin 17 × Bool) : 0 ≤ cut k := by
  rcases k with ⟨k,b⟩
  cases b
  · exact pulseStart_nonneg k
  · exact (pulseStart_nonneg k).trans (pulse_order k)

theorem display_bounds (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (t : ℝ) (i : Fin 11) :
    0 ≤ display π taught t i ∧ display π taught t i ≤ 1 := by
  apply pulse_bounds pulseStart pulseEnd _ (by norm_num) pulse_order pulse_disjoint
  intro k j
  unfold displayVector
  split_ifs <;> norm_num

theorem display_model (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (t : ℝ) :
    normalizedTarget (parameters π).activity.σ (parameters π).activity.g (display π taught t) =
      target π taught t :=
  pulse_model pulseStart pulseEnd _ (parameters π).activity.g_pos.le pulse_order pulse_disjoint t

theorem vector_sum (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (k : Fin 17) :
    (∑ i, displayVector π taught k i) = (mask taught k).card := by
  classical
  rw [← Equiv.sum_comp π]
  simp [displayVector]

theorem vector_target (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (k : Fin 17)
    (i : Fin 11) :
    normalizedTarget 1 (parameters π).activity.g (displayVector π taught k) i =
      if π.symm i ∈ mask taught k then
        max (1 / (1 + (mask taught k).card) - (parameters π).activity.g) 0 else 0 := by
  classical
  unfold normalizedTarget pool
  rw [vector_sum]
  by_cases hi : π.symm i ∈ mask taught k
  · simp [displayVector, hi]
  · simp [displayVector, hi, (parameters π).activity.g_pos.le]

theorem target_norm (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (k : Fin 17) :
    ‖normalizedTarget 1 (parameters π).activity.g (displayVector π taught k)‖ ≤ 1 / 2 := by
  classical
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  intro i
  rw [Real.norm_eq_abs, vector_target]
  split_ifs with hi
  · rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le _ (by norm_num)
    have hc : (1 : ℝ) ≤ (mask taught k).card := by
      exact_mod_cast Finset.one_le_card.mpr ⟨π.symm i, hi⟩
    have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ 1 + (mask taught k).card by linarith)
    linarith [(parameters π).activity.g_pos]
  · norm_num

theorem variation_bound (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (t : ℝ) :
    jumpVariation cut (targetJump π taught) t ≤ 20 := by
  have h := pulse_variation pulseStart pulseEnd _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (target_norm π taught) t
  exact h.trans (by norm_num)

theorem demo_intervals :
    (∀ k, 0 ≤ demoStart k) ∧ (∀ k, demoStart k + 1 ≤ acquisitionEnd) ∧
    (Pairwise fun k l ↦ Disjoint (Ioc (demoStart k) (demoStart k + 1))
      (Ioc (demoStart l) (demoStart l + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num [demoStart]
  · intro k; fin_cases k <;> norm_num [demoStart, acquisitionEnd]
  · intro k l h
    fin_cases k <;> fin_cases l <;> simp_all [demoStart]
    all_goals norm_num

theorem teaching_plateau (π : Equiv.Perm (Fin 11)) (r : Bool) (k : Fin 2)
    {t : ℝ} (ht : t ∈ Ioc (demoStart k) (demoStart k + 1)) :
    display π (some r) t (π (roleName r)) = 1 ∧
    target π (some r) t (π (roleName r)) = demoTarget ∧
    target π (some r) t (π 2) = demoTarget := by
  have hi : t ∈ Ioc (pulseStart (demoIndex k)) (pulseEnd (demoIndex k)) := by
    fin_cases k <;>
      norm_num [demoStart, demoIndex, pulseStart, pulseEnd, startTick, endTick] at ht ⊢
    all_goals exact ht
  have hu := pulse_value pulseStart pulseEnd (displayVector π (some r))
    pulse_order pulse_disjoint hi
  have hx := pulse_value pulseStart pulseEnd
    (fun k ↦ normalizedTarget 1 (parameters π).activity.g (displayVector π (some r) k))
    pulse_order pulse_disjoint hi
  change stepSignal (pulseCut pulseStart pulseEnd) (pulseJump (displayVector π (some r)))
    t (π (roleName r)) = 1 ∧ _
  unfold target cut targetJump
  rw [hu, hx]
  simp only [vector_target, Equiv.symm_apply_apply]
  fin_cases k <;> cases r <;>
    norm_num [demoIndex, displayVector, mask, demoMask, roleName, demoTarget, parameters]

theorem wrong_absent (π : Equiv.Perm (Fin 11)) (r : Bool) (i : Fin 11)
    (hi : (parameters π).outputs i = true) (hne : i ≠ π (roleName r)) :
    i ≠ π 2 ∧ ∀ t, display π (some r) t i = 0 := by
  have he : i = π (roleName (!r)) := by
    have hh : i = π 3 ∨ i = π 4 := by simpa [parameters] using hi
    cases r <;> simp only [roleName, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ↓reduceIte] at hne ⊢ <;> tauto
  subst i
  constructor
  · cases r <;> simp [roleName, π.injective.eq_iff]
  · intro t
    unfold display cut inputJump
    rw [pulse_steps pulseStart pulseEnd _ pulse_order]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs
    · change displayVector π (some r) k (π (roleName (!r))) = 0
      simp only [displayVector, Equiv.symm_apply_apply]
      have hn : roleName (!r) ∉ mask (some r) k := by
        cases r <;> fin_cases k <;> decide
      simp [hn]
    · rfl

theorem display_blank (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    {t : ℝ} (ht : (blankStart : ℝ) < t) : display π taught t = 0 := by
  apply pulse_zero pulseStart pulseEnd _ pulse_order
  intro k hk
  have hb : pulseEnd k ≤ (blankStart : ℝ) := by
    have hh : (endTick k : ℝ) ≤ 37 := by exact_mod_cast ticks.2.2 k
    norm_num [pulseEnd, blankStart]
    linarith
  linarith [hk.2]

/-- Removing the two demonstrations leaves both command contents absent
from the primitive display, while retaining all fifteen word exposures. -/
theorem no_demo_role_absent (π : Equiv.Perm (Fin 11)) (i : Fin 11)
    (hi : (parameters π).outputs i = true) (t : ℝ) :
    display π none t i = 0 := by
  have hh : i = π 3 ∨ i = π 4 := by simpa [parameters] using hi
  unfold display cut inputJump
  rw [pulse_steps pulseStart pulseEnd _ pulse_order]
  apply Finset.sum_eq_zero
  intro k _
  split_ifs
  · rcases hh with rfl | rfl <;> simp only [displayVector, Equiv.symm_apply_apply]
    all_goals
      have hn : (3 : Fin 11) ∉ mask none k ∧ (4 : Fin 11) ∉ mask none k := by
        fin_cases k <;> decide
      simp [hn]
  · rfl

end
end MindFormal.PageRole
