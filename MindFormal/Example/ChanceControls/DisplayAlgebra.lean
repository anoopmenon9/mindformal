import MindFormal.Example.ChanceControls.Targets
import MindFormal.Tools.ChanceControls.Equilibrium
set_option linter.style.header false

/-! Full-pool identities for the position-symmetric attribute circuit.
No state is asserted to satisfy the reference identities approximately;
the run estimates establish that fact separately. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set Protocol
open scoped BigOperators

theorem support_pool (z : Preparation) (p : Plan) (j : Trial) (b : Bool)
    (s : MindState Content 2 Unit Unit) :
    MindFormal.pool (3/5) (idealInputs z (support p j b) s) =
      Protocol.pool (pair p j) + chi z*(mindActivity s 2 + mindActivity s 3) := by
  cases b <;> cases hs : side p j <;>
    norm_num [MindFormal.pool, idealInputs, support, gamble, position,
      contrastContent, hs, Content, Fin.sum_univ_succ, Protocol.pool] <;> ring

theorem support_contrast (p : Plan) (j : Trial) (b : Bool) :
    support p j b (contrastContent (side p j)) = (6/5)*gap (pair p j) ∧
      support p j b (oppositeContrast (side p j)) = 0 := by
  cases hs : side p j <;> simp [support, contrastContent, oppositeContrast, hs]

theorem ideal_contrast_target (z : Preparation) (p : Plan) (j : Trial) (b : Bool)
    (s : MindState Content 2 Unit Unit) :
    normalizedTarget (3/5) (1/10) (idealInputs z (support p j b) s)
      (contrastContent (side p j)) =
      Arithmetic.contrastTarget (Protocol.pool (pair p j)) (chi z)
        ((6/5)*gap (pair p j)) (mindActivity s 2+mindActivity s 3) := by
  unfold normalizedTarget
  rw [support_pool]
  cases hs : side p j <;>
    simp [idealInputs, support, contrastContent, hs, Arithmetic.contrastTarget]

theorem inactive_target (z : Preparation) (p : Plan) (j : Trial) (b : Bool)
    (s : MindState Content 2 Unit Unit) :
    normalizedTarget (3/5) (1/10) (idealInputs z (support p j b) s)
      (oppositeContrast (side p j)) = 0 := by
  cases hs : side p j <;>
    norm_num [normalizedTarget, idealInputs, support, contrastContent, oppositeContrast, hs]

theorem support_response_prep (p : Plan) (j : Trial) (i : Fin 2) :
    support p j false (command i) = 0 := by
  fin_cases i <;> simp [support, command]

theorem stage_in_trial {j k : Trial} {t : ℝ}
    (hj : t ∈ Ioc (washStart j) (queryStart j + 1)) (hk : t ∈ stageWindow k) : j=k := by
  by_contra hne
  have hn : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · have hr : (j.val : ℝ)+1 ≤ k.val := by exact_mod_cast h
    have hs : ((session j).val : ℝ) ≤ (session k).val := by
      exact_mod_cast (Nat.div_le_div_right h.le : j.val/80 ≤ k.val/80)
    dsimp [stageWindow, prepStart, queryStart, washStart] at hj hk
    linarith [hj.2, hk.1]
  · have hr : (k.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
    have hs : ((session k).val : ℝ) ≤ (session j).val := by
      exact_mod_cast (Nat.div_le_div_right h.le : k.val/80 ≤ j.val/80)
    dsimp [stageWindow, prepStart, queryStart, washStart] at hj hk
    linarith [hk.2, hj.1]

theorem displayed_wash (p : Plan) (j : Trial) {t : ℝ}
    (ht : t ∈ Ioc (washStart j) (prepStart j)) : displayed p t = 0 := by
  apply displayed_off
  intro k hk
  have he : j=k := stage_in_trial
    ⟨ht.1, ht.2.trans (by dsimp [prepStart, queryStart]; linarith)⟩ hk
  subst k
  exact (not_lt_of_ge ht.2) hk.1

theorem displayed_prep (p : Plan) (j : Trial) {t : ℝ}
    (ht : t ∈ Ioc (prepStart j) (queryStart j)) : displayed p t = support p j false := by
  rw [displayed_at p ⟨ht.1, ht.2.trans (by linarith)⟩]
  simp only [decide_eq_false (not_lt_of_ge ht.2)]

theorem displayed_query (p : Plan) (j : Trial) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j + 1)) : displayed p t = support p j true := by
  rw [displayed_at p ⟨by dsimp [prepStart, queryStart] at *; linarith [ht.1], ht.2⟩]
  simp only [decide_eq_true ht.1]

theorem zero_contrast_target (z : Preparation) (s : MindState Content 2 Unit Unit)
    (b : Bool) : normalizedTarget (3/5) (1/10) (idealInputs z 0 s)
      (contrastContent b) = 0 := by
  cases b <;> norm_num [normalizedTarget, idealInputs, contrastContent]

end
end MindFormal.ChanceControls.Native
