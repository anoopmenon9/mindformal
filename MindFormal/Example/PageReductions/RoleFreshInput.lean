import MindFormal.Example.PageReductions.RoleCalendar
set_option linter.style.header false

/-! Old examples never display the reserved atoms; this is an input fact,
not a claim that their noisy relation coordinates have remained zero. -/
namespace MindFormal.PageReductions.Role
noncomputable section
open Set MeasureTheory Page
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N n : ℕ}

theorem display_fresh (ports : Labels n ↪ Fin N) (teacher : Fin n → Bool)
    (U : ℝ) (k : Fin (n * 6)) (r : Fin 2) : display ports teacher U k (freshPair ports r) = 0 := by
  unfold display
  split_ifs with h
  · have hword : ∀ s : Fin 5, sentence ports (oldPair ports (finProdFinEquiv.symm k).1) s ≠
    freshPair ports r := by
      intro s
      unfold sentence
      split_ifs <;> fin_cases r <;> simp [oldPair,freshPair,ports.injective.eq_iff]
    exact ite_eq_right (Ne.symm (hword _))
  · fin_cases r <;> cases hteacher : teacher (finProdFinEquiv.symm k).1 <;>
      simp [mask,demo,oldPair,freshPair,rolePort,ports.injective.eq_iff]

theorem calendar_fresh (ports : Labels n ↪ Fin N) (teacher : Fin n → Bool)
    (U : ℝ) {d de b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ de)
    (t : ℝ) (r : Fin 2) :
    stepSignal (pulseCut (displayStart d de b) (displayEnd d de b))
      (pulseJump (display ports teacher U)) t (freshPair ports r) = 0 := by
  rw [pulse_steps _ _ _ (display_order hd he)]
  simp only [display_fresh,ite_self,Finset.sum_const_zero]

/-- Novel loading uses precisely the matching-premise five-word form. -/
def novelDisplay (ports : Labels n ↪ Fin N) (U : ℝ) (k : Fin 5) : Fin N → ℝ :=
  Fading.membershipInput U (sentence ports (freshPair ports) k)

def novelStart (d : ℝ) (k : Fin 5) : ℝ := k.val*d
def novelEnd (d : ℝ) (k : Fin 5) : ℝ := (k.val+1)*d

theorem novel_bounds (ports : Labels n ↪ Fin N) {U : ℝ} (hU : 0 ≤ U) (k : Fin 5) (i : Fin N) :
    0 ≤ novelDisplay ports U k i ∧ novelDisplay ports U k i ≤ U := by
  unfold novelDisplay Fading.membershipInput
  split_ifs <;> exact ⟨by linarith,by linarith⟩

theorem novel_nonneg {d : ℝ} (hd : 0 ≤ d) (k : Fin 5) : 0 ≤ novelStart d k := by
  unfold novelStart
  positivity

theorem novel_order {d : ℝ} (hd : 0 ≤ d) (k : Fin 5) : novelStart d k ≤ novelEnd d k := by
  unfold novelStart novelEnd
  linarith

theorem novel_complete {d : ℝ} (hd : 0 ≤ d) (k : Fin 5) : novelEnd d k ≤ 5*d := by
  have hk : (k.val:ℝ)+1 ≤ 5 := by exact_mod_cast k.isLt
  exact mul_le_mul_of_nonneg_right hk hd

theorem novel_disjoint {d : ℝ} (hd : 0 < d) :
    Pairwise fun j k : Fin 5 ↦ Disjoint (Ioc (novelStart d j) (novelEnd d j))
      (Ioc (novelStart d k) (novelEnd d k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  rintro t ⟨hj1,hj2⟩ ⟨hk1,hk2⟩
  simp only [novelStart,novelEnd] at hj1 hj2 hk1 hk2
  have hv : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hh | hh
  · have hh' : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast hh
    nlinarith
  · have hh' : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast hh
    nlinarith

end
end MindFormal.PageReductions.Role
