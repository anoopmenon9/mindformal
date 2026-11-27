import MindFormal.Example.A595Carried.OpponentFamily
import MindFormal.Example.A595Carried.OpponentWrite

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open OmissionScale OmissionLeading

namespace OpponentFamily
variable (F : OpponentFamily)

theorem prime_unfed (t : ℝ) (ht : t ∈ Ioo F.blankEnd (F.blankEnd + 1)) (i : Fin 3)
    (hi : i ≠ 2) : F.display.input t i=0 := by
  have hu := opponent_prime_input F.choice.R_pos
    (show t ∈ Ioo (1+4*F.R) (2+4*F.R) by
      dsimp only [blankEnd] at ht
      constructor <;> linarith [ht.1,ht.2])
  change (opponentDisplay F.R).input t i=0
  rw [hu]
  fin_cases i <;> simp_all

theorem prime_weights (t : ℝ) (ht : t ∈ Icc F.blankEnd (F.blankEnd + 1)) (i j : Fin 3) :
    |mindRelation ((reference F.parameters F.display).state t) i j| ≤ 1 :=
  (F.weights ⟨F.times.1.trans ht.1,by linarith [ht.2,F.times.2.1,F.times.2.2]⟩ i j).trans
    (by linarith [F.K_small,F.K_pos])

theorem practice_bounds : OpponentBounds F.parameters F.display F.cueStart F.K
    (opponentTail F.R) (opponentEntering F.R) := by
  have hd0 : 0 ≤ tail F.R := by
    unfold tail
    have hR := F.choice.R_pos
    have hm := gain_pos F.R
    positivity
  have hp := Prime.reference_bound F.parameters F.display F.times.1 hd0
    F.prime_unfed F.prime_weights F.prime_initial 1 (by norm_num)
  rw [F.times.2.1] at hp
  refine ⟨by have h := F.times; linarith [h.1,h.2.1],
    ⟨F.K_pos.le,by linarith [F.K_small,F.K_pos]⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold opponentTail
    positivity
  · unfold opponentEntering
    have hm := gain_pos F.R
    positivity
  · intro t ht i j
    exact F.weights ⟨by linarith [ht.1,F.times.1,F.times.2.1],by linarith [ht.2,F.times.2.2]⟩ i j
  · intro t ht
    have hst : t ∈ Icc (2+4*F.R) (3+4*F.R) := by
      dsimp only [cueStart] at ht
      constructor <;> linarith [ht.1,ht.2]
    exact congrFun (opponent_cue_input F.choice.R_pos hst) 0
  · intro t ht i hi
    have hst : t ∈ Icc (2+4*F.R) (3+4*F.R) := by
      dsimp only [cueStart] at ht
      constructor <;> linarith [ht.1,ht.2]
    have hu := opponent_cue_input F.choice.R_pos hst
    change (opponentDisplay F.R).input t i=0
    rw [hu]
    fin_cases i <;> simp_all
  · intro i hi
    have hx := (le_abs_self _).trans (Prime.activity_bound
      ((reference F.parameters F.display).state F.cueStart) i hi)
    apply (hx.trans hp).trans
    unfold opponentTail
    nlinarith [mul_nonneg hd0 (Real.exp_pos 5).le]
  · have hc := Prime.entering_column F.parameters F.display F.times.1 hd0
      F.prime_unfed F.prime_weights F.prime_initial 1 (by decide)
    rw [F.times.2.1,F.column_zero,sub_zero] at hc
    exact hc.trans_eq (by dsimp only [opponentEntering,parameters])

theorem primed_trace : Z1 1/4 ≤ mindTrace ((reference F.parameters F.display).state F.cueStart) 2 () := by
  have hh := Prime.trace_lower F.parameters F.display F.times.1 F.K_pos.le F.small
    (fun s hs ↦ opponent_prime_input F.choice.R_pos (by
      dsimp only [blankEnd] at hs
      constructor <;> linarith [hs.1,hs.2]))
    (fun s hs ↦ F.weights ⟨F.times.1.trans hs.1,by linarith [hs.2,F.times.2.1,F.times.2.2]⟩)
  simpa only [F.times.2.1] using hh

theorem primed_activity : 0 < mindActivity ((reference F.parameters F.display).state F.cueStart) 2 := by
  have hh := Prime.activity_lower F.parameters F.display F.times.1 F.K_pos.le F.small
    (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    (fun s hs ↦ opponent_prime_input F.choice.R_pos (by
      dsimp only [blankEnd] at hs
      constructor <;> linarith [hs.1,hs.2]))
    (fun s hs ↦ F.weights ⟨F.times.1.trans hs.1,by linarith [hs.2,F.times.2.1,F.times.2.2]⟩)
  rw [F.times.2.1] at hh
  exact (div_pos ((filters_positive (by norm_num : (0 : ℝ) < 1)).1.trans
    (filters_positive (by norm_num : (0 : ℝ) < 1)).2.1) (by norm_num)).trans_le hh

end OpponentFamily
end
end MindFormal.A595Carried.Omission
