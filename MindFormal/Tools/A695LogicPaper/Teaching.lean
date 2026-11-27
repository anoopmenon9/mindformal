import MindFormal.Tools.A652Semantic.Teaching

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory A617Judgment.Episodes
open scoped BigOperators
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem baseline_total {ν : ℝ} (hν : 0 < ν) (A : ℝ) (world : ℝ → Fin N)
    (hm : ∀ i,MeasurableSet {s | world s=i}) (t : ℝ) :
    (∑ i,baselineX ν A world i t)=A*(1-Real.exp (-ν*t)) := by
  have hs (s : ℝ) : (∑ i,portSignal A world i s)=A := by
    rw [Finset.sum_eq_single (world s)]
    · simp [portSignal]
    · intro i _ hi
      simp [portSignal,Ne.symm hi]
    · simp
  calc
    _ = expConv ν 0 (fun s ↦ ∑ i,portSignal A world i s) t :=
      (A652Semantic.filtered_sum ν t _
        (fun i ↦ portSignal_integrable A world hm i 0 t)).symm
    _ = expConv ν 0 (fun _ ↦ A) t := by simp only [hs]
    _ = A*(1-Real.exp (-ν*t)) := by
      rw [expConv_const hν]
      simp [firstTail]

/-- A one-hot teaching stream necessarily activates some content. The
content and time come from the received stream; no event/winner is assumed. -/
theorem teaching_coordinate {ν : ℝ} (hν : 0 < ν) (A : ℝ) (world : ℝ → Fin N)
    (hm : ∀ i,MeasurableSet {s | world s=i}) :
    ∃ i,A/(2*(N:ℝ)) ≤ baselineX ν A world i (A652Semantic.teachingTime ν) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have he : -ν*A652Semantic.teachingTime ν= -Real.log 2 := by
    dsimp [A652Semantic.teachingTime]
    field_simp
  have hs := baseline_total hν A world hm (A652Semantic.teachingTime ν)
  rw [he,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hs
  by_contra hn
  push Not at hn
  have hh := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin N)).Nonempty) (fun i _ ↦ hn i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hid : (N:ℝ)*(A/(2*(N:ℝ)))=A/2 := by field_simp
  rw [hid] at hh
  linarith

end
end MindFormal.A695LogicPaper
