import MindFormal.Example.AstraCarried.ShortRead
import MindFormal.Example.AstraCarried.PulseRead
import MindFormal.Tools.AstraCarried.FiniteMin
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {I : Type*} [Finite I] {N : ℕ}

/-- Strict evaluated full-pool margins construct one positive aperture
and rational awareness bar for a finite battery. Every feature moves in
the complete reference. Good contents remain jointly aware on the second
half; wrong contents never reach the bar. Neither desired activity nor a
successful read is a premise. -/
theorem ideal_pool_battery (P : Parameters) (W : I → RelationBank N)
    (U : I → Fin N → ℝ) (hU : ∀ ι j, 0 ≤ U ι j) (cue : I → Fin N)
    (good bad : I → Finset (Fin N))
    (hgood : ∀ ι j, j ∈ good ι →
      0 < heldTarget (W ι) (U ι) (cueActivity {cue ι} (1 / 5)) j)
    (hbad : ∀ ι j, j ∈ bad ι →
      heldSurplus (W ι) (U ι) (cueActivity {cue ι} (1 / 5)) j < 0)
    (hunfed : ∀ ι j, j ∈ good ι ∪ bad ι → j ≠ cue ι) :
    ∃ (H : ℝ≥0), 0 < H ∧ ∃ (α : ℚ), 0 < α ∧ ∃ η : ℝ, 0 < η ∧ η < α ∧
      ∀ ι,
        let x := idealActivity P (W ι) (U ι) (hU ι)
          (cueActivity {cue ι} (1 / 5)) (cueActivity_nonnegative _ (by norm_num))
        (∀ t ∈ Icc (0 : ℝ) H, (H : ℝ)/2 ≤ t →
          ∀ j ∈ good ι, (α : ℝ)+2*η ≤ x t j) ∧
        (∀ t ∈ Icc (0 : ℝ) H, ∀ j ∈ bad ι, x t j+2*η < α) := by
  have hall (ι : I) := short_read_activity P (W ι) (U ι) (hU ι)
    (cueActivity {cue ι} (1 / 5)) (cueActivity_nonnegative _ (by norm_num))
    (good ι) (bad ι) (le_rfl : (0 : ℝ) ≤ 0) (hgood ι) (hbad ι)
    (fun j hj ↦ by simp [cueActivity, hunfed ι j hj])
  choose h hh hread using hall
  obtain ⟨H,hH,hHi⟩ := finite_positive_min h hh
  have hν : (0 : ℝ) < P.ν := by exact_mod_cast P.ν_pos
  have hexp : 0 < 1-Real.exp (-(P.ν : ℝ)*(H/2)) := by
    have := Real.exp_lt_one_iff.mpr (show -(P.ν : ℝ)*(H/2) < 0 by nlinarith)
    linarith
  let J := {p : I × Fin N // p.2 ∈ good p.1}
  let target := fun p : J ↦ heldTarget (W p.val.1) (U p.val.1)
    (cueActivity {cue p.val.1} (1 / 5)) p.val.2
  have htarget (p : J) : 0 < target p := hgood p.val.1 p.val.2 p.property
  obtain ⟨κ,hκ,hmin⟩ := finite_positive_min
    (fun p : J ↦ target p/2*(1-Real.exp (-(P.ν : ℝ)*(H/2))))
    (fun p ↦ mul_pos (div_pos (htarget p) (by norm_num)) hexp)
  obtain ⟨α,hα,hακ⟩ := exists_rat_btwn (show (0 : ℝ) < κ/4 by positivity)
  have hαQ : (0 : ℚ) < α := by exact_mod_cast hα
  refine ⟨⟨H,hH.le⟩,hH,α,hαQ,(α : ℝ)/4,by positivity,by linarith,?_⟩
  intro ι x
  constructor
  · intro t ht htH j hj
    have hterm := hmin ⟨(ι,j),hj⟩
    have he : Real.exp (-(P.ν : ℝ)*t) ≤ Real.exp (-(P.ν : ℝ)*(H/2)) := by
      apply Real.exp_le_exp.mpr
      change H/2 ≤ t at htH
      nlinarith
    have hprod := mul_le_mul_of_nonneg_left (sub_le_sub_left he 1)
      (div_pos (hgood ι j hj) (by norm_num : (0 : ℝ) < 2)).le
    have hr := (hread ι t ⟨ht.1,ht.2.trans (hHi ι)⟩).1 j hj
    dsimp only [target] at hterm
    change (α : ℝ)+2*((α : ℝ)/4) ≤ _
    change (α : ℝ)+2*((α : ℝ)/4) ≤ idealActivity P (W ι) (U ι) (hU ι)
      (cueActivity {cue ι} (1 / 5)) (cueActivity_nonnegative _ (by norm_num)) t j
    linarith
  · intro t ht j hj
    have hr := (hread ι t ⟨ht.1,ht.2.trans (hHi ι)⟩).2 j hj
    change idealActivity P (W ι) (U ι) (hU ι) (cueActivity {cue ι} (1 / 5))
      (cueActivity_nonnegative _ (by norm_num)) t j + 2*((α : ℝ)/4) < α
    rw [hr]
    linarith

end
end MindFormal.A699Shared
