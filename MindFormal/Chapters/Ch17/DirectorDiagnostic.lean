import MindFormal.Chapters.Ch10.ResponseAlgebra
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.DirectorDiagnostic
noncomputable section

/-- The explicitly held target/value diagnostic uses one common release and
uninterrupted comparison clock. Both first crossings and the complete delay
formula are derived from the two held activity equations. -/
theorem held_delay {ν hidden ordinary initial requirement release : ℝ}
    (hν : 0 < ν) (hstart : initial < requirement)
    (hhidden : requirement < hidden) (htarget : hidden < ordinary)
    (xh xo : ℝ → ℝ) (held_hidden : ReferenceEquation ν hidden xh)
    (held_ordinary : ReferenceEquation ν ordinary xo)
    (initial_hidden : xh 0 = initial) (initial_ordinary : xo 0 = initial) :
    let th := release + Logic.arrival ν hidden initial requirement
    let tc := release + Logic.arrival ν ordinary initial requirement
    xh (th-release) = requirement ∧ xo (tc-release) = requirement ∧
    (∀ t, t < th → xh (t-release) < requirement) ∧
    (∀ t, t < tc → xo (t-release) < requirement) ∧
    th-tc = Real.log (((hidden-initial)*(ordinary-requirement))/
      ((hidden-requirement)*(ordinary-initial)))/ν ∧ 0 < th-tc := by
  dsimp only
  have hh : 0 < hidden-requirement := by linarith
  have ho : 0 < ordinary-requirement := by linarith
  have hhi : 0 < hidden-initial := by linarith
  have hoi : 0 < ordinary-initial := by linarith
  have posh : 0 < (hidden-initial)/(hidden-requirement) := div_pos hhi hh
  have poso : 0 < (ordinary-initial)/(ordinary-requirement) := div_pos hoi ho
  have formula : Logic.arrival ν hidden initial requirement -
      Logic.arrival ν ordinary initial requirement =
        Real.log (((hidden-initial)*(ordinary-requirement))/
          ((hidden-requirement)*(ordinary-initial)))/ν := by
    unfold Logic.arrival
    rw [← sub_div, ← Real.log_div posh.ne' poso.ne']
    congr 2
    field_simp
  have ratio : 1 < ((hidden-initial)*(ordinary-requirement))/
      ((hidden-requirement)*(ordinary-initial)) := by
    rw [one_lt_div (mul_pos hh hoi)]
    have := mul_pos (sub_pos.mpr hstart) (sub_pos.mpr htarget)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, Logic.held_solution ν hidden xh held_hidden, initial_hidden]
    exact (Logic.arrival_hits hν hstart hhidden).2
  · rw [add_sub_cancel_left, Logic.held_solution ν ordinary xo held_ordinary, initial_ordinary]
    exact (Logic.arrival_hits hν hstart (lt_trans hhidden htarget)).2
  · intro t ht
    rw [Logic.held_solution ν hidden xh held_hidden, initial_hidden]
    exact Logic.arrival_before hν hstart hhidden (by linarith)
  · intro t ht
    rw [Logic.held_solution ν ordinary xo held_ordinary, initial_ordinary]
    exact Logic.arrival_before hν hstart (lt_trans hhidden htarget) (by linarith)
  · simpa only [add_sub_add_left_eq_sub] using formula
  · have := div_pos (Real.log_pos ratio) hν
    linarith [formula]

end
end MindFormal.DirectorDiagnostic
