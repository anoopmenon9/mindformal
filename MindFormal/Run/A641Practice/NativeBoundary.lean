import MindFormal.Equations.NativeRaceCertificate

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set

/-- A continuous native guard which begins below qualification hits its
boundary exactly at its recorded first event. -/
theorem native_guard_zero {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H t : ℝ}
    (S : NativeSearch guard score release H) (i : Fin N)
    (he : S.event=some (t,i)) (hstart : guard release i < 0) : guard t i=0 := by
  obtain ⟨hrt,htH,hqual⟩ := S.attained t i he
  apply le_antisymm _ hqual
  by_contra h
  have hpos : 0 < guard t i := lt_of_not_ge h
  have hc : ContinuousOn (fun s ↦ guard s i) (Icc release t) :=
    (S.continuous_guard i).mono (Icc_subset_Icc le_rfl htH)
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc hrt hc ⟨hstart.le,hqual⟩
  have hst : s < t := lt_of_le_of_ne hs.2 (by
    intro heq
    rw [heq] at hzero
    exact hpos.ne' hzero)
  have hn := S.earliest t i he s hs.1 hst i
  linarith

end
end MindFormal.A641Practice
