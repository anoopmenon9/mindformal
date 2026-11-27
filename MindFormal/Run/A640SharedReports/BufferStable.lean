import MindFormal.Run.A640SharedReports.WindowMarks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports.Buffer
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem copied_past_eq {C:Type*} {entry deadline pause t:ℝ}
    (h:FiniteActionHistory C) (hh:ChronologicalHistory h) (hs:Separated pause h)
    (hw:deadline-entry<pause) (ht:deadline<t):
    copied entry deadline (actionPast t h)=copied entry deadline h:=by
  cases he:copied entry deadline (actionPast t h) with
  | inl c => exact ((copied_past_iff h hh hs hw ht c).mp he).symm
  | inr u =>
    cases u
    cases hb:copied entry deadline h with
    | inr u => cases u;rfl
    | inl c =>
      have hc:=(copied_past_iff h hh hs hw ht c).mpr hb
      rw [he] at hc
      contradiction

variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} {ℱ:Filtration ℝ≥0 mΩ}

/-- A completed source buffer is unchanged by reading a later prefix of
the same native process. Failure labels and empty words are retained. -/
theorem copied_horizon (E:ObservedContinuation μ ℱ A N n V Λ J)
    {S T:ℝ≥0} (hST:S≤T) (ω:Ω) (a:A) {entry deadline:ℝ}
    (ht:deadline<(S:ℝ)) (hw:deadline-entry<(E.member a).pause false):
    copied entry deadline (E.records S ω a false).val=
      copied entry deadline (E.records T ω a false).val:=by
  have hs:Separated ((E.member a).pause false) (E.records S ω a false).val:=by
    change Separated _ (nativeActionHistory _)
    exact separated_native _
  have hT:Separated ((E.member a).pause false) (E.records T ω a false).val:=by
    change Separated _ (nativeActionHistory _)
    exact separated_native _
  calc
    _ = copied entry deadline (actionPast S (E.records S ω a false).val):=
      (copied_past_eq _ (E.records S ω a false).property hs hw ht).symm
    _ = copied entry deadline (actionPast S (E.records T ω a false).val):=by
      rw [E.actionPast_horizon le_rfl hST ω a]
    _ = _:=copied_past_eq _ (E.records T ω a false).property hT hw ht

end
end MindFormal.A640SharedReports.Buffer
