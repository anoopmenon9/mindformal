import MindFormal.Run.A640SharedReports.RecordGuard

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} {ℱ:Filtration ℝ≥0 mΩ}

/-- A quiet retained-clock cut and complete rival guards derive the first
window mark. The initial release and all earlier marks are left in place. -/
theorem first_window (E:ObservedContinuation μ ℱ A N n V Λ J) (H:ℝ≥0) (ω:Ω) (a:A)
    {entry cut d:ℝ} (hc:0 ≤ cut) (hce:cut ≤ entry) (_hed:entry ≤ d) (hdH:d ≤ H)
    (hp:cut+(E.member a).pause false ≤ d) (hr:(E.release a ω false:ℝ) ≤ d)
    (quiet:∀ t∈Icc cut entry,∀ i,E.nativeGuard H ω a false t i<0)
    (right:Fin (N a))
    (rivals:∀ t∈Icc entry d,∀ i,i≠right → E.nativeGuard H ω a false t i<0)
    (ready:0 ≤ E.nativeGuard H ω a false d right):
    ∃ k t,t∈Icc entry d ∧ ((E.nativeSchedule H ω a false).search k).event=some (t,right):=by
  let S:=E.nativeSchedule H ω a false
  obtain ⟨k,t,ht,he,_⟩:=A617PaperConsumers.first_action_after_cut S hc hp hdH
    (fun i ↦ lt_of_le_of_lt (min_le_left _ _) (quiet cut ⟨le_rfl,hce⟩ i)) right (by
      intro s hs _
      constructor
      · intro i hi
        apply lt_of_le_of_lt (min_le_left _ _)
        by_cases hse:s ≤ entry
        · exact quiet s ⟨hs.1,hse⟩ i
        · exact rivals s ⟨le_of_not_ge hse,hs.2⟩ i hi
      · intro hsd
        subst s
        exact le_min ready (sub_nonneg.mpr hr))
  have he0:entry ≤ t:=by
    by_contra h
    have hg:=((S.search k).attained t right he).2.2
    have hg0:0 ≤ E.nativeGuard H ω a false t right:=(le_min_iff.mp hg).1
    exact (not_lt_of_ge hg0) (quiet t ⟨ht.1.le,le_of_not_ge h⟩ right)
  exact ⟨k,t,⟨he0,ht.2⟩,he⟩

end
end MindFormal.A640SharedReports
