import MindFormal.Tools.ScalarComparison
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set

/-- The first contact after an arbitrary entering time, including its
closed endpoint. Continuity supplies both contact and the precontact
side of the boundary, which the recruitment bootstrap uses. -/
theorem scalar_first_contact {H a : ℝ} (hH : 0 ≤ H)
    (x : C(HorizonTime H, ℝ)) (c t : HorizonTime H) (hct : c ≤ t)
    (hc : x c ≤ a) (ht : a ≤ x t) :
    ∃ r : HorizonTime H, r ∈ Icc c t ∧ x r = a ∧ ∀ u ∈ Icc c r, x u ≤ a := by
  let g := x.IccExtend hH
  have hg : Continuous g := g.continuous
  have he (u : HorizonTime H) : g u = x u := Set.IccExtend_val hH x u
  have hn : ({r : HorizonTime H | r ∈ Icc c t ∧ x r = a} : Set _).Nonempty := by
    obtain ⟨v, hv, hva⟩ := intermediate_value_Icc (show (c : ℝ) ≤ t from hct)
      hg.continuousOn (show a ∈ Icc (g c) (g t) by rw [he, he]; exact ⟨hc, ht⟩)
    let r : HorizonTime H := ⟨v, c.property.1.trans hv.1, hv.2.trans t.property.2⟩
    exact ⟨r, ⟨hv.1, hv.2⟩, (he r).symm.trans hva⟩
  have hk : IsCompact {r : HorizonTime H | r ∈ Icc c t ∧ x r = a} :=
    (isClosed_Icc.inter (isClosed_eq x.continuous continuous_const)).isCompact
  obtain ⟨r, hr, hmin⟩ := hk.exists_isMinOn hn continuous_subtype_val.continuousOn
  refine ⟨r, hr.1, hr.2, ?_⟩
  intro u hu
  by_contra! hua
  obtain ⟨v, hv, hva⟩ := intermediate_value_Ico (show (c : ℝ) ≤ u from hu.1)
    hg.continuousOn (show a ∈ Ico (g c) (g u) by rw [he, he]; exact ⟨hc, hua⟩)
  let q : HorizonTime H := ⟨v, c.property.1.trans hv.1, hv.2.le.trans u.property.2⟩
  have hq : q ∈ {r : HorizonTime H | r ∈ Icc c t ∧ x r = a} :=
    ⟨⟨hv.1, hv.2.le.trans (hu.2.trans hr.1.2)⟩, (he q).symm.trans hva⟩
  have hle : (r : ℝ) ≤ q := hmin hq
  exact (not_lt_of_ge (hu.2.trans hle)) hv.2

end
end MindFormal.A699Shared
