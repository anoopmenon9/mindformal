import MindFormal.Tools.A605Feature.Stieltjes
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set GroupsWorld StieltjesParts
open scoped NNReal

/-- A continuous increasing physical floor push contributes zero against
every continuous test weight which vanishes at zero contacts. The weight
may have either sign; no absolute continuity of the regulator is assumed.
Consumers use the derivative of a Neumann test function as the weight. -/
theorem floor_stieltjes_zero (T : ℝ≥0) (K X g : ℝ≥0 → ℝ)
    (hK : MonotoneOn K (Icc 0 T)) (hKc : ContinuousOn K (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (hX : ∀ t ∈ Icc 0 T, 0 ≤ X t)
    (hcontact : ∀ t ∈ Icc 0 T, X t = 0 → g t = 0)
    (hflat : ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      (∀ t ∈ Icc a b, 0 < X t) → K a = K b) :
    localIntegral T K g = 0 := by
  let p := fun t ↦ max (g t) 0
  let m := fun t ↦ max (-g t) 0
  have hp : ContinuousOn p (Icc 0 T) := hg.sup' continuousOn_const
  have hm : ContinuousOn m (Icc 0 T) := hg.neg.sup' continuousOn_const
  have hzero (w : ℝ≥0 → ℝ) (hw : ContinuousOn w (Icc 0 T))
      (hw0 : ∀ t, 0 ≤ w t) (hc : ∀ t ∈ Icc 0 T, X t = 0 → w t = 0) :
      localIntegral T K w = 0 := by
    apply monotone_stieltjes_zero T K w hK hKc hw (fun t _ ↦ hw0 t)
    intro a b hab hb hpos
    apply hflat a b hab hb
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨bot_le, ht.2.trans hb⟩
    apply lt_of_le_of_ne (hX t htT)
    intro he
    have hh := hpos t ht
    rw [hc t htT he.symm] at hh
    exact lt_irrefl _ hh
  have hzp : localIntegral T K p = 0 := hzero p hp (fun t ↦ le_max_right _ _)
    (fun t ht he ↦ by simp [p, hcontact t ht he])
  have hzm : localIntegral T K m = 0 := hzero m hm (fun t ↦ le_max_right _ _)
    (fun t ht he ↦ by simp [m, hcontact t ht he])
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
  have hKv := hK.boundedVariationOn
    (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC t ht)
  have he : g = fun t ↦ p t - m t := by
    funext t
    dsimp [p, m]
    by_cases h : 0 ≤ g t
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have h' := le_of_not_ge h
      rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
      ring
  rw [he, A605Feature.stieltjes_integrand_sub T K p m hKv hKc hp hm, hzp, hzm, sub_self]

end
end MindFormal.A699Shared
