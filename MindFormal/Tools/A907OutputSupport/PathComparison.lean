import MathFin.Foundations.ItoIntegralL2
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Deterministic comparison bounds on one path. A zero-floor path whose push
is flat while it is positive, and whose rate is bounded above, rises by at
most its rate times the elapsed time plus twice its noise excursion. A
relaxation toward a bounded target stays below the larger of its start and
the target bound. No stochastic object appears. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal

private theorem nn0 (x : ℝ≥0) : (0 : ℝ≥0) ≤ x := bot_le

theorem integral_Ioc_sub {f : ℝ≥0 → ℝ} {H s t : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 H) timeMeasure) (hst : s ≤ t) (htH : t ≤ H) :
    (∫ u in Ioc 0 t, f u ∂timeMeasure) - ∫ u in Ioc 0 s, f u ∂timeMeasure =
      ∫ u in Ioc s t, f u ∂timeMeasure := by
  rw [← Ioc_union_Ioc_eq_Ioc ((nn0 s)) hst,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.mono_set (Ioc_subset_Ioc_right (hst.trans htH)))
      (hf.mono_set (Ioc_subset_Ioc ((nn0 s)) htH))]
  ring

theorem integral_Ioc_le_mul {f : ℝ≥0 → ℝ} {s t : ℝ≥0} {ν : ℝ} (hst : s ≤ t)
    (hf : IntegrableOn f (Ioc s t) timeMeasure) (hfν : ∀ u ∈ Ioc s t, f u ≤ ν) :
    (∫ u in Ioc s t, f u ∂timeMeasure) ≤ ν * ((t : ℝ) - s) := by
  have hc : IntegrableOn (fun _ : ℝ≥0 ↦ ν) (Ioc s t) timeMeasure := by
    refine integrableOn_const ?_
    rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top
  calc (∫ u in Ioc s t, f u ∂timeMeasure) ≤ ∫ _ in Ioc s t, ν ∂timeMeasure :=
        setIntegral_mono_on hf hc measurableSet_Ioc hfν
    _ = ν * ((t : ℝ) - s) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, MathFin.ItoIntegralL2.timeMeasure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hst)), mul_comm]

/-- **Zero-floor upper bound.** `x = x₀ + ∫ f + L + M` on `[0, H]`, with `x ≥ 0`,
`f ≤ ν`, `L` continuous and flat while `x` is positive, and `|M| ≤ b`. -/
theorem floor_upper {x L M f : ℝ≥0 → ℝ} {H : ℝ≥0} {ν b : ℝ}
    (hx : Continuous x) (hL : Continuous L) (hx0 : ∀ t, 0 ≤ x t)
    (heq : ∀ t ≤ H, x t = x 0 + (∫ s in Ioc 0 t, f s ∂timeMeasure) + L t + M t)
    (hf : IntegrableOn f (Ioc 0 H) timeMeasure) (hfν : ∀ s, f s ≤ ν) (hν : 0 ≤ ν)
    (hflat : ∀ s t, s ≤ t → (∀ v ∈ Icc s t, 0 < x v) → L s = L t) (hL0 : L 0 = 0)
    (hM : ∀ t ≤ H, |M t| ≤ b) :
    ∀ t ≤ H, x t ≤ x 0 + ν * t + 2 * b := by
  intro t htH
  have hb : 0 ≤ b := (abs_nonneg _).trans (hM 0 ((nn0 H)))
  have hMt := abs_le.mp (hM t htH)
  set Z := Icc (0 : ℝ≥0) t ∩ x ⁻¹' {0}
  by_cases hZ : Z.Nonempty
  · have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hx)
    have hZb : BddAbove Z := ⟨t, fun u hu ↦ hu.1.2⟩
    set s := sSup Z
    have hsZ : s ∈ Z := hZc.csSup_mem hZ hZb
    have hst : s ≤ t := hsZ.1.2
    have hpos : ∀ u ∈ Ioc s t, 0 < x u := by
      intro u hu
      refine lt_of_le_of_ne (hx0 u) fun h ↦ ?_
      have huZ : u ∈ Z := ⟨⟨(nn0 u), hu.2⟩, h.symm⟩
      exact absurd (le_csSup hZb huZ) (not_le.mpr hu.1)
    have hLst : L s = L t := by
      rcases eq_or_lt_of_le hst with h | h
      · rw [h]
      · have hcl : IsClosed {u : ℝ≥0 | L u = L t} := isClosed_eq hL continuous_const
        have hsub : Ioc s t ⊆ {u : ℝ≥0 | L u = L t} := fun u hu ↦
          hflat u t hu.2 fun v hv ↦ hpos v ⟨hu.1.trans_le hv.1, hv.2⟩
        have hmem : s ∈ closure (Ioc s t) := by
          rw [closure_Ioc h.ne]
          exact ⟨le_rfl, hst⟩
        exact hcl.closure_subset_iff.mpr hsub hmem
    have hs0 : x s = 0 := hsZ.2
    have hsx := heq s (hst.trans htH)
    have htx := heq t htH
    have hMs := abs_le.mp (hM s (hst.trans htH))
    have hint := integral_Ioc_sub hf hst htH
    have hle := integral_Ioc_le_mul hst (hf.mono_set (Ioc_subset_Ioc ((nn0 s)) htH))
      (fun u _ ↦ hfν u)
    have hsnn : (0 : ℝ) ≤ s := s.coe_nonneg
    nlinarith [hx0 0, mul_nonneg hν hsnn]
  · have hall : ∀ v ∈ Icc (0 : ℝ≥0) t, 0 < x v := by
      intro v hv
      refine lt_of_le_of_ne (hx0 v) fun h ↦ hZ ⟨v, hv, h.symm⟩
    have hL := hflat 0 t ((nn0 t)) hall
    have htx := heq t htH
    have hle := integral_Ioc_le_mul ((nn0 t)) (hf.mono_set (Ioc_subset_Ioc_right htH))
      (fun u _ ↦ hfν u)
    rw [NNReal.coe_zero, sub_zero] at hle
    rw [← hL, hL0] at htx
    linarith

/-- **Relaxation upper bound.** `r = r₀ + ∫ λ (x - r)` on `[0, H]` with `λ > 0`
and `x ≤ C` stays below `max r₀ C`. -/
theorem relaxation_upper {r x : ℝ≥0 → ℝ} {H : ℝ≥0} {lam C : ℝ} (hlam : 0 < lam)
    (hr : Continuous r)
    (heq : ∀ t ≤ H, r t = r 0 + ∫ s in Ioc 0 t, lam * (x s - r s) ∂timeMeasure)
    (hf : IntegrableOn (fun s ↦ lam * (x s - r s)) (Ioc 0 H) timeMeasure)
    (hxC : ∀ t ≤ H, x t ≤ C) : ∀ t ≤ H, r t ≤ max (r 0) C := by
  intro t htH
  by_contra hbad
  push Not at hbad
  set R := max (r 0) C
  set Z := Icc (0 : ℝ≥0) t ∩ r ⁻¹' Iic R
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_Iic.preimage hr)
  have hZb : BddAbove Z := ⟨t, fun u hu ↦ hu.1.2⟩
  have hZn : Z.Nonempty := ⟨0, ⟨le_rfl, (nn0 t)⟩, show r 0 ≤ R from le_max_left _ _⟩
  set s := sSup Z
  have hsZ : s ∈ Z := hZc.csSup_mem hZn hZb
  have hst : s ≤ t := hsZ.1.2
  have hgt : ∀ u ∈ Ioc s t, R < r u := by
    intro u hu
    by_contra h
    push Not at h
    exact absurd (le_csSup hZb ⟨⟨(nn0 u), hu.2⟩, h⟩) (not_le.mpr hu.1)
  have hneg : ∀ u ∈ Ioc s t, lam * (x u - r u) ≤ 0 := by
    intro u hu
    have h1 := hxC u (hu.2.trans htH)
    have h2 := hgt u hu
    have h3 : C ≤ R := le_max_right _ _
    nlinarith
  have hle := integral_Ioc_le_mul hst (hf.mono_set (Ioc_subset_Ioc ((nn0 s)) htH)) hneg
  have hint := integral_Ioc_sub hf hst htH
  have hsx := heq s (hst.trans htH)
  have htx := heq t htH
  have hsR : r s ≤ R := hsZ.2
  linarith

end
end MindFormal.A907OutputSupport
