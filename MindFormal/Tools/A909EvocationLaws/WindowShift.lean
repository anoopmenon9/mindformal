import MindFormal.Tools.CountableContinuationRepair.Corridor
set_option linter.style.header false

/-! A window `[τ, τ + h]` of a reflected integral path on `[0, H]`, read as a
path on `[0, h]`. The forcing, the driver increment and the normal pushes
are restricted, not replaced; no bound or reference enters here. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory
open CountableContinuationRepair
open scoped Topology

variable {I : Type*} [Fintype I] {H τ h : ℝ}

/-- The time `τ + s` of the window, as a time of the whole horizon. -/
def windowTime (hτ : 0 ≤ τ) (hτh : τ + h ≤ H) (s : HorizonTime h) : HorizonTime H :=
  ⟨τ + s, add_nonneg hτ s.property.1, (add_le_add_right s.property.2 τ).trans
    (by linarith)⟩

theorem windowTime_continuous (hτ : 0 ≤ τ) (hτh : τ + h ≤ H) :
    Continuous (windowTime (h := h) hτ hτh) :=
  Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _

theorem windowTime_mono (hτ : 0 ≤ τ) (hτh : τ + h ≤ H) :
    Monotone (windowTime (h := h) hτ hτh) := by
  intro s t hst
  change τ + (s : ℝ) ≤ τ + (t : ℝ)
  have : (s : ℝ) ≤ t := hst
  linarith

/-- The start of the window. -/
def windowStart (hτ : 0 ≤ τ) (hτH : τ ≤ H) : HorizonTime H := ⟨τ, hτ, hτH⟩

theorem windowTime_zero (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hτh : τ + h ≤ H) :
    windowTime hτ hτh ⟨0, le_rfl, hh⟩ = windowStart hτ (by linarith) := by
  ext
  change τ + 0 = τ
  ring

/-- The path restricted to the window. -/
def windowPath (hτ : 0 ≤ τ) (hτh : τ + h ≤ H) (x : C(HorizonTime H, I → ℝ)) :
    C(HorizonTime h, I → ℝ) :=
  ⟨fun s ↦ x (windowTime hτ hτh s), x.continuous.comp (windowTime_continuous hτ hτh)⟩

/-- The increment of a path over the window. -/
def windowIncrement (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hτh : τ + h ≤ H)
    (x : C(HorizonTime H, I → ℝ)) : C(HorizonTime h, I → ℝ) :=
  windowPath hτ hτh x - ContinuousMap.const _ (x (windowStart hτ (by linarith)))

omit [Fintype I] in
theorem windowIncrement_zero (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hτh : τ + h ≤ H)
    (x : C(HorizonTime H, I → ℝ)) : windowIncrement hh hτ hτh x ⟨0, le_rfl, hh⟩ = 0 := by
  change x (windowTime hτ hτh ⟨0, le_rfl, hh⟩) - x (windowStart hτ (by linarith)) = 0
  rw [windowTime_zero hh hτ hτh, sub_self]

/-- The normal pushes over the window are the increments of the original
pushes; their faces, monotonicity and supports are inherited. -/
def windowNormal {lo hi : I → Option ℝ} {x : C(HorizonTime H, I → ℝ)} {hH : 0 ≤ H}
    (p : NormalPath hH lo hi x) (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hτh : τ + h ≤ H) :
    NormalPath hh lo hi (windowPath hτ hτh x) where
  lower := windowIncrement hh hτ hτh p.lower
  upper := windowIncrement hh hτ hτh p.upper
  lower_mono i s t hst := by
    change p.lower _ i - p.lower _ i ≤ p.lower _ i - p.lower _ i
    exact sub_le_sub_right (p.lower_mono i (windowTime_mono hτ hτh hst)) _
  upper_mono i s t hst := by
    change p.upper _ i - p.upper _ i ≤ p.upper _ i - p.upper _ i
    exact sub_le_sub_right (p.upper_mono i (windowTime_mono hτ hτh hst)) _
  lower_zero := windowIncrement_zero hh hτ hτh p.lower
  upper_zero := windowIncrement_zero hh hτ hτh p.upper
  lower_range i b hb t := p.lower_range i b hb _
  upper_range i b hb t := p.upper_range i b hb _
  lower_absent i hb t := by
    change p.lower _ i - p.lower _ i = 0
    rw [p.lower_absent i hb, p.lower_absent i hb, sub_zero]
  upper_absent i hb t := by
    change p.upper _ i - p.upper _ i = 0
    rw [p.upper_absent i hb, p.upper_absent i hb, sub_zero]
  lower_support i b hb s t hst hp := by
    change p.lower _ i - p.lower _ i = p.lower _ i - p.lower _ i
    rw [p.lower_support i b hb _ _ (windowTime_mono hτ hτh hst) fun u hu ↦ ?_]
    have hu0 : 0 ≤ (u : ℝ) - τ := by
      have := hu.1; change τ + (s : ℝ) ≤ u at this; linarith [s.property.1]
    have hu1 : (u : ℝ) - τ ≤ h := by
      have := hu.2; change (u : ℝ) ≤ τ + t at this; linarith [t.property.2]
    have hmem : (⟨(u : ℝ) - τ, hu0, hu1⟩ : HorizonTime h) ∈ Icc s t := by
      constructor
      · change (s : ℝ) ≤ (u : ℝ) - τ
        have := hu.1; change τ + (s : ℝ) ≤ u at this; linarith
      · change (u : ℝ) - τ ≤ t
        have := hu.2; change (u : ℝ) ≤ τ + t at this; linarith
    have hx := hp _ hmem
    have hw : windowTime hτ hτh ⟨(u : ℝ) - τ, hu0, hu1⟩ = u := by
      ext; change τ + ((u : ℝ) - τ) = u; ring
    change b < x (windowTime hτ hτh _) i at hx
    rwa [hw] at hx
  upper_support i b hb s t hst hp := by
    change p.upper _ i - p.upper _ i = p.upper _ i - p.upper _ i
    rw [p.upper_support i b hb _ _ (windowTime_mono hτ hτh hst) fun u hu ↦ ?_]
    have hu0 : 0 ≤ (u : ℝ) - τ := by
      have := hu.1; change τ + (s : ℝ) ≤ u at this; linarith [s.property.1]
    have hu1 : (u : ℝ) - τ ≤ h := by
      have := hu.2; change (u : ℝ) ≤ τ + t at this; linarith [t.property.2]
    have hmem : (⟨(u : ℝ) - τ, hu0, hu1⟩ : HorizonTime h) ∈ Icc s t := by
      constructor
      · change (s : ℝ) ≤ (u : ℝ) - τ
        have := hu.1; change τ + (s : ℝ) ≤ u at this; linarith
      · change (u : ℝ) - τ ≤ t
        have := hu.2; change (u : ℝ) ≤ τ + t at this; linarith
    have hx := hp _ hmem
    have hw : windowTime hτ hτh ⟨(u : ℝ) - τ, hu0, hu1⟩ = u := by
      ext; change τ + ((u : ℝ) - τ) = u; ring
    change x (windowTime hτ hτh _) i < b at hx
    rwa [hw] at hx

omit [Fintype I] in
theorem window_correction {lo hi : I → Option ℝ} {x : C(HorizonTime H, I → ℝ)}
    {hH : 0 ≤ H}
    (p : NormalPath hH lo hi x) (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hτh : τ + h ≤ H)
    (s : HorizonTime h) :
    (windowNormal p hh hτ hτh).correction s =
      p.correction (windowTime hτ hτh s) - p.correction (windowStart hτ (by linarith)) := by
  change (p.lower _ - p.lower _) - (p.upper _ - p.upper _) =
    (p.lower _ - p.upper _) - (p.lower _ - p.upper _)
  abel

theorem window_integrable {f : ℝ → I → ℝ} (hf : IntervalIntegrable f volume 0 H)
    (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hτh : τ + h ≤ H) :
    IntervalIntegrable (fun u ↦ f (τ + u)) volume 0 h := by
  have h1 : IntervalIntegrable f volume τ (τ + h) :=
    hf.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc hτ hτh)
  have h2 := h1.comp_add_left τ
  simpa only [sub_self, add_sub_cancel_left] using h2

/-- The window of a reflected integral path is the reflected integral path
of the window forcing, started at the window start, driven by the driver's
increment. -/
theorem window_forcing {lo hi : I → Option ℝ} {x w : C(HorizonTime H, I → ℝ)} {hH : 0 ≤ H}
    (p : NormalPath hH lo hi x) {f : ℝ → I → ℝ} (hf : IntervalIntegrable f volume 0 H)
    (a : I → ℝ) (hx : ∀ t, x t = forcingInput hH f hf a w t + p.correction t)
    (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hτh : τ + h ≤ H) (s : HorizonTime h) :
    windowPath hτ hτh x s = forcingInput hh (fun u ↦ f (τ + u))
      (window_integrable hf hτ hh hτh) (x (windowStart hτ (by linarith)))
      (windowIncrement hh hτ hτh w) s + (windowNormal p hh hτ hτh).correction s := by
  rw [window_correction]
  change x (windowTime hτ hτh s) = x (windowStart hτ (by linarith)) +
    (∫ u in (0 : ℝ)..(s : ℝ), f (τ + u)) +
      (w (windowTime hτ hτh s) - w (windowStart hτ (by linarith))) +
    (p.correction (windowTime hτ hτh s) - p.correction (windowStart hτ (by linarith)))
  rw [hx (windowTime hτ hτh s), hx (windowStart hτ (by linarith))]
  change a + (∫ u in (0 : ℝ)..(τ + s), f u) + w _ + p.correction _ =
    a + (∫ u in (0 : ℝ)..τ, f u) + w _ + p.correction _ +
      (∫ u in (0 : ℝ)..(s : ℝ), f (τ + u)) + (w _ - w _) + (p.correction _ - p.correction _)
  have hsub : (∫ u in (0 : ℝ)..(s : ℝ), f (τ + u)) =
      (∫ u in (0 : ℝ)..(τ + s), f u) - ∫ u in (0 : ℝ)..τ, f u := by
    rw [intervalIntegral.integral_comp_add_left f τ, add_zero]
    have hi0 : IntervalIntegrable f volume 0 τ :=
      hf.mono_set (by
        rw [uIcc_of_le hτ, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc le_rfl (by linarith [s.property.1, s.property.2]))
    have hi1 : IntervalIntegrable f volume τ (τ + s) :=
      hf.mono_set (by
        rw [uIcc_of_le (by linarith [s.property.1]), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc hτ (by linarith [s.property.2]))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1]
    abel
  rw [hsub]
  abel

end
end MindFormal.A909EvocationLaws
