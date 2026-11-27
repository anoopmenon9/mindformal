import MindFormal.Run.Interfaces
set_option linter.style.header false

namespace MindFormal
noncomputable section
open MeasureTheory
attribute [local instance] Classical.propDecidable

/-- 02.20, 03.12, 03.7, 04.28.
For a supplied probability distribution, a nonnegative horizon, a common Tube and a native
score search released at zero on each realization, suppose one reference score exceeds ω +
error at H and every rival stays strictly below ω − error throughout [0,H]. If the event that
this label is selected is measurable, it is the first native label by H with probability at
least 1 − ε. -/
theorem tube_first_label {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {actual : Ω → Fin N → ℝ → ℝ}
    {reference : Fin N → ℝ → ℝ} {H error ε ω : ℝ}
    (tube : Tube μ actual reference H error ε) (hH : 0 ≤ H) (i : Fin N)
    (search : ∀ z, NativeSearch (fun t j ↦ actual z j t - ω) (fun t j ↦ actual z j t) 0 H)
    (hwinner : ω + error < reference i H)
    (hrivals : ∀ j, j ≠ i → ∀ t ∈ Set.Icc 0 H, reference j t < ω - error)
    (_measurable_event : MeasurableSet {z | ∃ t, (search z).event = some (t, i)}) :
    1 - ε ≤ μ.real {z | ∃ t, (search z).event = some (t, i)} := by
  apply tube.mass.trans (measureReal_mono ?_)
  intro z hz
  have hi : 0 ≤ actual z i H - ω := by
    have hd := (abs_le.mp (tube.distance z hz i H ⟨hH, le_rfl⟩)).1
    linarith
  obtain ⟨t, j, he, ht0, htH⟩ := native_deadline (search z) hH i hi
  have hji : j = i := by
    by_contra hn
    have hr := hrivals j hn t ⟨ht0, htH⟩
    have hd := (abs_le.mp (tube.distance z hz j t ⟨ht0, htH⟩)).2
    have hqual := ((search z).attained t j he).2.2
    linarith
  subst j
  exact ⟨t, he⟩

/-- 02.20, 04.24.
For two reads and two times in [0,H], a reference lead change exceeding four times the common
Tube error implies that the actual lead at the second time is greater than at the first on
every realization in the certified event. This is 02.20's endpoint consequence, with no
monotonic-path claim. -/
theorem tube_lead_growth {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {actual : Ω → I → ℝ → ℝ} {reference : I → ℝ → ℝ} {H error ε s t : ℝ}
    (tube : Tube μ actual reference H error ε) (i j : I)
    (hs : s ∈ Set.Icc 0 H) (ht : t ∈ Set.Icc 0 H)
    (hmargin : 4 * error < (reference i t - reference j t) -
      (reference i s - reference j s)) :
    ∀ z ∈ tube.good, actual z i s - actual z j s < actual z i t - actual z j t := by
  intro z hz
  have h1 := abs_le.mp (tube.distance z hz i t ht)
  have h2 := abs_le.mp (tube.distance z hz j t ht)
  have h3 := abs_le.mp (tube.distance z hz i s hs)
  have h4 := abs_le.mp (tube.distance z hz j s hs)
  linarith [h1.1, h2.2, h3.2, h4.1]

/-- 02.20 RP13, 05.26 HW20: on one corridor event, the number of items
retained throughout a subinterval lies between the reference counts at raised
and lowered levels. This proves both bounds, rather than calling a lower
certificate an exact capacity. The interval must lie inside the certified horizon. -/
theorem tube_count_sandwich {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) {actual : Ω → I → ℝ → ℝ} {reference : I → ℝ → ℝ}
    {H error ε level a b : ℝ} (tube : Tube μ actual reference H error ε)
    (hwindow : Set.Icc a b ⊆ Set.Icc 0 H) :
    ∀ z ∈ tube.good,
      (Finset.univ.filter (fun i ↦ ∀ t ∈ Set.Icc a b, level + error ≤ reference i t)).card ≤
        (Finset.univ.filter (fun i ↦ ∀ t ∈ Set.Icc a b, level ≤ actual z i t)).card ∧
      (Finset.univ.filter (fun i ↦ ∀ t ∈ Set.Icc a b, level ≤ actual z i t)).card ≤
        (Finset.univ.filter (fun i ↦ ∀ t ∈ Set.Icc a b, level - error ≤ reference i t)).card := by
  classical
  intro z hz
  constructor
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro t ht
    have hd := (abs_le.mp (tube.distance z hz i t (hwindow ht))).1
    have := hi t ht
    linarith
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro t ht
    have hd := (abs_le.mp (tube.distance z hz i t (hwindow ht))).2
    have := hi t ht
    linarith

end
end MindFormal
