import MindFormal.Example.PageReductions.FlatNoise
set_option linter.style.header false

/-! The fresh query increment event, in the same original experiment. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem tube_event_from (P : Parameters N)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) G)
    {sx sw bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw)
    (hx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (a t : ℝ≥0) (ht : 0 < t) (htH : a + t ≤ H) :
    let E := experimentWorld P G hG H W
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N sx sw bx bw t) ≤ G.μ.real A ∧
      ∀ᵐ ω ∂G.μ, ω ∈ A →
        (∀ s ∈ Icc (a:ℝ) (a+t), ∀ i,
          |(E.supportHistory ω).driver s.toNNReal (.inr (.inl i))-
            (E.supportHistory ω).driver a (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (a:ℝ) (a+t), ∀ i j,
          |(E.supportHistory ω).driver s.toNNReal (.inl (i,j))-
            (E.supportHistory ω).driver a (.inl (i,j))| ≤ bw) := by
  have := G.probability
  let E := experimentWorld P G hG H W
  let bad := E.ownExcursion billedRow (billedBound bx bw) (fun _ ↦ a) t
  have hτ := isStoppingTime_const G.filtration a
  have hhor : ∀ᵐ ω ∂G.μ, a+t ≤ E.horizon := Eventually.of_forall fun _ ↦ htH
  have hm : MeasurableSet bad := E.ownExcursion_measurable (constantNoise P)
    billedRow (billedBound bx bw) hτ t hhor
  have hp := tube_probability P G hG H W hbx hbw hx hw hτ t ht hhor
  refine ⟨badᶜ,hm.compl,?_,?_⟩
  · have hc := probReal_add_probReal_compl (μ := G.μ) hm
    change G.μ.real bad ≤ _ at hp
    linarith
  · filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω hω hgood
    have hh (s : ℝ) (hs : s ∈ Icc (a:ℝ) (a+t)) (d : Billed N) :=
      E.driver_of_no_excursion billedRow (billedBound bx bw) hω hgood hs d
    exact ⟨fun s hs i ↦ hh s hs (.inr i),fun s hs i j ↦ hh s hs (.inl (i,j))⟩

/-- The acquisition and query bills combine without an independence premise. -/
theorem intersection_mass {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) {e f : ℝ}
    (ha : 1 - e ≤ μ.real A) (hb : 1 - f ≤ μ.real B) : 1-e-f ≤ μ.real (A ∩ B) := by
  have hu := measureReal_union_le (μ := μ) Aᶜ Bᶜ
  have hc := probReal_add_probReal_compl (μ := μ) hA
  have hd := probReal_add_probReal_compl (μ := μ) hB
  have he := probReal_add_probReal_compl (μ := μ) (hA.inter hB)
  rw [compl_inter] at he
  linarith

/-- Two charged innovation windows supply the cumulative ceiling used by IV. -/
theorem cumulative_bound (w : ℝ → ℝ) {a h bx bq : ℝ} (ha : 0 ≤ a) (hbq : 0 ≤ bq)
    (hp : ∀ t ∈ Icc 0 a, |w t| ≤ bx)
    (hq : ∀ t ∈ Icc a (a + h), |w t - w a| ≤ bq) :
    ∀ t ∈ Icc 0 (a+h), |w t| ≤ bx+bq := by
  intro t ht
  by_cases hta : t ≤ a
  · exact (hp t ⟨ht.1,hta⟩).trans (le_add_of_nonneg_right hbq)
  · have hh := abs_sub_le (w t) (w a) 0
    simp only [sub_zero] at hh
    linarith [hq t ⟨(not_le.mp hta).le,ht.2⟩,hp a ⟨ha,le_rfl⟩]

end
end MindFormal.PageReductions.Flat
