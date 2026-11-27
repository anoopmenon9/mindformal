import MindFormal.Example.PageReductions.QueryNoise
set_option linter.style.header false

/-! R2 and R3 pay the same original tube bill after a finite native stop. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem tube_event_stopping (P : Parameters N)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) G)
    {sx sw bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw)
    (hx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (a : Ω → ℝ≥0)
    (ha : IsStoppingTime G.filtration (fun ω ↦ (a ω : WithTop ℝ≥0)))
    (t : ℝ≥0) (ht : 0 < t) (htH : ∀ᵐ ω ∂G.μ, a ω + t ≤ H) :
    let E := experimentWorld P G hG H W
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N sx sw bx bw t) ≤ G.μ.real A ∧
      ∀ᵐ ω ∂G.μ, ω ∈ A →
        (∀ s ∈ Icc (a ω:ℝ) (a ω+t), ∀ i,
          |(E.supportHistory ω).driver s.toNNReal (.inr (.inl i))-
            (E.supportHistory ω).driver (a ω) (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (a ω:ℝ) (a ω+t), ∀ i j,
          |(E.supportHistory ω).driver s.toNNReal (.inl (i,j))-
            (E.supportHistory ω).driver (a ω) (.inl (i,j))| ≤ bw) := by
  have := G.probability
  let E := experimentWorld P G hG H W
  let bad := E.ownExcursion billedRow (billedBound bx bw) a t
  have hhor : ∀ᵐ ω ∂G.μ, a ω+t ≤ E.horizon := htH
  have hm : MeasurableSet bad := E.ownExcursion_measurable (constantNoise P)
    billedRow (billedBound bx bw) ha t hhor
  have hp := tube_probability P G hG H W hbx hbw hx hw ha t ht hhor
  refine ⟨badᶜ,hm.compl,?_,?_⟩
  · have hc := probReal_add_probReal_compl (μ := G.μ) hm
    change G.μ.real bad ≤ _ at hp
    linarith
  · filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω hω hgood
    have hh (s : ℝ) (hs : s ∈ Icc (a ω:ℝ) (a ω+t)) (d : Billed N) :=
      E.driver_of_no_excursion billedRow (billedBound bx bw) hω hgood hs d
    exact ⟨fun s hs i ↦ hh s hs (.inr i),fun s hs i j ↦ hh s hs (.inl (i,j))⟩

end
end MindFormal.PageReductions.Flat
