import MindFormal.Example.A617Judgment.EpisodeNoise
set_option linter.style.header false

/-! The continuation uses increments of the same original experiment.
The two Brownian blocks are charged once; no independence is required. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter PageReductions.Flat
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem tube_event_from (P : Parameters) (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (W : ConstructedWorld (mind P) G)
    {bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw)
    (a t : ℝ≥0) (ht : 0 < t) (htH : a + t ≤ H) :
    let E := experimentWorld P G hG H W
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N P.sx P.sW bx bw t) ≤ G.μ.real A ∧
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
  have hp := tube_probability P G hG H W hbx hbw hτ t ht hhor
  refine ⟨badᶜ,hm.compl,?_,?_⟩
  · have hc := probReal_add_probReal_compl (μ := G.μ) hm
    change G.μ.real bad ≤ _ at hp
    linarith
  · filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω hω hgood
    have hh (s : ℝ) (hs : s ∈ Icc (a:ℝ) (a+t)) (d : Billed N) :=
      E.driver_of_no_excursion billedRow (billedBound bx bw) hω hgood hs d
    exact ⟨fun s hs i ↦ hh s hs (.inr i),fun s hs i j ↦ hh s hs (.inl (i,j))⟩

end
end MindFormal.A617Judgment.EpisodeFamily
