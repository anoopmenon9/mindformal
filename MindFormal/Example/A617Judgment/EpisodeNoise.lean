import MindFormal.Example.A617Judgment.EpisodeFamily
import MindFormal.Example.PageReductions.FlatNoise
set_option linter.style.header false

/-! The NC1 activity/relation excursion event on the original native run.
Value innovations remain live and are not added to this two-block bill. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter PageReductions.Flat
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters) (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) G)

local notation "E" => experimentWorld P G hG H W

/-- The exact two-block bill applies also after a finite stopping start.
Only the original positive scalar loadings and the original horizon are used. -/
theorem tube_probability {bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime G.filtration
      (fun ω ↦ (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) (ht : 0 < t)
    (hhor : ∀ᵐ ω ∂G.μ, τ ω + t ≤ H) :
    G.μ.real ((E).ownExcursion billedRow (billedBound bx bw) τ t) ≤
      min 1 (tubePrice N P.sx P.sW bx bw t) := by
  have := G.probability
  have hh := (E).ownExcursion_probability (constantNoise P) billedRow
    (billedBound bx bw) (by intro d; cases d <;> assumption) hτ t ht hhor
  change G.μ.real _ ≤ ∑ d ∈ Finset.univ.filter
    (fun d : Billed N ↦ PageReductions.Flat.matrix (flat P) (billedRow d) ≠ 0),
    2*Real.exp (-(billedBound bx bw d^2 /
      (2*loadNormSq (PageReductions.Flat.matrix (flat P) (billedRow d))*t))) at hh
  rw [billed_price (flat P) P.sx P.sW bx bw t (fun _ ↦ rfl) (fun _ _ ↦ rfl)] at hh
  exact le_min measureReal_le_one hh

/-- A measurable event with the original capped bill supplies the whole
activity/relation tube of the original experiment. No path bound is assumed. -/
theorem tube_event {bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw)
    (t : ℝ≥0) (ht : 0 < t) (htH : t ≤ H) :
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (tubePrice N P.sx P.sW bx bw t) ≤ G.μ.real A ∧
      ∀ᵐ ω ∂G.μ, ω ∈ A →
        (∀ s ∈ Icc (0:ℝ) t, ∀ i,
          |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (0:ℝ) t, ∀ i j,
          |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) := by
  have := G.probability
  let bad := (E).ownExcursion billedRow (billedBound bx bw) (fun _ ↦ 0) t
  have hτ := isStoppingTime_const G.filtration (0 : ℝ≥0)
  have hhor : ∀ᵐ ω ∂G.μ, (0 : ℝ≥0)+t ≤ (E).horizon :=
    Eventually.of_forall fun _ ↦ by change (0 : ℝ≥0)+t ≤ H; simpa using htH
  have hm : MeasurableSet bad := (E).ownExcursion_measurable (constantNoise P)
    billedRow (billedBound bx bw) hτ t hhor
  have hp := tube_probability P G hG H W hbx hbw hτ t ht hhor
  refine ⟨badᶜ, hm.compl, ?_, ?_⟩
  · have hc := probReal_add_probReal_compl (μ := G.μ) hm
    change G.μ.real bad ≤ _ at hp
    linarith
  · filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hω hgood
    have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) (d : Billed N) :=
      (E).driver_of_no_excursion billedRow (billedBound bx bw) hω hgood
        (by simpa only [zero_add, NNReal.coe_zero] using hs) d
    have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) (d : Billed N) :
        |((E).supportHistory ω).driver s.toNNReal (billedRow d)| ≤ billedBound bx bw d := by
      simpa only [((E).supportHistory ω).driver_zero, Pi.zero_apply, sub_zero] using hb s hs d
    exact ⟨fun s hs i ↦ hh s hs (.inr i), fun s hs i j ↦ hh s hs (.inl (i,j))⟩

end
end MindFormal.A617Judgment.EpisodeFamily
