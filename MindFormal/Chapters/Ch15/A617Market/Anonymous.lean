import MindTag
import MindFormal.Run.A617Market.Permutation

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- 18.11.27, L618. P: an admitted actual complete experiment on its
original finite Brownian ground, and a relabeling of the owners and their
complete preparations. H: the permitted controlled record channel is
unchanged by that relabeling, including timing, both clocks, failed acts,
all later probes and returned inputs. C: construct a second complete
native experiment by transporting every equation row, initial release,
unfinished pulse, state, regulator and causal receipt rule. Its complete
controlled-record law equals the first. Thus an owner assignment changed
by the permutation cannot be recovered almost surely in both experiments.
This uses the printed coupled-preparation option, and does not infer
equivariance of an asymmetrically selected stationary component. -/
@[clause "18.11" 27]
theorem result_18_11_27_L618 {Ω A J V Λ Y : Type*}
    [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype V] [Fintype Λ]
    [MeasurableSpace Y] {N n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
    {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := fun _ ↦ N) (n := fun _ ↦ n)
      (V := fun _ ↦ V) (Λ := fun _ ↦ Λ) hB) (σ : Equiv.Perm A)
    (channel : FullMarketRecord A N n V Λ → Y) (hc : Measurable channel)
    (hanon : ∀ z, channel (permuteRecord σ z) = channel z)
    (owners : A → Bool) (hchanged : (fun a ↦ owners (σ a)) ≠ owners) :
    ∃ E' : CompleteExperiment (A := A) (N := fun _ ↦ N) (n := fun _ ↦ n)
      (V := fun _ ↦ V) (Λ := fun _ ↦ Λ) hB,
      fullMarketRecord E'.observed = permuteRecord σ ∘ fullMarketRecord E.observed ∧
      Measurable (channel ∘ fullMarketRecord E'.observed) ∧
      μ.map (channel ∘ fullMarketRecord E'.observed) =
        μ.map (channel ∘ fullMarketRecord E.observed) ∧
      ¬∃ decode : Y → (A → Bool),
        (∀ᵐ z ∂μ.map (channel ∘ fullMarketRecord E.observed),decode z = owners) ∧
        (∀ᵐ z ∂μ.map (channel ∘ fullMarketRecord E'.observed),
          decode z = (fun a ↦ owners (σ a))) := by
  let E' := permuteComplete E σ
  have he := anonymous_complete_law E σ channel hanon
  refine ⟨E',fullMarketRecord_permute E.observed σ,
    hc.comp (measurable_fullMarketRecord E'.observed),he,?_⟩
  rintro ⟨decode,h0,h1⟩
  rw [he] at h1
  have : IsProbabilityMeasure (μ.map (channel ∘ fullMarketRecord E.observed)) :=
    by infer_instance
  obtain ⟨z,hz0,hz1⟩ := (h0.and h1).exists
  exact hchanged (hz1.symm.trans hz0)

end
end MindFormal.A617Market
