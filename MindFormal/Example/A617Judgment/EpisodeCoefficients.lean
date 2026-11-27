import MindFormal.Example.A617Judgment.EpisodeWriter
import MindFormal.Tools.A617Judgment.EpisodeCoefficientOccupation
set_option linter.style.header false

/-! Local NC1 coefficient bounds on the genuine native path. Its temporary
relation cap will be removed by the strict first-exit argument. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem native_coefficients_stopped {t U Kw X b : ℝ} (hU : 0 < U)
    (hK : 0 ≤ Kw) (hX0 : 0 ≤ X) (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < 2) (hv : N * Kw * X < U)
    (hA : 0 < U / (P.activity.σ + U) - P.activity.g)
    (world : ℝ → Fin N) (hm : ∀ i, MeasurableSet {s | world s=i})
    (hin : ∀ s ∈ Icc 0 t, (G).input s = Pi.single (world s) U)
    (hW : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    let A := U / (P.activity.σ + U) - P.activity.g
    let dx := (N+1)*(N * Kw * X)/(P.activity.σ + U-N * Kw * X)+2 * b
    ∀ s ∈ Icc 0 t, ∀ i j,
      |instantForce P.β ((G).input s) (mindActivity ((G).state s))
          (fun k ↦ mindTrace ((G).state s) k ()) i j -
        baselineForce P.activity.ν P.rate A U P.β world i s j| ≤
          ((1-P.β)*U+P.β*(X+A))*dx ∧
      (∑ k, |instantMatrix P.β (mindActivity ((G).state s))
          (fun l ↦ mindTrace ((G).state s) l ()) i j k -
        baselineMatrix P.activity.ν P.rate A P.β world i s j k|) ≤
          ((N : ℝ)*(1-P.β)*(X+A)+P.β)*dx ∧
      (∑ k, |instantMatrix P.β (mindActivity ((G).state s))
        (fun l ↦ mindTrace ((G).state s) l ()) i j k|) ≤
          (N : ℝ)*(1-P.β)*X^2+P.β*X := by
  intro A dx
  have hD : 0 < P.activity.σ + U-(N : ℝ)*Kw*X := by linarith [P.activity.σ_pos]
  have hdx : 0 ≤ dx := by dsimp only [dx]; positivity
  have hc := activity_trace_caps P B hB H W ω hb hX hnoise
  have he := baseline_errors P B hB H W ω hU hK hX0 hb hX hbar hv hA world hm hin hW hnoise
  intro s hs i j
  have hx (k : Fin N) : |mindActivity ((G).state s) k| ≤ X := by
    rw [abs_of_nonneg (hc s hs k).1.1]; exact (hc s hs k).1.2
  have hr (k : Fin N) : |mindTrace ((G).state s) k ()| ≤ X := by
    rw [abs_of_nonneg (hc s hs k).2.1]; exact (hc s hs k).2.2
  have hy (k : Fin N) : |baselineX P.activity.ν A world k s| ≤ A := by
    have hh := baselineX_bounds P.activity.ν_pos hA.le hs.1 world hm k
    rw [abs_of_nonneg hh.1]; exact hh.2
  have hu : |(G).input s i| ≤ U := by
    rw [hin s hs]
    by_cases hi : i=world s
    · simp only [hi,Pi.single_eq_same,abs_of_pos hU,le_rfl]
    · simp only [Pi.single_eq_of_ne hi,abs_zero]
      exact hU.le
  have hui : (G).input s = fun k ↦ portSignal U world k s := by
    rw [hin s hs]
    funext k
    by_cases hk : world s=k
    · subst k
      simp [portSignal]
    · simp [portSignal,hk]
  refine ⟨?_,?_,?_⟩
  · unfold baselineForce
    rw [← hui]
    exact instantForce_distance P.β_pos.le P.β_lt_one.le hU.le hX0 hdx _ _ _ _ _ i j
      hu (hr j) (hy i) (he s hs i).1 (he s hs j).2
  · simpa only [Fintype.card_fin,baselineMatrix,instantMatrix,A] using
      (instantMatrix_row_distance P.β_pos.le P.β_lt_one.le hX0 hdx _ _ _ _ hy
        (fun k ↦ (he s hs k).1) hr (fun k ↦ (he s hs k).2) i j)
  · simpa only [Fintype.card_fin] using
      (instantMatrix_row_bound P.β_pos.le P.β_lt_one.le hX0 _ _ hx hr i j)

end
end MindFormal.A617Judgment.EpisodeFamily
