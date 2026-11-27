import MindFormal.Example.A617Judgment.EpisodeQuerySettling
import MindFormal.Example.A617Judgment.EpisodeLearnedMatrix
set_option linter.style.header false

/-! N2 and N4 together: the full averaged matrix, constructed recurrent
comparison, unique rest, finite second-iterate error and settling error.
The comparison is distinguished from the actual learner. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes PageReductions.Query
open scoped NNReal BigOperators
variable {N : ℕ}

def FrozenLikelihood (P : Parameters) (G : Fin N → Fin N → ℝ)
    (M : ℝ) (H : ℝ≥0) (e : Fin N) : Prop :=
  ∃ x : C(ℝ, Fin N → ℝ), ∃ z : Fin N → ℝ,
    (∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      x t i = expConv P.activity.ν 0
        (fun s ↦ field P.activity.σ P.activity.g G e (x s) i) t) ∧
    x 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1-P.activity.g) ∧
    field P.activity.σ P.activity.g G e z = z ∧
    (∀ y, field P.activity.σ P.activity.g G e y = y → y = z) ∧
    (∀ t ∈ Icc (0 : ℝ) H, ∀ i, i ≠ e →
      |x t i-closedQuery P.activity.ν P.activity.g (2*P.activity.σ)
        (queryB (1 / 2 - P.activity.g) G e)
        (queryC (1 / 2 - P.activity.g) G e i) t| ≤
        (1 / 2 - P.activity.g)*(rate N P.activity.σ M)^2/
          (1-rate N P.activity.σ M)*thirdTail P.activity.ν t) ∧
    (∀ i, i ≠ e →
      |z i-max (queryC (1 / 2 - P.activity.g) G e i/
        (2*P.activity.σ+queryB (1 / 2 - P.activity.g) G e)-P.activity.g) 0| ≤
        (1 / 2 - P.activity.g)*(rate N P.activity.σ M)^2/
          (1-rate N P.activity.σ M)) ∧
    ∀ t ∈ Icc (0 : ℝ) H,
      ‖x t-z‖ ≤ (1-P.activity.g)*
        Real.exp (-P.activity.ν*(1-rate N P.activity.σ M)*t)

theorem frozen_likelihood (P : Parameters) (G : Fin N → Fin N → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (H : ℝ≥0) (e : Fin N)
    (hg : P.activity.g < 1 / 2) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N P.activity.σ M < 1) : FrozenLikelihood P G M H e := by
  obtain ⟨x,hx,hb,hz,he⟩ := frozen_closed_enclosure P.activity.ν_pos
    P.activity.σ_pos P.activity.g_pos hg hM H G e hrow hL
  obtain ⟨z,hfix,hzb,hu,hs⟩ := frozen_settling P.activity.ν_pos
    P.activity.σ_pos P.activity.g_pos hg hM H G e hrow hL x hx
  obtain ⟨z',hfix',_,hu',hr⟩ := frozen_closed_rest P.activity.σ_pos
    P.activity.g_pos hg hM G e hrow hL
  have heq : z'=z := hu z' hfix'
  subst z'
  exact ⟨x,z,hx,hz,hb,hfix,hu,he,hr,hs⟩

end
end MindFormal.A617Judgment.EpisodeFamily
