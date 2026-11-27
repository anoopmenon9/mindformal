import MindFormal.Example.A617Judgment.EpisodeDistractorIterates
import MindFormal.Tools.A617Judgment.EpisodePaddedMatrixBounds
import MindFormal.Tools.A617Judgment.EpisodeProbabilityUnits
set_option linter.style.header false
namespace MindFormal.A617Judgment.Distractor
noncomputable section
open Set MeasureTheory Matrix Episodes VectorQuery
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {N : ℕ}

theorem rest_share_error {σ g M E x : ℝ} (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (hM : 0 ≤ M) (G : Matrix (Fin N) (Fin N) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate (N + 1) σ M < 1)
    (e h : Fin N) (hne : h ≠ e) (loaded : Bool) (z : Fin (N + 1) → ℝ)
    (hz : field σ g (padMatrix G) (input σ e loaded) z = z)
    (hread : |x - z h.castSucc| ≤ E) :
    |x-G h e/((denominator loaded)^2*σ)| ≤
      E+(rate (N+1) σ M)^2/(1-rate (N+1) σ M)+M*g/σ+N*M^2/σ^2+g := by
  obtain ⟨w,hw,_,hunique,htail⟩ := fixed_point hσ hg hg1 hM (padMatrix G)
    (input σ e loaded) (padMatrix_row_bound hM G hrow) hL
  have hzw := hunique z hz
  subst z
  have hcoord := (norm_le_pi_norm
    (w-field σ g (padMatrix G) (input σ e loaded)
      (field σ g (padMatrix G) (input σ e loaded) 0)) h.castSucc).trans htail
  simp only [Real.norm_eq_abs,Pi.sub_apply] at hcoord
  have hsecond := second_iterate hσ hg.le hM G hG hrow e h hne loaded
  have hb : 0 < denominator loaded := lt_of_lt_of_le zero_lt_one (denominator_ge loaded)
  have hclip := clipped_share_error (y := G h e/((denominator loaded)^2*σ))
    (div_nonneg (hG h e) (mul_nonneg (sq_nonneg _) hσ.le)) hg.le
  have htri1 := abs_sub_le x (w h.castSucc)
    (field σ g (padMatrix G) (input σ e loaded)
      (field σ g (padMatrix G) (input σ e loaded) 0) h.castSucc)
  have htri2 := abs_sub_le x
    (field σ g (padMatrix G) (input σ e loaded)
      (field σ g (padMatrix G) (input σ e loaded) 0) h.castSucc)
    (max (G h e/((denominator loaded)^2*σ)-g) 0)
  have htri3 := abs_sub_le x (max (G h e/((denominator loaded)^2*σ)-g) 0)
    (G h e/((denominator loaded)^2*σ))
  linarith

end
end MindFormal.A617Judgment.Distractor
