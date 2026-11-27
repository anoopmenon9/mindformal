import MindFormal.Example.A617Judgment.EpisodeBoundedDriveCorner
import MindFormal.Example.A617Judgment.InnovationWindowNative
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory Matrix Episodes EpisodeFamily PageReductions.Query Innovation
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]

/-- 15.9.52; L620. The missing native F2 construction, supplementing the
retained general F1/F3/F4 and nonnecessity results. At every prescribed
positive bank precision and failure price, the inherited zero-start NC1
corner is constructed with positive original innovations and continuing
II/III writers. Its finite caps also pay the observation interval's Umax,
rather than reusing the smaller training-query drive estimate.

For every strict differentiable neutral rest branch on the full interval,
the pooled-share identity derives H_J/2 and the printed sufficient budget.
The actual observation is revealed at query onset and may depend on the
preceding run. One measurable event retains the full acquisition prefix,
full-pool activity caps and actual declared scalar read. A Gaussian window
has exactly the two-sided tail charge; a restricted observation window has
none. The window failure and acquisition failure are added without an
independence premise. The printed branch, input and sufficient-budget
holds remain hypotheses; no acquired matrix, successful event, curvature
cap or desired response is supplied as a premise. -/
@[clause "15.9" 52]
theorem result_15_9_52_L620 (Umax : ℝ) (P : Parameters) (Q : Generator (Fin N))
    (hir : Q.Irreducible) (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0)
    (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (hg : P.activity.g < 1 / 4) (hσ : 8 * ((N : ℝ) + 1) < P.activity.σ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    {γ δ rmax bq bwq qfail : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ < 1 / 4)
    (hrmax : 0 < rmax) (hbq : 0 < bq) (hbq1 : bq < 1 / 8)
    (hbwq : 0 < bwq) (hbwq1 : bwq < 1 / 4) (hqfail : 0 < qfail) :
    ∃ C : TrainingRead Q d,
      (C.P.activity.σ = P.activity.σ ∧ C.P.activity.g = P.activity.g ∧ C.P.rate = P.rate ∧
      C.D.U = C.P.activity.ν ∧ C.P.activity.ν⁻¹ < rmax ∧
      (1-P.activity.g)/2 < amplitude C.P C.D.U ∧ learnedCeiling C.P Q d C.D.U < 2 ∧
      C.J.M = 2 ∧ C.J.K1 = 4 ∧ C.J.X = 3/2 ∧ C.J.Lq = 1 ∧ C.J.H = 1 ∧
      C.J.bq = bq ∧ C.J.bw = bwq ∧
      (∀ i j, 0 < C.G i j) ∧
      (∀ i j, |C.G i j-bindingRow Q d (amplitude C.P C.D.U) C.P.rate i j| < γ) ∧
      C.delta < δ ∧ C.P.m*2*force (flat (N := N) C.P) C.P.activity.σ (3/2) 4 < δ ∧
      C.price q < qfail ∧ C.P.m*2*force (flat (N := N) C.P) Umax (3/2) 4 < δ) ∧
      NativeSufficiency (Ω := Ω) Q d q hq hcap C Umax := by
  obtain ⟨C,hC⟩ := finite_corner_read_bounded_drive Umax P Q hir d hd hds hdpos hg hσ
    q hq hcap hγ hδ hδ1 hrmax hbq hbq1 hbwq hbwq1 hqfail
  refine ⟨C,hC,?_⟩
  rcases hC with ⟨_,_,_,_,_,_,hceil,_,hK,hX,hLq,hH,_,hbw,_,_,hdelta,_,_,hcont⟩
  apply nativeSufficiency Q hir d hd hds hdpos q hq hcap C Umax
  rw [hK,hX,hLq,hH,hbw]
  norm_num only [NNReal.coe_one,one_add_one_eq_two]
  linarith

end
end MindFormal.A617Judgment
