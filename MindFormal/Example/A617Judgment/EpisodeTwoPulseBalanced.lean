import MindFormal.Example.A617Judgment.EpisodeTwoPulseLinear
import MindFormal.Example.A617Judgment.EpisodeCalibrationBudget
import MindFormal.Tools.A617Judgment.EpisodePulseUnits
set_option linter.style.header false

/-! PN3 U6 for acquired balanced rows in the original fixed A3 unit.
The two coordinate errors retain the background, finite association gap,
whole-pool correction, positive cutoff and complete native path error. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes PageReductions.Query MindFormal.LikelihoodCalculus
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {E Hport : Type*} [Fintype E] [Fintype Hport] [Nonempty E] [Nonempty Hport]
    {N : ℕ} [NeZero N]

def pulseReadError (P : Parameters) (R : Table E Hport) (label : E ⊕ Hport ≃ Fin N)
    (U : ℝ) (G : Fin N → Fin N → ℝ) (M Ex H : ℝ) (a b : E) : ℝ :=
  let c := R.calibrationCoefficient (amplitude P U) P.rate
  let d := R.calibrationBackground (amplitude P U) P.rate
  let A := 1/2-P.activity.g
  let L := rate N P.activity.σ M
  let s := probabilityUnit A c P.activity.σ
  (oldPulse (P.activity.ν*H)+newPulse (P.activity.ν*H))*
      (d+associationGap R label (amplitude P U) P.rate G)/c+
    (pulsePoolCost P.activity.σ P.activity.g (matrixEntryBound G)
      (∑ j, G j (label (.inl a))) (∑ j, G j (label (.inl b)))+
      A*L^2/(1-L)+Ex)/s

omit [NeZero N] in
theorem balanced_pulse_error (P : Parameters) (R : Table E Hport)
    (label : E ⊕ Hport ≃ Fin N) (hbal : R.Balanced) {U M H Ex x : ℝ}
    (hA : 0 < amplitude P U) (hg : P.activity.g < 1 / 2) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N P.activity.σ M < 1)
    (a b : E) (h : Hport)
    (hread : |x - secondPulse (ν := P.activity.ν) (g := P.activity.g) P.activity.σ_pos hM
        G hrow hL (label (.inl a)) (label (.inl b)) H (2 * H) (label (.inr h))| ≤
      Ex + (1 / 2 - P.activity.g) * (rate N P.activity.σ M) ^ 2 / (1 - rate N P.activity.σ M)) :
    |x/probabilityUnit (1/2-P.activity.g)
        (R.calibrationCoefficient (amplitude P U) P.rate) P.activity.σ-
      (R.P a h*oldPulse (P.activity.ν*H)+R.P b h*newPulse (P.activity.ν*H))| ≤
      pulseReadError P R label U G M Ex H a b := by
  have hσ := P.activity.σ_pos
  have hw (i j : Fin N) : G i j ≤ matrixEntryBound G :=
    (le_abs_self _).trans (by
      simpa only [matrixEntryBound,Real.norm_eq_abs] using
        norm_le_pi_norm (fun p : Fin N × Fin N ↦ G p.1 p.2) (i,j))
  have hgap (e : E) : |G (label (.inr h)) (label (.inl e))-
      (R.calibrationCoefficient (amplitude P U) P.rate*R.P e h+
        R.calibrationBackground (amplitude P U) P.rate)| ≤
      associationGap R label (amplitude P U) P.rate G := by
    have hh := norm_le_pi_norm (fun p : Fin N × Fin N ↦ G p.1 p.2-
      presentationAssociation R label (amplitude P U) P.rate p.1 p.2)
      (label (.inr h),label (.inl e))
    rw [presentation_association,R.balanced_forward hbal P.rate_pos] at hh
    simpa only [Real.norm_eq_abs,associationGap] using hh
  have hne (e : E) : label (.inr h) ≠ label (.inl e) := by
    intro he
    have hh := label.injective he
    cases hh
  have hl := secondPulse_linear_error P.activity.ν_pos hσ P.activity.g_pos.le hg.le
    hH hM G hG hw hrow hL (label (.inl a)) (label (.inl b)) (label (.inr h))
    (hne a) (hne b)
  have he := (abs_sub_le x
    (secondPulse (ν := P.activity.ν) (g := P.activity.g) hσ hM G hrow hL
      (label (.inl a)) (label (.inl b)) H (2*H) (label (.inr h))) _).trans
      (add_le_add hread hl)
  obtain ⟨hko,hkn⟩ := pulse_weights_nonneg P.activity.ν_pos.le hH
  have hb := pulse_fixed_unit_error (by linarith : 0 < 1/2-P.activity.g)
    (R.calibrationCoefficient_pos hA P.rate_pos) hσ
    (R.calibrationBackground_pos hA P.rate_pos).le hko hkn (hgap a) (hgap b) he
  convert hb using 1
  dsimp [pulseReadError]
  ring

end
end MindFormal.A617Judgment.EpisodeFamily
