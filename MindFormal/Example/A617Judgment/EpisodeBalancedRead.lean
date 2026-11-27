import MindFormal.Example.A617Judgment.EpisodeRestLikelihoodEvent
import MindFormal.Example.A617Judgment.EpisodePresentation
import MindFormal.Tools.A617Judgment.EpisodeBalance
set_option linter.style.header false

/-! P3/A4 is a fixed-unit read of the original learner on its proved
N3/N5 event. The finite association gap remains in the price. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Eport Hport : Type*} [Fintype Eport] [Fintype Hport]
    [Nonempty Eport] [Nonempty Hport]
    {N : ℕ} [NeZero N]

def associationGap (R : Table Eport Hport) (label : Eport ⊕ Hport ≃ Fin N)
    (A rate : ℝ) (G : Fin N → Fin N → ℝ) : ℝ :=
  ‖fun p : Fin N × Fin N ↦ G p.1 p.2-presentationAssociation R label A rate p.1 p.2‖

def matrixEntryBound (G : Fin N → Fin N → ℝ) : ℝ :=
  ‖fun p : Fin N × Fin N ↦ G p.1 p.2‖

def balancedReadError (P : Parameters) (R : Table Eport Hport)
    (label : Eport ⊕ Hport ≃ Fin N) (U : ℝ) (G : Fin N → Fin N → ℝ)
    (M H Ex : ℝ) (e : Eport) : ℝ :=
  let c := R.calibrationCoefficient (amplitude P U) P.rate
  let d := R.calibrationBackground (amplitude P U) P.rate
  let a := 1/2-P.activity.g
  let L := PageReductions.Query.rate N P.activity.σ M
  let B := queryB a G (label (.inl e))
  d/c+associationGap R label (amplitude P U) P.rate G/c+
    (a*matrixEntryBound G*B/(4*P.activity.σ^2)+P.activity.g+a*L^2/(1-L)+
      (1-P.activity.g)*Real.exp (-P.activity.ν*(1-L)*H)+Ex)/
        probabilityUnit a c P.activity.σ

omit [NeZero N] in
theorem balanced_port_error (P : Parameters) (R : Table Eport Hport)
    (label : Eport ⊕ Hport ≃ Fin N) (hbal : R.Balanced) {U : ℝ}
    (hA : 0 < amplitude P U) (hg : P.activity.g < 1 / 2)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (M H Ex : ℝ) (e : Eport) (h : Hport) (x : ℝ)
    (hread : |x - max (queryC (1 / 2 - P.activity.g) G (label (.inl e)) (label (.inr h)) /
        (2 * P.activity.σ + queryB (1 / 2 - P.activity.g) G (label (.inl e))) - P.activity.g) 0| ≤
      (1 - P.activity.g) * Real.exp
        (-P.activity.ν * (1 - PageReductions.Query.rate N P.activity.σ M) * H) +
      (1 / 2 - P.activity.g) * (PageReductions.Query.rate N P.activity.σ M) ^ 2 /
        (1 - PageReductions.Query.rate N P.activity.σ M) + Ex) :
    |x/probabilityUnit (1/2-P.activity.g)
      (R.calibrationCoefficient (amplitude P U) P.rate) P.activity.σ-R.P e h| ≤
        balancedReadError P R label U G M H Ex e := by
  let a := 1/2-P.activity.g
  let c := R.calibrationCoefficient (amplitude P U) P.rate
  let d := R.calibrationBackground (amplitude P U) P.rate
  let ep := label (.inl e)
  let hp := label (.inr h)
  have ha : 0 < a := by dsimp [a]; linarith
  have hB : 0 ≤ queryB a G ep := by
    unfold queryB
    exact mul_nonneg ha.le (add_nonneg (hG ep ep)
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
  have hbound : G hp ep ≤ matrixEntryBound G :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,matrixEntryBound] using
        norm_le_pi_norm (fun p : Fin N × Fin N ↦ G p.1 p.2) (hp,ep))
  have hgap : |G hp ep-(c*R.P e h+d)| ≤
      associationGap R label (amplitude P U) P.rate G := by
    have hh := norm_le_pi_norm
      (fun p : Fin N × Fin N ↦ G p.1 p.2-
        presentationAssociation R label (amplitude P U) P.rate p.1 p.2) (hp,ep)
    rw [presentation_association,R.balanced_forward hbal P.rate_pos] at hh
    simpa only [Real.norm_eq_abs,associationGap,c,d] using hh
  have hr : |x-max (a*G hp ep/(2*P.activity.σ+queryB a G ep)-P.activity.g) 0| ≤
      (1-P.activity.g)*Real.exp
        (-P.activity.ν*(1-PageReductions.Query.rate N P.activity.σ M)*H)+
      a*(PageReductions.Query.rate N P.activity.σ M)^2/
        (1-PageReductions.Query.rate N P.activity.σ M)+Ex := by
    change |x-max (a*max (G hp ep) 0/(2*P.activity.σ+queryB a G ep)-P.activity.g) 0| ≤ _ at hread
    simpa only [max_eq_left (hG hp ep)] using hread
  have hh := fixed_unit_error ha P.activity.σ_pos
    (R.calibrationCoefficient_pos hA P.rate_pos)
    (R.calibrationBackground_pos hA P.rate_pos).le P.activity.g_pos.le
    hB (hG hp ep) hbound hgap hr
  convert hh using 1
  dsimp [balancedReadError,a,c,d]
  ring

end
end MindFormal.A617Judgment.EpisodeFamily
