import MindFormal.Example.A617Judgment.EpisodePaddedScaling
set_option linter.style.header false

/-! A finite training-time and strictly positive noise choice closes the
native acquisition cap and the combined acquisition/continuation bill.
The primitive population-error inequality is discharged by the corner
path when this lemma is used for calibration. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Episodes
open scoped BigOperators NNReal
variable {N : ℕ} (P : Parameters) (Q : Generator (Fin N)) (d : Fin N → ℝ)

def paddedPopulationBill (U dose Kw X bx : ℝ) : ℝ :=
  Real.exp (dose*matrixBound P X (N+1))*dose*
    (forceError P U X (activityError P U Kw X bx (N+1))+
      matrixError P U X (activityError P U Kw X bx (N+1)) (N+1)*learnedCeiling P Q d U)

theorem padded_finite_training_choice {U dose Kw X bx δ Dq FW bq bwq q : ℝ}
    (hU : 0 ≤ U) (hA : 0 ≤ amplitude P U) (hdose : 0 < dose) (hbx : 0 < bx)
    (hδ : 0 < δ) (hDq : 0 < Dq) (hbq : 0 < bq) (hbwq : 0 < bwq) (hq : 0 < q)
    (hcore : paddedPopulationBill P Q d U dose Kw X bx < δ / 4)
    (hcap : learnedCeiling P Q d U + δ < Kw) (qr : ℝ≥0) :
    let bw := δ/(8*Real.exp (dose*matrixBound P X (N+1)))
    ∃ R : ℝ, ∃ hR : 0 < R, 1 < R ∧
      let P' := slowParameters P dose R bx bw hdose hR hbx (by positivity)
      paddedAcquisitionError P' Q d U (R^4) Kw X bx bw (fun _ ↦ R^3) < δ ∧
      learnedCeiling P' Q d U+
        paddedAcquisitionError P' Q d U (R^4) Kw X bx bw (fun _ ↦ R^3) < Kw ∧
      min 1 (paddedAcquisitionPrice P' Q d U (R^4) bx bw qr (fun _ ↦ R^3)+
        PageReductions.Flat.tubePrice (N+1) P'.sx P'.sW bq bwq Dq) < q ∧ P'.m*Dq*FW < δ := by
  intro bw
  let E := Real.exp (dose*matrixBound P X (N+1))
  have hE : 0 < E := Real.exp_pos _
  have hbw : 0 < bw := by dsimp [bw]; positivity
  let ε := min (δ/(8*E)) δ
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R,hR,hmp,hxp,hWp,hocc,hcont,hpoi,hnoise⟩ := finite_training_scale
    (C := occupationCoefficient P Q d U) (B := poissonBound P Q d U)
    (K := poissonPriceCoefficient P Q d U qr) (FW := FW) hdose hDq hbx hbw hbq hbwq
    (show 0 < q/2 by positivity) hε (N+1)
  have hR0 : 0 < R := lt_trans (by norm_num) hR
  let P' := slowParameters P dose R bx bw hdose hR0 hbx hbw
  have hocc' : E*(dose*occupationCoefficient P Q d U*(2*poissonBound P Q d U/R^4+1/R)) < δ/8 := by
    calc
      _ < E*(δ/(8*E)) := mul_lt_mul_of_pos_left
        (hocc.trans_le (min_le_left _ _)) hE
      _ = _ := by field_simp
  have hbw' : E*bw = δ/8 := by dsimp [bw,E]; field_simp
  have herr := padded_scaled_acquisition_error P Q d hdose hR0 hbx hbw hA hU
    (Kw := Kw) (X := X)
  have herror : paddedAcquisitionError P' Q d U (R^4) Kw X bx bw (fun _ ↦ R^3) < δ := by
    change paddedAcquisitionError (retune P (dose/R^4) (bx/R^3) (bw/R^3) _ _ _) Q d U
      (R^4) Kw X bx bw (fun _ ↦ R^3) < δ
    dsimp only [paddedPopulationBill] at hcore
    dsimp only [E] at hocc' hbw'
    nlinarith
  refine ⟨R,hR0,hR,herror,?_,?_,?_⟩
  · change learnedCeiling P Q d U+_ < Kw
    linarith
  · have hp : paddedAcquisitionPrice P' Q d U (R^4) bx bw qr (fun _ ↦ R^3) ≤
        PageReductions.Flat.tubePrice (N+1) (bx/R^3) (bw/R^3) bx bw (R^4)+
          poissonPriceCoefficient P Q d U qr/R^2 := by
      change paddedAcquisitionPrice (retune P (dose/R^4) (bx/R^3) (bw/R^3) _ _ _) Q d U
        (R^4) bx bw qr (fun _ ↦ R^3) ≤ _
      rw [padded_scaled_acquisition_price P Q d hdose hR0 hbx hbw qr]
      exact min_le_right _ _
    have hn : PageReductions.Flat.tubePrice (N+1) (bx/R^3) (bw/R^3) bx bw (R^4)+
        PageReductions.Flat.tubePrice (N+1) (bx/R^3) (bw/R^3) bq bwq Dq < q/2 := by
      simpa only [PageReductions.Flat.tubePrice,add_assoc] using hnoise
    have hm := min_le_right 1 (paddedAcquisitionPrice P' Q d U (R^4) bx bw qr (fun _ ↦ R^3)+
      PageReductions.Flat.tubePrice (N+1) P'.sx P'.sW bq bwq Dq)
    change min 1 _ ≤ paddedAcquisitionPrice P' Q d U (R^4) bx bw qr (fun _ ↦ R^3)+
      PageReductions.Flat.tubePrice (N+1) (bx/R^3) (bw/R^3) bq bwq Dq at hm
    linarith
  · exact hcont.trans_le (min_le_right _ _)

end
end MindFormal.A617Judgment.EpisodeFamily
