import MindFormal.Tools.A695LogicPaper.JointScale
import MindFormal.Example.A617Judgment.EpisodeTrainingChoice

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators NNReal

/-- All members use the very same gain, noise and physical training
duration. The complete original acquisition bill is paid for each stream. -/
theorem joint_training {K : Type*} [Finite K] {N : ℕ}
    (P : Parameters) (Q : K → Generator (Fin N)) (d : K → Fin N → ℝ)
    {U dose Kw X bx δ Dq FW bq bwq qfail : ℝ}
    (hU : 0 ≤ U) (hA : 0 ≤ amplitude P U) (hdose : 0 < dose) (hbx : 0 < bx)
    (hδ : 0 < δ) (hDq : 0 < Dq) (hbq : 0 < bq) (hbwq : 0 < bwq) (hq : 0 < qfail)
    (hcore : ∀ k, populationBill P (Q k) (d k) U dose Kw X bx < δ / 4)
    (hcap : ∀ k, learnedCeiling P (Q k) (d k) U + δ < Kw) (qr : K → ℝ≥0) :
    let bw := δ/(8*Real.exp (dose*matrixBound P X N))
    ∃ R : ℝ,∃ hR : 0 < R,1 < R ∧
      let P' := slowParameters P dose R bx bw hdose hR hbx (by positivity)
      (∀ k,acquisitionError P' (Q k) (d k) U (R^4) Kw X bx bw (fun _ ↦ R^3) < δ ∧
        learnedCeiling P' (Q k) (d k) U+
          acquisitionError P' (Q k) (d k) U (R^4) Kw X bx bw (fun _ ↦ R^3) < Kw ∧
        min 1 (acquisitionPrice P' (Q k) (d k) U (R^4) bx bw (qr k) (fun _ ↦ R^3)+
          PageReductions.Flat.tubePrice N P'.sx P'.sW bq bwq Dq) < qfail) ∧
      P'.m*Dq*FW < δ := by
  intro bw
  let E := Real.exp (dose*matrixBound P X N)
  have hE : 0 < E := Real.exp_pos _
  have hbw : 0 < bw := by dsimp [bw]; positivity
  let ε := min (δ/(8*E)) δ
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R,hR,hcoll,hcont,hnoise⟩ := joint_training_scale
    (fun k ↦ occupationCoefficient P (Q k) (d k) U)
    (fun k ↦ poissonBound P (Q k) (d k) U)
    (fun k ↦ poissonPriceCoefficient P (Q k) (d k) U (qr k))
    (FW := FW) hDq hbx hbw hbq hbwq (show 0 < qfail/2 by positivity) hε N
  have hR0 : 0 < R := lt_trans (by norm_num) hR
  let P' := slowParameters P dose R bx bw hdose hR0 hbx hbw
  refine ⟨R,hR0,hR,?_,hcont.trans_le (min_le_right _ _)⟩
  intro k
  have hocc' : E*(dose*occupationCoefficient P (Q k) (d k) U*
      (2*poissonBound P (Q k) (d k) U/R^4+1/R)) < δ/8 := by
    calc
      _ < E*(δ/(8*E)) :=
        mul_lt_mul_of_pos_left ((hcoll k).1.trans_le (min_le_left _ _)) hE
      _ = _ := by field_simp
  have hbw' : E*bw=δ/8 := by dsimp [bw,E]; field_simp
  have herr := scaled_acquisition_error P (Q k) (d k) hdose hR0 hbx hbw hA hU
    (Kw := Kw) (X := X)
  have herror : acquisitionError P' (Q k) (d k) U (R^4) Kw X bx bw (fun _ ↦ R^3) < δ := by
    change acquisitionError (retune P (dose/R^4) (bx/R^3) (bw/R^3) _ _ _)
      (Q k) (d k) U (R^4) Kw X bx bw (fun _ ↦ R^3) < δ
    have hc := hcore k
    dsimp only [populationBill] at hc
    dsimp only [E] at hocc' hbw'
    nlinarith
  refine ⟨herror,?_,?_⟩
  · change learnedCeiling P (Q k) (d k) U+_ < Kw
    linarith [hcap k]
  · have hp : acquisitionPrice P' (Q k) (d k) U (R^4) bx bw (qr k) (fun _ ↦ R^3) ≤
        PageReductions.Flat.tubePrice N (bx/R^3) (bw/R^3) bx bw (R^4)+
          poissonPriceCoefficient P (Q k) (d k) U (qr k)/R^2 := by
      change acquisitionPrice (retune P (dose/R^4) (bx/R^3) (bw/R^3) _ _ _)
        (Q k) (d k) U (R^4) bx bw (qr k) (fun _ ↦ R^3) ≤ _
      rw [scaled_acquisition_price P (Q k) (d k) hdose hR0 hbx hbw (qr k)]
      exact min_le_right _ _
    have hn : PageReductions.Flat.tubePrice N (bx/R^3) (bw/R^3) bx bw (R^4)+
        PageReductions.Flat.tubePrice N (bx/R^3) (bw/R^3) bq bwq Dq < qfail/2 := by
      simpa only [PageReductions.Flat.tubePrice,add_assoc] using hnoise
    have hm := min_le_right 1 (acquisitionPrice P' (Q k) (d k) U (R^4) bx bw (qr k)
      (fun _ ↦ R^3)+PageReductions.Flat.tubePrice N P'.sx P'.sW bq bwq Dq)
    change min 1 _ ≤ acquisitionPrice P' (Q k) (d k) U (R^4) bx bw (qr k)
      (fun _ ↦ R^3)+PageReductions.Flat.tubePrice N (bx/R^3) (bw/R^3) bq bwq Dq at hm
    linarith [(hcoll k).2]

end
end MindFormal.A695LogicPaper
