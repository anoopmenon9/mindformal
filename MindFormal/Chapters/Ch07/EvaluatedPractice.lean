import MindFormal.Chapters.Ch07.PracticeCorners
import MindFormal.Chapters.Ch07.ReadComparisons
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The named scalar/query corners in LI1--LI4, with criterion-time,
whole-pool and training-count inversions. -/
namespace MindFormal.EvaluatedPractice
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem savings {omega rate zi z0 zb zp zc : ℝ} (ho : 0 < omega) (hr : 0 < rate)
    (h0 : z0 ≤ zb) (hbp : zb < zp) (hpc : zp ≤ zc) (hc : zc < zi) :
    let b := (zb-z0)/(zi-z0)
    let p := (zp-zb)/(zi-z0)
    let K := Real.log ((zi-z0)/(zi-zc))
    let z := fun d ↦ zb+(zp-zb)*Real.exp (-rate*d)
    let original := (1/omega)*K
    let relearn := fun d ↦ (1/omega)*Real.log ((zi-z d)/(zi-zc))
    0 < original ∧
    (∀ d ∈ Ici (0:ℝ), 0 ≤ relearn d ∧
      zi+(z d-zi)*Real.exp (-omega*relearn d)=zc ∧
      (∀ t, 0 ≤ t → t < relearn d → zi+(z d-zi)*Real.exp (-omega*t) < zc) ∧
      1-relearn d/original=LogarithmicPractice.curve K b p rate d) ∧
    (∀ d ∈ Ici (0:ℝ), HasDerivAt (LogarithmicPractice.curve K b p rate)
        (LogarithmicPractice.first K b p rate d) d ∧
      HasDerivAt (LogarithmicPractice.first K b p rate)
        (LogarithmicPractice.second K b p rate d) d ∧
      LogarithmicPractice.first K b p rate d < 0 ∧
      0 < LogarithmicPractice.second K b p rate d) ∧
    StrictAntiOn (LogarithmicPractice.curve K b p rate) (Ici 0) ∧
    StrictConvexOn ℝ (Ici 0) (LogarithmicPractice.curve K b p rate) := by
  intro b p K z original relearn
  have hd : 0 < zi-z0 := by linarith
  have hdz : 0 < zi-zc := by linarith
  have hp : 0 < p := div_pos (by linarith) hd
  have hsum : b+p < 1 := by
    dsimp [b,p]
    rw [← add_div,div_lt_one hd]
    linarith
  have hK : 0 < K := Real.log_pos ((one_lt_div hdz).mpr (by linarith))
  have shape := LogarithmicPractice.shape hK hp hr hsum
  refine ⟨mul_pos (div_pos zero_lt_one ho) hK,fun d hdelay ↦ ?_,shape.1,shape.2⟩
  have he : Real.exp (-rate*d) ≤ 1 := Real.exp_le_one_iff.mpr (by have hd0 : 0 ≤ d := hdelay; nlinarith)
  have hzd : z d ≤ zc := by dsimp [z]; nlinarith
  have hz0 : z0 ≤ z d := by
    have hp' := mul_nonneg (sub_nonneg.mpr hbp.le) (Real.exp_pos (-rate*d)).le
    dsimp [z];linarith
  have ts := savings_time ho hc hzd
  have hs := LogarithmicPractice.savings_identity ho.ne' hd hdz (by linarith : 0 < zi-z d) hK.ne'
  have hret : (z d-z0)/(zi-z0)=LogarithmicPractice.retained b p rate d := by
    dsimp [z,LogarithmicPractice.retained,b,p];field_simp;ring
  refine ⟨by simpa [relearn,one_div] using ts.1,?_,?_,?_⟩
  · simpa [relearn,one_div] using ts.2.1
  · simpa [relearn,one_div] using ts.2.2
  · simpa only [relearn,original,K,hret,LogarithmicPractice.curve] using hs

theorem latency {nu target start limit z rate : ℝ} (threshold : ℝ → ℝ)
    (hn : 0 < nu) (hz : 0 < z) (hz1 : z < 1) (hr : 0 < rate)
    (hlimit : limit < target)
    (calibration : ∀ N ∈ Ici (0:ℝ), target-threshold N=(target-limit)*(1-z*Real.exp (-rate*N)))
    (interior : ∀ N ∈ Ici (0:ℝ), start < threshold N) :
    let D := fun N ↦ (1/nu)*Real.log ((target-start)/(target-threshold N))
    let Dinf := (1/nu)*Real.log ((target-start)/(target-limit))
    (∀ N ∈ Ici (0:ℝ),
      target+(start-target)*Real.exp (-nu*D N)=threshold N ∧
      (∀ t, t < D N → target+(start-target)*Real.exp (-nu*t) < threshold N) ∧
      D N-Dinf=LogarithmicPractice.curve nu 0 z rate N) ∧
    (∀ N ∈ Ici (0:ℝ), HasDerivAt (LogarithmicPractice.curve nu 0 z rate)
        (LogarithmicPractice.first nu 0 z rate N) N ∧
      HasDerivAt (LogarithmicPractice.first nu 0 z rate)
        (LogarithmicPractice.second nu 0 z rate N) N ∧
      LogarithmicPractice.first nu 0 z rate N < 0 ∧ 0 < LogarithmicPractice.second nu 0 z rate N) ∧
    StrictAntiOn (LogarithmicPractice.curve nu 0 z rate) (Ici 0) ∧
    StrictConvexOn ℝ (Ici 0) (LogarithmicPractice.curve nu 0 z rate) := by
  intro D Dinf
  have shape := LogarithmicPractice.shape (b := 0) hn hz hr (by simpa using hz1)
  refine ⟨fun N hN ↦ ?_,shape.1,shape.2⟩
  have hd := LogarithmicPractice.domain (b := 0) hz hr (by simpa using hz1) hN
  have hdef : 0 < 1-z*Real.exp (-rate*N) := by
    simpa only [LogarithmicPractice.retained,zero_add,sub_pos] using hd
  have ht : threshold N < target := by
    have h := calibration N hN
    have hpos := mul_pos (sub_pos.mpr hlimit) hdef
    linarith
  have hst : start < target := (interior N hN).trans ht
  have cross := (latency_cases hn hst.le le_rfl).2.1
    (by simpa using interior N hN) ht
  exact ⟨cross.1,cross.2.2,LogarithmicPractice.latency_identity hn.ne'
    (by linarith) (by linarith) hdef (calibration N hN)⟩

theorem required_strict {G g h1 h2 : ℝ} (hG : 0 < G) (h12 : h1 < h2)
    (hupper : g+h2 < 1) : PracticeThresholds.required G g h1 < PracticeThresholds.required G g h2 := by
  have hd1 : 0 < 1-g-h1 := by linarith
  have hd2 : 0 < 1-g-h2 := by linarith
  unfold PracticeThresholds.required
  apply mul_lt_mul_of_pos_right _ hG
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

theorem devaluation {G g Gamma chiC chiD base cue wi delta rate : ℝ}
    (hG : 0 < G) (hg : 0 ≤ g) (hGamma : 0 < Gamma) (hcue : 0 < cue)
    (hC : 0 < chiC) (hCD : chiC < chiD) (hD : g+chiD/Gamma < 1)
    (hdelta : 0 < delta) (hr : 0 < rate)
    (hroot : (PracticeThresholds.required G g (chiD/Gamma)-base)/cue < wi) :
    let WC := (PracticeThresholds.required G g (chiC/Gamma)-base)/cue
    let WD := (PracticeThresholds.required G g (chiD/Gamma)-base)/cue
    let W := fun N ↦ wi-delta*Real.exp (-rate*N)
    let NC := (1/rate)*Real.log (delta/(wi-WC))
    let ND := (1/rate)*Real.log (delta/(wi-WD))
    WC < WD ∧ NC < ND ∧
    (∀ N, chiC ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g ↔ NC ≤ N) ∧
    (∀ N, chiD ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g ↔ ND ≤ N) ∧
    (∀ N : ℕ, NC ≤ N → (N:ℝ) < ND →
      chiC ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g ∧
      ¬chiD ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g) ∧
    (∀ N : ℕ, ND ≤ N → chiD ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g) := by
  intro WC WD W NC ND
  have hchiD : 0 < chiD := hC.trans hCD
  have hh : chiC/Gamma < chiD/Gamma := (div_lt_div_iff_of_pos_right hGamma).mpr hCD
  have hc : g+chiC/Gamma < 1 := by linarith
  have hw : WC < WD := (div_lt_div_iff_of_pos_right hcue).mpr
    (sub_lt_sub_right (required_strict hG hh hD) base)
  have hn : NC < ND := by
    apply mul_lt_mul_of_pos_left _ (div_pos zero_lt_one hr)
    apply Real.log_lt_log (div_pos hdelta (by linarith))
    exact div_lt_div_of_pos_left hdelta (by linarith) (by linarith)
  have qual (chi : ℝ) (hchi : 0 < chi) (hgh : g+chi/Gamma < 1)
      (hstar : (PracticeThresholds.required G g (chi/Gamma)-base)/cue < wi) (N : ℝ) :
      chi ≤ Gamma*PracticeThresholds.target (base+W N*cue) G g ↔
        (1/rate)*Real.log (delta/(wi-(PracticeThresholds.required G g (chi/Gamma)-base)/cue)) ≤ N := by
    rw [PracticeThresholds.query_threshold hG hg hGamma hchi hgh]
    have hc' := (PracticeThresholds.learned_crossing (N := N) hdelta hr hstar).1
    rw [← hc',div_le_iff₀ hcue]
    dsimp [W]
    constructor <;> intro h <;> nlinarith
  have qC := qual chiC hC hc (hw.trans hroot)
  have qD := qual chiD hchiD hD hroot
  exact ⟨hw,hn,qC,qD,fun N hNC hND ↦ ⟨(qC N).mpr hNC,fun h ↦ not_le_of_gt hND ((qD N).mp h)⟩,
    fun N hND ↦ (qD N).mpr hND⟩

end
end MindFormal.EvaluatedPractice
