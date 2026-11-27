import MindFormal.Example.A641Practice.MaintenanceReference

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Maintenance
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

theorem paired_event {δ p : ℝ} (hδ : 0<δ) (hp : 0<p) :
    ∃ ε,∃ hε : 0<ε,∃ good : Set Ω,MeasurableSet good ∧ 1-p≤B.μ.real good ∧
      ∀ z∈good,∀ paid : Bool,
        (experiment B hB ε hε paid true).own.data.toPhysicalNoiseData.Good z ∧
          ∀ t∈Icc (0:ℝ) horizon,
            ‖((experiment B hB ε hε paid true).supportHistory z).state t-
              (reference true).path.IccExtend horizon.coe_nonneg t‖<δ := by
  let := B.probability
  obtain ⟨b,hb,hclose⟩ := native_tolerance B hB hδ
  obtain ⟨ε,hε,hprice⟩ := A640Settings.positive_noise_choice hb
    (by norm_num [horizon] : (0:ℝ)<horizon) hp
  let badHi := bad B hB ε hε true true b
  let badLo := bad B hB ε hε false true b
  have hbad : B.μ.real (badHi∪badLo)≤p := by
    have h1 := noise_price B hB ε hε true true hb (by norm_num [horizon])
    have h2 := noise_price B hB ε hε false true hb (by norm_num [horizon])
    have hu := measureReal_union_le (μ:=B.μ) badHi badLo
    change B.μ.real badHi≤_ at h1
    change B.μ.real badLo≤_ at h2
    linarith
  obtain ⟨good,hgm,hgp,hg⟩ := Page.certified_event B.μ (badHi∪badLo) univ
    (fun z ↦ ∀ paid : Bool,
      (experiment B hB ε hε paid true).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) horizon,
          ‖((experiment B hB ε hε paid true).supportHistory z).state t-
            (reference true).path.IccExtend horizon.coe_nonneg t‖<δ)
    (ε:=0) hbad (by simp) (by
      filter_upwards [noise_window B hB ε hε true true hb.le,
        noise_window B hB ε hε false true hb.le,
        physicalBrownian_good_ae (experiment B hB ε hε true true).own.data.toPhysicalNoiseData,
        physicalBrownian_good_ae (experiment B hB ε hε false true).own.data.toPhysicalNoiseData]
        with z hwh hwl hzh hzl hn _
      have hnh : z∉badHi := fun h ↦ hn (Or.inl h)
      have hnl : z∉badLo := fun h ↦ hn (Or.inr h)
      intro paid
      cases paid
      · exact ⟨hzl,hclose ε hε false z hzl (hwl hnl)⟩
      · exact ⟨hzh,hclose ε hε true z hzh (hwh hnh)⟩)
  exact ⟨ε,hε,good,hgm,by simpa only [sub_zero] using hgp,hg⟩

/-- Complete admitted unpaid and correctly act-contingent paid experience,
from the source calibrated entering bank, with a finite retained distinction,
strict positive complete II contrast write, both III writes, actual IV/V and
causal input perturbation. All eighteen original nontrace drivers are paid
in each run. The common strict-time horizon and amplitude are constructed. -/
def MaintenanceClaim (p : ℝ) : Prop :=
  ∃ h ε : ℝ,∃ hε : 0<ε,0<h ∧ h<(horizon:ℝ) ∧ ∃ good : Set Ω,
    MeasurableSet good ∧ 1-p≤B.μ.real good ∧ ∀ z∈good,∀ paid : Bool,
      let G := (experiment B hB ε hε paid true).supportHistory z
      ((G.native horizon false).search 0).event=some (0,0) ∧
      ((G.native horizon true).search 0).event=some (0,0) ∧
      ∀ t∈Ioc 0 h,G.input t=after true ∧ G.pulse t=focus ∧
        1/25 < contrast G 0 1 2 t ∧
        0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (0,1))-
          assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (0,2)) ∧
        0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (0,0,())))) ∧
        0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (0,1,()))))

theorem finite_maintenance {p : ℝ} (hp : 0<p) : MaintenanceClaim B hB p := by
  obtain ⟨δ,hδ,hneighborhood⟩ := live_neighborhood
  obtain ⟨h,hh,hhH,href⟩ := short_reference (half_pos hδ)
  obtain ⟨ε,hε,good,hgm,hgp,hg⟩ := paired_event B hB (half_pos hδ) hp
  refine ⟨h,ε,hε,hh,hhH,good,hgm,hgp,?_⟩
  intro z hz paid
  let G := (experiment B hB ε hε paid true).supportHistory z
  refine ⟨initial_events G true (actual_initial B hB ε hε paid true z) rfl horizon false,
    initial_events G true (actual_initial B hB ε hε paid true z) rfl horizon true,?_⟩
  intro t ht
  have htH : t∈Icc (0:ℝ) horizon := ⟨ht.1.le,ht.2.trans hhH.le⟩
  have hi := actual_return B hB ε hε paid true (hg z hz paid).1 ⟨ht.1,htH.2⟩
  have hq := actual_focus B hB ε hε paid true z htH
  have hs : ‖G.state t-(initial true).val‖<δ := by
    calc _ ≤ ‖G.state t-(reference true).path.IccExtend horizon.coe_nonneg t‖+
        ‖(reference true).path.IccExtend horizon.coe_nonneg t-(initial true).val‖ :=
          by
            convert norm_add_le (G.state t-(reference true).path.IccExtend horizon.coe_nonneg t)
              ((reference true).path.IccExtend horizon.coe_nonneg t-(initial true).val) using 1
            abel_nf
      _ < δ/2+δ/2 := add_lt_add ((hg z hz paid).2 t htH) (href t ⟨ht.1.le,ht.2⟩)
      _ = δ := by ring
  have hl := hneighborhood (G.state t) hs
  dsimp only [live] at hl
  have hw := writer_physical (G.state t) (G.realPath t).property
  rw [hw] at hl
  refine ⟨hi,hq,hl.1,?_⟩
  rw [hi,hq]
  exact hl.2

end
end MindFormal.A641Practice.Maintenance
