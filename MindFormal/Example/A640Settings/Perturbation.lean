import MindFormal.Example.A640Settings.Experiment
import MindFormal.Example.A640Settings.ModeReference
import MindFormal.Run.A640Settings.ShortCorridor
import MindFormal.Tools.A640Settings.NoiseChoice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set MeasureTheory
open scoped NNReal

def fixedReference (mode : Fin 3) (high : Bool) :=
  modeReference mode high (1/10) (by norm_num) (by norm_num)

theorem input_bound (mode : Fin 3) : ‖after mode‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  fin_cases mode <;> fin_cases i <;> norm_num [after]

/-- The excursion allowance is chosen from the proved full reference and
its compact coefficient constant, independently of the actual noise amplitude
and of the common awareness bar in the permitted initial-race interval. -/
theorem settings_tolerance (mode : Fin 3) (high : Bool) {δ : ℝ} (hδ : 0<δ) :
    ∃ b,0<b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
      (hB : CompletedEquationGround B) (ε a : ℝ) (hε : 0<ε) (ha : 0≤a) (_ha1 : a≤1/4)
      (z : Ω),
      (experiment B hB mode high ε a hε ha shortHorizon).own.data.toPhysicalNoiseData.Good z →
      (∀ t : HorizonTime (shortHorizon:ℝ),
        ‖((experiment B hB mode high ε a hε ha shortHorizon).supportHistory z).driver
          ⟨t,t.property.1⟩‖≤b) →
      ∀ t∈Icc (0:ℝ) shortHorizon,
        ‖((experiment B hB mode high ε a hε ha shortHorizon).supportHistory z).state t-
          (reference mode high (1/10) (by norm_num)).state t‖<δ := by
  let R := fixedReference mode high
  let hd := (reference mode high (1/10) (by norm_num)).regular
  let E := Real.exp (2*referenceConstant R hd 1*(shortHorizon:ℝ))
  let b := min 1 δ/(4*E)
  have hE : 0<E := Real.exp_pos _
  have hb : 0<b := div_pos (lt_min (by norm_num) hδ) (mul_pos (by norm_num) hE)
  have hp : referencePrice R hd 1 b=min 1 δ/2 := by
    unfold referencePrice
    change 2*(min 1 δ/(4*E))*E=min 1 δ/2
    field_simp
    ring
  have hp1 : referencePrice R hd 1 b<1 := by rw [hp];linarith [min_le_left (1:ℝ) δ]
  have hpδ : referencePrice R hd 1 b<δ := by rw [hp];linarith [min_le_right (1:ℝ) δ]
  refine ⟨b,hb,?_⟩
  intro Ω _ B hB ε a hε ha ha1 z hz hw t ht
  let G := (experiment B hB mode high ε a hε ha shortHorizon).supportHistory z
  have hr : G.reads=(mind mode high 1 a).reads := reads_eq mode high ε a
  have hi0 : G.state 0=(initial mode).val := actual_initial B hB mode high ε a hε ha shortHorizon z
  have hi : EqOn G.input R.input (Ioc 0 (shortHorizon:ℝ)) := by
    intro s hs
    change G.input s=after mode
    exact actual_return B hB mode high ε a hε ha shortHorizon hz ha1 hs
      (hs.2.trans (by change (1/2:ℝ)≤1;norm_num))
  have hq : EqOn G.pulse R.mode (Ioc 0 (shortHorizon:ℝ)) := by
    intro s hs
    change G.pulse s=focus mode
    exact pulse_eq G mode high a ha1 hi0 hr (actual_pause B hB mode high ε a hε ha shortHorizon z true)
      shortHorizon ⟨hs.1.le,hs.2⟩
      (lt_of_le_of_lt hs.2 (by change (1/2:ℝ)<1;norm_num))
  have hh := native_reference_corridor G R 1 b hb.le rfl (fun _ _ ↦ input_bound mode)
    hi hq hw hp1 t ht
  have hRt : R.path.IccExtend shortHorizon.coe_nonneg t=
      (reference mode high (1/10) (by norm_num)).state t :=
    mode_reference_state mode high (1/10) (by norm_num) (by norm_num) t ht
  rw [hRt] at hh
  exact hh.trans_lt hpδ

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

/-- Both complete native runs are simultaneously as close to their full
references as a requested strict tolerance, on a measurable event of mass
at least 1-p. The amplitude is positive and the same in both runs; no
independence between the pair's errors is required. -/
theorem paired_settings_event (mode : Fin 3) {δ p a : ℝ}
    (hδ : 0<δ) (hp : 0<p) (ha : 0≤a) (ha1 : a≤1/4) :
    ∃ ε,∃ hε : 0<ε,∃ good : Set Ω,MeasurableSet good ∧ 1-p≤B.μ.real good ∧
      ∀ z∈good,∀ high : Bool,
        ((experiment B hB mode high ε a hε ha shortHorizon).own.data.toPhysicalNoiseData.Good z ∧
          ∀ t∈Icc (0:ℝ) shortHorizon,
            ‖((experiment B hB mode high ε a hε ha shortHorizon).supportHistory z).state t-
              (reference mode high (1/10) (by norm_num)).state t‖<δ) := by
  let := B.probability
  obtain ⟨bh,hbh,hhi⟩ := settings_tolerance mode true hδ
  obtain ⟨bl,hbl,hlo⟩ := settings_tolerance mode false hδ
  let b := min bh bl
  have hb : 0<b := lt_min hbh hbl
  obtain ⟨ε,hε,hprice⟩ := positive_noise_choice hb
    (by change (0:ℝ)<1/2;norm_num : (0:ℝ)<shortHorizon) hp
  let badHi := bad B hB mode true ε a hε ha shortHorizon b
  let badLo := bad B hB mode false ε a hε ha shortHorizon b
  have hbad : B.μ.real (badHi∪badLo)≤p := by
    have h1 := noise_price B hB mode true ε a hε ha shortHorizon hb
      (by change (0:ℝ≥0)<1/2;norm_num)
    have h2 := noise_price B hB mode false ε a hε ha shortHorizon hb
      (by change (0:ℝ≥0)<1/2;norm_num)
    have hu := measureReal_union_le (μ:=B.μ) badHi badLo
    change B.μ.real badHi≤_ at h1
    change B.μ.real badLo≤_ at h2
    linarith
  obtain ⟨good,hgm,hgp,hg⟩ := Page.certified_event B.μ (badHi∪badLo) univ
    (fun z ↦ ∀ high : Bool,
      (experiment B hB mode high ε a hε ha shortHorizon).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) shortHorizon,
          ‖((experiment B hB mode high ε a hε ha shortHorizon).supportHistory z).state t-
            (reference mode high (1/10) (by norm_num)).state t‖<δ)
    (ε:=0) hbad (by simp) (by
      filter_upwards [noise_window B hB mode true ε a hε ha shortHorizon hb.le,
        noise_window B hB mode false ε a hε ha shortHorizon hb.le,
        physicalBrownian_good_ae (experiment B hB mode true ε a hε ha shortHorizon).own.data.toPhysicalNoiseData,
        physicalBrownian_good_ae (experiment B hB mode false ε a hε ha shortHorizon).own.data.toPhysicalNoiseData]
        with z hwh hwl hzh hzl hn _
      have hnh : z∉badHi := fun h ↦ hn (Or.inl h)
      have hnl : z∉badLo := fun h ↦ hn (Or.inr h)
      intro high
      cases high
      · exact ⟨hzl,hlo B hB ε a hε ha ha1 z hzl
          (fun t ↦ (hwl hnl t).trans (min_le_right bh bl))⟩
      · exact ⟨hzh,hhi B hB ε a hε ha ha1 z hzh
          (fun t ↦ (hwh hnh t).trans (min_le_left bh bl))⟩)
  exact ⟨ε,hε,good,hgm,by simpa only [sub_zero] using hgp,hg⟩

end
end MindFormal.A640Settings.Native
