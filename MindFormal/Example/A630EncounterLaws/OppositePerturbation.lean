import MindFormal.Example.A630EncounterLaws.OppositeExperiment
import MindFormal.Run.A640Settings.ShortCorridor
import MindFormal.Tools.A640Settings.NoiseChoice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A630EncounterLaws.Opposite
noncomputable section
open Set MeasureTheory A640Settings
open scoped NNReal

theorem tolerance (k : Fin 3) (up high : Bool) {δ : ℝ} (hδ : 0<δ) :
    ∃ b,0<b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
      (hB : CompletedEquationGround B) (ε bar : ℝ) (hε : 0<ε) (z : Ω),
      (experiment B hB k up high ε bar hε horizon).own.data.toPhysicalNoiseData.Good z →
      (∀ t : HorizonTime (horizon:ℝ),
        ‖((experiment B hB k up high ε bar hε horizon).supportHistory z).driver
          ⟨t,t.property.1⟩‖≤b) →
      ∀ t∈Icc (0:ℝ) horizon,
        ‖((experiment B hB k up high ε bar hε horizon).supportHistory z).state t-
          (reference k up high).state t‖<δ := by
  let R := comparison k up high
  let hd := (reference k up high).regular
  let E := Real.exp (2*referenceConstant R hd 1*(horizon:ℝ))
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
  intro Ω _ B hB ε bar hε z hz hw t ht
  let G := (experiment B hB k up high ε bar hε horizon).supportHistory z
  have hi0 : G.state 0=initial.val := actual_initial B hB k up high ε bar hε horizon z
  have hi : EqOn G.input R.input (Ioc 0 (horizon:ℝ)) := by
    intro s hs
    exact actual_input B hB k up high ε bar hε horizon hz ⟨hs.1.le,hs.2⟩
  have hq : EqOn G.pulse R.mode (Ioc 0 (horizon:ℝ)) := by
    intro s hs
    exact pulse_eq G k up high ε bar hi0 rfl
      (actual_pause B hB k up high ε bar hε horizon z true)
      horizon ⟨hs.1.le,hs.2⟩
      (hs.2.trans_lt (by change (1/2:ℝ)<1;norm_num))
  have hh := native_reference_corridor G R 1 b hb.le rfl (fun _ _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i;change |input i|≤1;norm_num [input]) hi hq hw hp1 t ht
  have he : R.path.IccExtend horizon.coe_nonneg t=(reference k up high).state t :=
    ResponsivePerturbation.reference_state _ rfl horizon t ht
  rw [he] at hh
  exact hh.trans_lt hpδ

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

/-- Both original-noise runs have the required full-state enclosure on
a measurable event with an arbitrarily high prescribed probability.
No independence between these two error events is used. -/
theorem paired_event (k : Fin 3) (up : Bool) {δ p : ℝ}
    (hδ : 0<δ) (hp : 0<p) (bar : ℝ) :
    ∃ ε,∃ hε : 0<ε,∃ good : Set Ω,MeasurableSet good ∧ 1-p≤B.μ.real good ∧
      ∀ z∈good,∀ high : Bool,
        (experiment B hB k up high ε bar hε horizon).own.data.toPhysicalNoiseData.Good z ∧
          ∀ t∈Icc (0:ℝ) horizon,
            ‖((experiment B hB k up high ε bar hε horizon).supportHistory z).state t-
              (reference k up high).state t‖<δ := by
  let := B.probability
  obtain ⟨bh,hbh,hhi⟩ := tolerance k up true hδ
  obtain ⟨bl,hbl,hlo⟩ := tolerance k up false hδ
  let b := min bh bl
  have hb : 0<b := lt_min hbh hbl
  obtain ⟨ε,hε,hprice⟩ := positive_noise_choice hb
    (by change (0:ℝ)<1/2;norm_num : (0:ℝ)<horizon) hp
  let badHi := bad B hB k up true ε bar hε horizon b
  let badLo := bad B hB k up false ε bar hε horizon b
  have hbad : B.μ.real (badHi∪badLo)≤p := by
    have h1 := noise_price B hB k up true ε bar hε horizon hb
      (by change (0:ℝ≥0)<1/2;norm_num)
    have h2 := noise_price B hB k up false ε bar hε horizon hb
      (by change (0:ℝ≥0)<1/2;norm_num)
    have hu := measureReal_union_le (μ:=B.μ) badHi badLo
    change B.μ.real badHi≤_ at h1
    change B.μ.real badLo≤_ at h2
    linarith
  obtain ⟨good,hgm,hgp,hg⟩ := Page.certified_event B.μ (badHi∪badLo) univ
    (fun z ↦ ∀ high : Bool,
      (experiment B hB k up high ε bar hε horizon).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) horizon,
          ‖((experiment B hB k up high ε bar hε horizon).supportHistory z).state t-
            (reference k up high).state t‖<δ)
    (ε:=0) hbad (by simp) (by
      filter_upwards [noise_window B hB k up true ε bar hε horizon hb.le,
        noise_window B hB k up false ε bar hε horizon hb.le,
        physicalBrownian_good_ae
          (experiment B hB k up true ε bar hε horizon).own.data.toPhysicalNoiseData,
        physicalBrownian_good_ae
          (experiment B hB k up false ε bar hε horizon).own.data.toPhysicalNoiseData]
        with z hwh hwl hzh hzl hn _
      have hnh : z∉badHi := fun h ↦ hn (Or.inl h)
      have hnl : z∉badLo := fun h ↦ hn (Or.inr h)
      intro high
      cases high
      · exact ⟨hzl,hlo B hB ε bar hε z hzl
          (fun t ↦ (hwl hnl t).trans (min_le_right bh bl))⟩
      · exact ⟨hzh,hhi B hB ε bar hε z hzh
          (fun t ↦ (hwh hnh t).trans (min_le_left bh bl))⟩)
  exact ⟨ε,hε,good,hgm,by simpa only [sub_zero] using hgp,hg⟩

end
end MindFormal.A630EncounterLaws.Opposite
