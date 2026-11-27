import MindFormal.Example.A640Settings.GainLeading
import MindFormal.Example.A640Settings.Perturbation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology

def gainRelation (high : Bool) (t : ℝ) : ℝ :=
  mindRelation ((gainRef high).state t) 0 1

def gainValue (high : Bool) (t : ℝ) : ℝ :=
  mindValue ((gainRef high).state t) 0 0 ()

theorem gain_value_tangent : HasDerivAt (fun t ↦
    mindValue (gainExt true t) 0 0 ()-mindValue (gainExt false t) 0 0 ()) (1/4) 0 := by
  have hh := hasDerivAt_pi.mp (gain_velocity true) (.inr (.inr (.inl (0,0,()))))
  have hl := hasDerivAt_pi.mp (gain_velocity false) (.inr (.inr (.inl (0,0,()))))
  convert hh.sub hl using 1
  · rfl
  · rw [gain_initial,gain_initial,gain_high_data]
    change (1/4:ℝ)=assembledDrift {gainData with η:=![2,3]} (after 0) (focus 0)
      (initial 0).val (.inr (.inr (.inl (0,0,()))))-
      assembledDrift gainData (after 0) (focus 0) (initial 0).val (.inr (.inr (.inl (0,0,()))))
    norm_num [assembledDrift,assembledResidual,assembledPresenceRate,gain_presence,
      gain_reward,gain_response,gain_eta,initial,mindValue,mindTrace,mindActivity]

/-- The complete relation increment is smaller with faster positive-value
learning. Both native II writers, and the common time-zero bracket, are
retained in the second derivative calculation. -/
theorem gain_relation_reference_gap :
    ∃ h,0<h ∧ h<(shortHorizon:ℝ) ∧
      ∀ t∈Ioc 0 h,gainRelation true t<gainRelation false t := by
  let Rhi := modeReference 0 true (1/10) (by norm_num) (by norm_num)
  let Rlo := modeReference 0 false (1/10) (by norm_num) (by norm_num)
  let F := fun t : ℝ ↦
    mindRelation (Rlo.path.IccExtend shortHorizon.coe_nonneg t) 0 1-
      mindRelation (Rhi.path.IccExtend shortHorizon.coe_nonneg t) 0 1
  let G := fun t : ℝ ↦
    assembledDrift gainData (after 0) (focus 0) (gainExt false t) (.inl (0,1))-
      assembledDrift (gainRef true).data (after 0) (focus 0) (gainExt true t) (.inl (0,1))
  have hF : Continuous F := by unfold F mindRelation;fun_prop
  have hF0 : F 0=0 := by
    dsimp only [F,Rhi,Rlo]
    rw [mode_reference_initial,mode_reference_initial,sub_self]
  have hfg : ∀ t∈Ioo (0:ℝ) shortHorizon,HasDerivAt F (G t) t := by
    intro t ht
    have hh := hasDerivAt_pi.mp (native_derivative_interior 0 true (1/10)
      (by norm_num) (by norm_num) ht) (.inl (0,1))
    have hl := hasDerivAt_pi.mp (native_derivative_interior 0 false (1/10)
      (by norm_num) (by norm_num) ht) (.inl (0,1))
    have hehi : gainExt true t=Rhi.path.IccExtend shortHorizon.coe_nonneg t :=
      tangentExtension_nonnegative _ _ ht.1.le
    have helo : gainExt false t=Rlo.path.IccExtend shortHorizon.coe_nonneg t :=
      tangentExtension_nonnegative _ _ ht.1.le
    dsimp only [F,G]
    rw [hehi,helo]
    exact hl.sub hh
  have hg : HasDerivAt G (3/320) 0 := by
    convert gain_writer_tangent.neg using 1
    · ext t;dsimp only [G,Pi.neg_apply];ring
    · norm_num
  have hg0 : G 0=0 := by
    dsimp only [G]
    rw [gain_initial,gain_initial,gain_high_data]
    change assembledDrift gainData (after 0) (focus 0) (initial 0).val (.inl (0,1))-
      assembledDrift gainData (after 0) (focus 0) (initial 0).val (.inl (0,1))=0
    rw [sub_self]
  obtain ⟨h,hh,hhH,hgap⟩ := second_sign_positive (by change (0:ℝ)<1/2;norm_num)
    hF.continuousOn hF0 hfg hg hg0 (by norm_num)
  refine ⟨h,hh,hhH,fun t ht ↦ ?_⟩
  have hp := hgap t ht
  dsimp only [F,Rhi,Rlo] at hp
  rw [mode_reference_state _ _ _ _ _ t ⟨ht.1.le,ht.2.trans hhH.le⟩,
    mode_reference_state _ _ _ _ _ t ⟨ht.1.le,ht.2.trans hhH.le⟩] at hp
  exact sub_pos.mp hp

theorem gain_relation_positive (high : Bool) :
    ∃ h>0,∀ t∈Ioo 0 h,0 < mindRelation (gainExt high t) 0 1 := by
  have hh := hasDerivAt_pi.mp (gain_velocity high) (.inl (0,1))
  have hd : HasDerivAt (fun t ↦ mindRelation (gainExt high t) 0 1) (1/4) 0 := by
    convert hh using 1
    · rfl
    · rw [gain_initial]
      cases high <;> norm_num [assembledDrift,assembledResidual,assembledPresenceRate,
        gainData,gainRef,reference,A595Carried.InputProgram.nativeReference,mind,
        A595Carried.Source.withOutput,A595Carried.Source.withAttention,A595Carried.Source.withGain,
        smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance,
        EquationInstance.drift,canonicalPresenceData,initial,mindActivity,mindTrace,
        mindRelation,mindValue,smoothDrive,smoothMagnitude,squaredBank,after,focus,
        heldMode,focusIndex,Fin.sum_univ_succ,PageFamily.gain,Saturation.ratio,delivery_eq]
  apply positive_after_zero hd
  · rw [gain_initial];rfl
  · norm_num

theorem gain_reference_certificate :
    ∃ h,0<h ∧ h<(shortHorizon:ℝ) ∧
      gainValue false h<gainValue true h ∧
      0<gainRelation true h ∧ gainRelation true h<gainRelation false h := by
  obtain ⟨H,hH,hHH,hrel⟩ := gain_relation_reference_gap
  obtain ⟨s,hs,hval⟩ := positive_after_zero gain_value_tangent
    (by rw [gain_initial,gain_initial,sub_self]) (by norm_num)
  obtain ⟨r,hr,hpos⟩ := gain_relation_positive true
  let h := min H (min s r)/2
  have hh : 0<h := by dsimp only [h];positivity
  have hhH : h<H := by dsimp only [h];linarith [min_le_left H (min s r)]
  have hhs : h<s := by
    dsimp only [h];linarith [min_le_right H (min s r),min_le_left s r]
  have hhr : h<r := by
    dsimp only [h];linarith [min_le_right H (min s r),min_le_right s r]
  have ht : h∈Icc (0:ℝ) shortHorizon := ⟨hh.le,hhH.le.trans hHH.le⟩
  have hv := hval h ⟨hh,hhs⟩
  have hp := hpos h ⟨hh,hhr⟩
  change 0 < mindValue (gainExt true h) 0 0 ()-mindValue (gainExt false h) 0 0 () at hv
  change 0 < mindRelation (gainExt true h) 0 1 at hp
  have hehi : gainExt true h=(gainRef true).state h := extended_eq_native _ _ _ _ _ ht
  have helo : gainExt false h=(gainRef false).state h := extended_eq_native _ _ _ _ _ ht
  rw [hehi,helo] at hv
  rw [hehi] at hp
  exact ⟨h,hh,hhH.trans hHH,sub_pos.mp hv,hp,hrel h ⟨hh,hhH.le⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B)

/-- The same pair differs only in eta-plus. Its full original-noise
continuations have more positive value and a smaller positive link, jointly
with the native initial selections and the consequential returned input. -/
def GainExperimentClaim (p : ℝ) : Prop :=
  ∃ h ε : ℝ,∃ hε : 0<ε,0<h ∧ h<(shortHorizon:ℝ) ∧ ∃ good : Set Ω,
    MeasurableSet good ∧ 1-p≤B.μ.real good ∧ ∀ z∈good,
      (let S := fun high ↦
        ((experiment B hB 0 high ε (1/10) hε (by norm_num) shortHorizon).supportHistory z).state h
       mindValue (S false) 0 0 () < mindValue (S true) 0 0 () ∧
         0 < mindRelation (S true) 0 1 ∧
         mindRelation (S true) 0 1 < mindRelation (S false) 0 1) ∧
      ∀ high : Bool,
        (let G := (experiment B hB 0 high ε (1/10) hε (by norm_num) shortHorizon).supportHistory z
         ((G.native shortHorizon false).search 0).event=some (0,2) ∧
         ((G.native shortHorizon true).search 0).event=some (0,2) ∧
         ∀ t∈Ioc 0 h,G.input t=after 0 ∧ G.pulse t=focus 0)

theorem finite_gain_comparison {p : ℝ} (hp : 0<p) : GainExperimentClaim B hB p := by
  obtain ⟨h,hh,hhH,hvalue,hpos,hrel⟩ := gain_reference_certificate
  let δ := min (gainValue true h-gainValue false h)
    (min (gainRelation true h) (gainRelation false h-gainRelation true h))/8
  have hδ : 0<δ := by
    dsimp only [δ]
    exact div_pos (lt_min (sub_pos.mpr hvalue) (lt_min hpos (sub_pos.mpr hrel))) (by norm_num)
  obtain ⟨ε,hε,good,hgm,hgp,hgood⟩ := paired_settings_event B hB 0 hδ hp
    (a:=1/10) (by norm_num) (by norm_num)
  refine ⟨h,ε,hε,hh,hhH,good,hgm,hgp,fun z hz ↦ ?_⟩
  let S := fun high ↦
    ((experiment B hB 0 high ε (1/10) hε (by norm_num) shortHorizon).supportHistory z).state h
  have ht : h∈Icc (0:ℝ) shortHorizon := ⟨hh.le,hhH.le⟩
  have he (high : Bool) (c : Coord) : |S high c-(gainRef high).state h c|<δ :=
    (norm_le_pi_norm (S high-(gainRef high).state h) c).trans_lt ((hgood z hz high).2 h ht)
  have hev (high : Bool) : |mindValue (S high) 0 0 ()-gainValue high h|<δ :=
    he high (.inr (.inr (.inl (0,0,()))))
  have hew (high : Bool) : |mindRelation (S high) 0 1-gainRelation high h|<δ :=
    he high (.inl (0,1))
  have hvbound : 8*δ≤gainValue true h-gainValue false h := by
    dsimp only [δ];linarith [min_le_left (gainValue true h-gainValue false h)
      (min (gainRelation true h) (gainRelation false h-gainRelation true h))]
  have hpbound : 8*δ≤gainRelation true h := by
    dsimp only [δ];linarith [min_le_right (gainValue true h-gainValue false h)
      (min (gainRelation true h) (gainRelation false h-gainRelation true h)),
      min_le_left (gainRelation true h) (gainRelation false h-gainRelation true h)]
  have hrbound : 8*δ≤gainRelation false h-gainRelation true h := by
    dsimp only [δ];linarith [min_le_right (gainValue true h-gainValue false h)
      (min (gainRelation true h) (gainRelation false h-gainRelation true h)),
      min_le_right (gainRelation true h) (gainRelation false h-gainRelation true h)]
  constructor
  · have hvh := abs_lt.mp (hev true)
    have hvl := abs_lt.mp (hev false)
    have hwh := abs_lt.mp (hew true)
    have hwl := abs_lt.mp (hew false)
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro high
    dsimp only
    let G := (experiment B hB 0 high ε (1/10) hε (by norm_num) shortHorizon).supportHistory z
    have hi0 : G.state 0=(initial 0).val :=
      actual_initial B hB 0 high ε (1/10) hε (by norm_num) shortHorizon z
    have hr : G.reads=(mind 0 high 1 (1/10)).reads := reads_eq _ _ _ _
    refine ⟨?_,?_,fun t htt ↦ ?_⟩
    · simpa only [winner,Bool.false_eq_true,ite_false] using
        initial_events G 0 high (1/10) (by norm_num) hi0 hr shortHorizon false
    · simpa [winner,focusIndex] using
        initial_events G 0 high (1/10) (by norm_num) hi0 hr shortHorizon true
    · have htH : t∈Ioc (0:ℝ) shortHorizon := ⟨htt.1,htt.2.trans hhH.le⟩
      have ht1 : t<1 := lt_of_le_of_lt htH.2 (by change (1/2:ℝ)<1;norm_num)
      exact ⟨actual_return B hB 0 high ε (1/10) hε (by norm_num) shortHorizon
        (hgood z hz high).1 (by norm_num) htH ht1.le,
        pulse_eq G 0 high (1/10) (by norm_num) hi0 hr
          (actual_pause B hB 0 high ε (1/10) hε (by norm_num) shortHorizon z true)
          shortHorizon ⟨htt.1.le,htH.2⟩ ht1⟩

end
end MindFormal.A640Settings.Native
