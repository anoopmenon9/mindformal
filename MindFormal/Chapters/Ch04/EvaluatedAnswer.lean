import MindFormal.Chapters.Ch04.NativeAnswers
import MindFormal.Chapters.Ch20.CaptureBounds
import MindFormal.Run.RestartedActivity
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- EW15: the printed two-sided pool threshold reverses both targets.
The inverse is used only at its declared positive-range point. All raw
input besides the retained cue link and all remaining pool support stay. -/
theorem examination_retained_link_targets
    {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (wrong correct cue : Fin N)
    {a B Jr Plo Phi zw zr eps rinv : ℝ}
    (h_distinct : wrong ≠ correct) (ha : 0 < a)
    (h_x : a ≤ mindActivity s cue)
    (h_rest : B ≤ otherInput d u q s wrong cue)
    (h_correct : assembledInputs d u q s correct ≤ Jr)
    (h_pool : Plo ≤ d.activity.σ+
      ∑ k ∈ (Finset.univ.erase wrong).erase correct,assembledInputs d u q s k ∧
      d.activity.σ+(∑ k ∈ (Finset.univ.erase wrong).erase correct,assembledInputs d u q s k) ≤ Phi)
    (h_wrong_branch : 0 < d.activity.g+zw+eps ∧ d.activity.g+zw+eps < 1)
    (h_correct_branch : 0 < d.activity.g+zr-eps ∧ d.activity.g+zr-eps < 1)
    (h_z : 0 < zw+eps ∧ 0 < zr-eps)
    (h_inverse_pos : 0 < rinv)
    (h_inverse : d.transform.ψ rinv =
      max ((d.activity.g+zw+eps)/(1-(d.activity.g+zw+eps))*(Phi+Jr))
        ((1-(d.activity.g+zr-eps))/(d.activity.g+zr-eps)*Jr-Plo))
    (h_link : max 0 ((rinv-B)/a) < mindRelation s wrong cue) :
    zw+eps < normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) wrong ∧
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) correct < zr-eps := by
  let Jw := assembledInputs d u q s wrong
  let Jc := assembledInputs d u q s correct
  let Po := d.activity.σ+∑ k ∈ (Finset.univ.erase wrong).erase correct,assembledInputs d u q s k
  let tw := d.activity.g+zw+eps
  let tr := d.activity.g+zr-eps
  have hpool : pool d.activity.σ (assembledInputs d u q s) = Jw+Jc+Po := by
    unfold pool Jw Jc Po
    have hc : correct ∈ Finset.univ.erase wrong := Finset.mem_erase.mpr ⟨h_distinct.symm,Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ wrong),← Finset.add_sum_erase _ _ hc]
    ring
  have hp := pool_pos d.activity.σ (assembledInputs d u q s) d.activity.σ_pos
    (fun _ ↦ d.transform.nonneg _)
  have hW : 0 < mindRelation s wrong cue := lt_of_le_of_lt (le_max_left _ _) h_link
  have hw := lt_of_le_of_lt (le_max_right _ _) h_link
  have hraw : rinv < mindRelation s wrong cue*mindActivity s cue+otherInput d u q s wrong cue := by
    have hh := (div_lt_iff₀ ha).mp hw
    have hx := mul_le_mul_of_nonneg_left h_x hW.le
    nlinarith
  have hj : max (tw/(1-tw)*(Phi+Jr)) ((1-tr)/tr*Jr-Plo) < Jw := by
    rw [← h_inverse]
    change d.transform.ψ rinv < assembledInputs d u q s wrong
    rw [assembledInputs_split d u q s wrong cue]
    exact d.transform.increasing h_inverse_pos (h_inverse_pos.trans hraw) hraw
  have h1 := lt_of_le_of_lt (le_max_left _ _) hj
  have h2 := lt_of_le_of_lt (le_max_right _ _) hj
  have htw : 0 < tw ∧ tw < 1 := h_wrong_branch
  have htr : 0 < tr ∧ tr < 1 := h_correct_branch
  have hfirst : tw*(Phi+Jr) < Jw*(1-tw) := by
    have hh : tw*(Phi+Jr)/(1-tw) < Jw := by simpa only [div_mul_eq_mul_div] using h1
    exact (div_lt_iff₀ (by linarith : 0 < 1-tw)).mp hh
  have hsecond : (1-tr)*Jr < (Jw+Plo)*tr := by
    have hh : (1-tr)*Jr/tr < Jw+Plo := by
      rw [← div_mul_eq_mul_div]
      linarith
    exact (div_lt_iff₀ htr.1).mp hh
  have hpo : Plo ≤ Po ∧ Po ≤ Phi := h_pool
  have hjc : Jc ≤ Jr := h_correct
  have hww : tw*(Jw+Jc+Po) < Jw := by
    have hc := mul_le_mul_of_nonneg_left hjc htw.1.le
    have hpo' := mul_le_mul_of_nonneg_left hpo.2 htw.1.le
    nlinarith
  have hcc : Jc < tr*(Jw+Jc+Po) := by
    have hc := mul_le_mul_of_nonneg_left hjc (show 0 ≤ 1-tr by linarith)
    have hpo' := mul_le_mul_of_nonneg_left hpo.1 htr.1.le
    nlinarith
  constructor
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    change zw+eps < Jw/pool d.activity.σ (assembledInputs d u q s)-d.activity.g
    have hh : tw < Jw/pool d.activity.σ (assembledInputs d u q s) := by
      rw [lt_div_iff₀ hp,hpool]
      exact hww
    dsimp only [tw] at hh
    linarith
  · apply max_lt _ h_z.2
    change Jc/pool d.activity.σ (assembledInputs d u q s)-d.activity.g < zr-eps
    have hh : Jc/pool d.activity.σ (assembledInputs d u q s) < tr := by
      rw [div_lt_iff₀ hp,hpool]
      exact hcc
    dsimp only [tr] at hh
    linarith

/-- EW17 after any actual cut: common-origin noise costs exactly twice
its excursion. The actual target and reflection are retained. -/
theorem examination_activity_lower_from
    {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t c x0 b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hstart : x0 ≤ G.x a i)
    (h_target : ∀ s ∈ Icc a t, c ≤ G.target i s)
    (h_noise : ∀ s ∈ Icc a t, |G.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    referenceActivity G.data.activity.ν c x0 (t-a)-2*b ≤ G.x t i := by
  let ν := G.data.activity.ν
  let y : ℝ → ℝ := fun s ↦ referenceActivity ν c x0 (s-a)
  let D : ℝ → ℝ := fun s ↦ ν*(c-y s)-ν*(G.target i s-G.x s i)
  have hyd (s : ℝ) : HasDerivAt y (ν*(c-y s)) s := by
    simpa only [Function.comp_def,mul_one,id_eq,y] using
      (referenceActivity_solves ν c x0 (s-a)).comp s ((hasDerivAt_id s).sub_const a)
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hyd s).continuousAt
  have hxc : Continuous (fun s ↦ G.x s i) :=
    by simpa only [PhysicalGlobalData.x,mindActivity,Function.comp_def] using
      (continuous_apply (.inr (.inl i))).comp G.state.continuous
  have hint (r : ℝ) (hr : a ≤ r) (hrt : r ≤ t) :
      IntervalIntegrable (fun s ↦ ν*(G.target i s-G.x s i)) volume r t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) (ha.trans hr) hrt
  have hyint (r : ℝ) : IntervalIntegrable (fun s ↦ ν*(c-y s)) volume r t :=
    (continuous_const.mul (continuous_const.sub hyc)).intervalIntegrable _ _
  have hbar := barrier_upper_le hat (fun s ↦ y s-G.x s i) D (fun _ ↦ 0)
    (fun s ↦ -G.driver s.toNNReal (.inr (.inl i)))
    (hyc.sub hxc).continuousOn ((hyint a).sub (hint a le_rfl hat))
    intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ by simpa only [abs_neg] using h_noise s hs)
    (fun r hr _ ↦ by
      have hx := G.activity_increment i (ha.trans hr.1) hr.2
      have hy := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hyd s)
        (hyint r)).symm
      have hp := (physicalGlobal_reflection_field G i).2.2.1
        (mem_Ici.mpr (ha.trans hr.1)) (mem_Ici.mpr (ha.trans hat)) hr.2
      have hd : (∫ s in r..t, D s) = (∫ s in r..t, ν*(c-y s))-
          ∫ s in r..t, ν*(G.target i s-G.x s i) :=
        intervalIntegral.integral_sub (hyint r) (hint r hr.1 hr.2)
      rw [hd]
      change G.x t i-G.x r i = (∫ s in r..t,ν*(G.target i s-G.x s i))+
        (G.driver t.toNNReal (.inr (.inl i))-G.driver r.toNNReal (.inr (.inl i)))+
          (G.realPush t i-G.realPush r i) at hx
      linarith)
    (fun s hs hpos ↦ by
      have hc := h_target s hs
      have hn : 0 < ν := G.data.activity.ν_pos
      dsimp only [D]
      nlinarith)
    (by simpa only [y,sub_self,referenceActivity_zero,sub_nonpos] using hstart)
  simp only [intervalIntegral.integral_zero,zero_add] at hbar
  change y t-2*b ≤ G.x t i
  linarith

/-- EW16's logarithm is a sufficient duration for the separately retained
link bound, not an asserted exact crossing time. -/
theorem examination_retained_link_duration {Wstar chi Gamma need ell tex : ℝ}
    (hchi : 0 < chi) (hGamma : 0 < Gamma)
    (h_duration : Real.log (max 1 ((need+ell-Wstar)/chi))/Gamma < tex) :
    need < Wstar+chi*Real.exp (Gamma*tex)-ell := by
  have hm : 0 < max 1 ((need+ell-Wstar)/chi) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : max 1 ((need+ell-Wstar)/chi) < Real.exp (Gamma*tex) := by
    apply (Real.log_lt_iff_lt_exp hm).mp
    nlinarith [(div_lt_iff₀ hGamma).mp h_duration]
  have hh := lt_of_le_of_lt (le_max_right 1 ((need+ell-Wstar)/chi)) he
  have hh' := (div_lt_iff₀ hchi).mp hh
  linarith

/-- EW17's affine wrong score reaches threshold by the logarithmic
deadline after any nonnegative search start. No held actual target,
constant loading or previously derived release is assumed. -/
theorem examination_affine_answer_deadline
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (wrong : Fin N)
    (chi : Fin n → T → ℝ) {a t Tmin x0 z b Vlow : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t)
    (h_shape : ∀ s ∈ Icc a t,
      (E.supportHistory ω).reads.output (physicalReadState wrong ((E.supportHistory ω).realPath s)) =
        (E.supportHistory ω).x s wrong+
          ∑ c,∑ r,chi c r*mindValue ((E.supportHistory ω).state s) wrong c r)
    (h_value : ∀ s ∈ Icc a t, Vlow ≤
      ∑ c,∑ r,chi c r*mindValue ((E.supportHistory ω).state s) wrong c r)
    (h_z : z = (E.supportHistory ω).reads.actionBar-Vlow)
    (h_start : x0 ≤ (E.supportHistory ω).x a wrong)
    (h_initial : x0 < z+2*b) (h_gap : z+2*b < Tmin)
    (h_target : ∀ s ∈ Icc a t, Tmin ≤ (E.supportHistory ω).target wrong s)
    (h_noise : ∀ s ∈ Icc a t, |(E.supportHistory ω).driver s.toNNReal (.inr (.inl wrong))| ≤ b)
    (h_deadline : Real.log ((Tmin-x0)/(Tmin-z-2*b))/(E.mind.activity.ν) < t-a) :
    (E.supportHistory ω).reads.actionBar <
      (E.supportHistory ω).reads.output (physicalReadState wrong ((E.supportHistory ω).realPath t)) := by
  have hl := examination_activity_lower_from (E.supportHistory ω) wrong ha hat h_start h_target h_noise
  have he := (Capture.exponential_deadline (by linarith : 0 < Tmin-x0)
    (by linarith : 0 < Tmin-z-2*b) E.mind.activity.ν_pos).mpr h_deadline
  have hv := h_value t ⟨hat,le_rfl⟩
  rw [h_shape t ⟨hat,le_rfl⟩]
  change Tmin+(x0-Tmin)*Real.exp (-E.mind.activity.ν*(t-a))-2*b ≤ _ at hl
  linarith

/- EW17's rival bill uses the original common-origin allowance throughout
the search and pays four times it in the restarted upper comparison. -/
theorem examination_affine_rival_exclusion
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (rival : Fin N)
    (chi : Fin n → T → ℝ) {a t Tplus x0 Vplus b : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (hTplus : 0 ≤ Tplus)
    (h_shape : (E.supportHistory ω).reads.output
      (physicalReadState rival ((E.supportHistory ω).realPath t)) =
      (E.supportHistory ω).x t rival+
        ∑ c,∑ r,chi c r*mindValue ((E.supportHistory ω).state t) rival c r)
    (h_value : (∑ c,∑ r,chi c r*mindValue ((E.supportHistory ω).state t) rival c r) ≤ Vplus)
    (h_start : (E.supportHistory ω).x a rival ≤ x0)
    (h_target : ∀ s ∈ Ioc a t, (E.supportHistory ω).target rival s ≤ Tplus)
    (h_noise : ∀ s ∈ Icc a t, |(E.supportHistory ω).driver s.toNNReal (.inr (.inl rival))| ≤ b)
    (h_margin : max x0 Tplus+4*b < (E.supportHistory ω).reads.actionBar-Vplus) :
    (E.supportHistory ω).reads.output
      (physicalReadState rival ((E.supportHistory ω).realPath t)) <
        (E.supportHistory ω).reads.actionBar := by
  let G := E.supportHistory ω
  have hb : 0 ≤ b := (abs_nonneg _).trans (h_noise a ⟨le_rfl,hat⟩)
  have hn (s : ℝ) (hs : s ∈ Icc a t) :
      |G.driver s.toNNReal (.inr (.inl rival))-G.driver a.toNNReal (.inr (.inl rival))| ≤ 2*b := by
    exact (abs_sub _ _).trans (by linarith [h_noise s hs,h_noise a ⟨le_rfl,hat⟩])
  have hu := (G.activity_from_bounds rival ha hat le_rfl hTplus hTplus (by linarith : 0 ≤ 2*b)
    (fun s hs ↦ ⟨(G.target_bounds rival s).1,h_target s hs⟩) hn).2
  change G.x t rival ≤ referenceActivity G.data.activity.ν Tplus (G.x a rival) (t-a)+2*(2*b) at hu
  have hm := referenceActivity_start_mono (ν := G.data.activity.ν) (c := Tplus)
    (t := t-a) h_start
  have he : 0 ≤ Real.exp (-G.data.activity.ν*(t-a)) ∧
      Real.exp (-G.data.activity.ν*(t-a)) ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by have := G.data.activity.ν_pos; nlinarith)⟩
  have hc : referenceActivity G.data.activity.ν Tplus x0 (t-a) ≤ max x0 Tplus := by
    unfold referenceActivity
    nlinarith [le_max_left x0 Tplus,le_max_right x0 Tplus]
  dsimp only [G] at hu hc
  rw [h_shape]
  linarith

end
end MindFormal
