import MindFormal.Chapters.Ch10.L82.NGNoiseFamily

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Complete finite reference transfer for the constructed NG1 first
refractory interval. All finite box and stream fields are derived here.
This does not supply the later mentioned-card completion races. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

theorem referenceRegular (ε : ℝ) (hε : 0 < ε) :
    PhysicalCoefficientRegularity (mind ε hε).drift :=
  canonicalPresence_regular_of_primitives _ (admission ε hε).regular
    (admission ε hε).presence_derivative_lipschitz

def referenceBound (ε : ℝ) (hε : 0 < ε) (duration : ℝ) (H : ℝ≥0) : ℝ :=
  ‖(reference ε hε 0 1 duration H).path‖

def referenceLipschitz (ε : ℝ) (hε : 0 < ε) (duration : ℝ) (H : ℝ≥0) : ℝ≥0 :=
  fullBoxLipschitz (mind ε hε).drift (referenceRegular ε hε)
    (1+ε) (referenceBound ε hε duration H+1)

theorem reference_path_bound (ε : ℝ) (hε : 0 < ε) (duration : ℝ) (H : ℝ≥0)
    (t : HorizonTime (H:ℝ)) :
    ‖(reference ε hε 0 1 duration H).path t‖ ≤ referenceBound ε hε duration H :=
  ContinuousMap.norm_coe_le_norm _ _

theorem reference_input_bound (ε : ℝ) (hε : 0 < ε) (duration : ℝ)
    (H : ℝ≥0) (hH : (H:ℝ)<1/5) (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
    ‖(reference ε hε 0 1 duration H).input t‖ ≤ 1+ε := by
  rw [reference_input ε hε 0 1 duration H t ht,
    reference_short_input ε hε H hH 0 1 duration t ht]
  exact input_norm hε.le 0 1 duration t _

variable {Ω : Type*} [MeasurableSpace Ω]

theorem quiet_drift_bound (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : (H:ℝ)<1/5) (duration : ℝ) (ω : Ω)
    (hω : let E := quietExperiment ε hε σ hσ G hG H duration
      E.own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (H:ℝ)) (s : MindState Content 2 Unit Unit)
    (hs : PhysicalMindState s)
    (hd : ‖s-(reference ε hε 0 1 duration H).path t‖ ≤ 1) :
    let E := quietExperiment ε hε σ hσ G hG H duration
    let R := reference ε hε 0 1 duration H
    ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s-
      learningForcing (mind ε hε).drift H.coe_nonneg R.input R.mode R.path t‖ ≤
        referenceLipschitz ε hε duration H*‖s-R.path t‖ := by
  dsimp only
  let R := reference ε hε 0 1 duration H
  have hi := quiet_short_input ε hε σ hσ G hG H hH duration ω hω t t.property
  have hq := quiet_short_mode ε hε σ hσ G hG H hH duration ω t t.property
  rw [← reference_input ε hε 0 1 duration H t t.property] at hi
  rw [← reference_mode ε hε 0 1 duration H t t.property] at hq
  have hsn : ‖s‖ ≤ referenceBound ε hε duration H+1 := by
    have hn := norm_le_norm_sub_add s (R.path t)
    linarith [reference_path_bound ε hε duration H t]
  have hrn : ‖R.path t‖ ≤ referenceBound ε hε duration H+1 :=
    (reference_path_bound ε hε duration H t).trans (by linarith)
  have hl := physicalDrift_box_lipschitz (mind ε hε).drift (referenceRegular ε hε)
    (U := 1+ε) (R := referenceBound ε hε duration H+1) (R.input t) (R.mode t)
    (reference_input_bound ε hε duration H hH t t.property)
    (R.input_nonnegative t t.property) (R.mode_binary t t.property)
  have hb := hl.dist_le_mul s ⟨hsn,hs.2⟩ (R.path t) ⟨hrn,(R.physical t).2⟩
  change ‖assembledDrift (quietMind ε hε σ hσ).drift _ _ s- _‖ ≤ _
  rw [quiet_drift,hi,hq]
  simpa only [learningForcing,ContinuousMap.coe_IccExtend,Set.IccExtend_val,
    dist_eq_norm,referenceLipschitz] using hb

/-- A common measurable success event is constructed from the saved
adapted-noise theorem. The only extra bounds are the positive raw allowance
and its strict, explicitly displayed finite Gronwall budget. -/
theorem quiet_reference_event (ε : ℝ) (hε : 0 < ε) (σ : ℝ) (hσ : 0 < σ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hH : (H:ℝ)<1/5) (duration b : ℝ) (hb : 0 < b)
    (hbudget : 2*b*Real.exp (2*referenceLipschitz ε hε duration H*H)<1) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 ((Fintype.card Coord:ℝ)*
        (2*Real.exp (-(b^2/(2*σ^2*H))))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        let E := quietExperiment ε hε σ hσ G hG H duration
        E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : HorizonTime (H:ℝ),
          ‖(E.supportHistory ω).state t-(reference ε hε 0 1 duration H).path t‖ ≤
            2*b*Real.exp (2*referenceLipschitz ε hε duration H*H) := by
  let E := quietExperiment ε hε σ hσ G hG H duration
  let S := E.own.data.toPhysicalNoiseData
  let stream := {ω | S.Good ω}
  have hm : MeasurableSet stream :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  have hmass : 1-(0:ℝ) ≤ E.ground.μ.real stream := by
    let := G.probability
    change 1-0 ≤ S.μ.real {ω | S.Good ω}
    rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
    change 1-0 ≤ G.μ.real univ
    simp
  have hnorm : ‖fun _ : Coord ↦ b‖=b := by
    rw [pi_norm_const,Real.norm_eq_abs,abs_of_pos hb]
  obtain ⟨good,hgm,hgs,hgp,hgood⟩ := E.full_reference_event H le_rfl
    (fun _ ↦ reference ε hε 0 1 duration H) stream (fun _ ↦ b) (fun _ ↦ σ)
    (fun _ _ ↦ 0) (d0 := 0) (L := referenceLipschitz ε hε duration H)
    (delta := 0) (clearance := 1) (fun _ ↦ hb) hm hmass
    (fun _ _ ↦ by change ‖start.val-start.val‖ ≤ 0; simp) le_rfl
    (referenceLipschitz ε hε duration H).coe_nonneg le_rfl
    (fun _ _ ↦ intervalIntegrable_const) (fun _ _ _ ↦ by simp)
    (fun ω hω t s hs hd ↦ by
      simpa only [add_zero] using quiet_drift_bound ε hε σ hσ G hG H hH duration
        ω hω t s hs hd)
    (fun _ _ _ s _ _ c ↦ quiet_loading ε hε σ hσ _ c)
    (by simpa only [zero_add,add_zero,hnorm] using hbudget)
  refine ⟨good,hgm,?_,fun ω hω ↦ ⟨(hgood ω hω).1,fun t ↦ ?_⟩⟩
  · change 1-min 1 (0+∑ c ∈ Finset.univ.filter (fun _ : Coord ↦ σ ≠ 0),
      2*Real.exp (-(b^2/(2*σ^2*H)))) ≤ G.μ.real good at hgp
    simpa [hσ.ne'] using hgp
  · simpa only [zero_add,add_zero,hnorm] using ((hgood ω hω).2.1 t).1

end
end MindFormal.Logic.L82.NG1
