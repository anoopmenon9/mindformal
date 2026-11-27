import MindFormal.Example.A695LogicPaper.TC7SmallGainMind
import MindFormal.Chapters.Ch04.OmissionTests.Derivatives

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests
open scoped BigOperators

/-- A strict interior time on the exact full-writer examination reference. -/
def smallInterior : MindState (Fin 6) 1 Unit Unit :=
  tc7State writeGain (1/2) tc7Levels examinationDrives retainedPerturbation (1/2)

def smallShare (i : Fin 6) : ℝ := (tc7Levels i+1/100)*(25/13)

def smallActivitySelf : ℝ :=
  (mindRelation smallInterior 0 0*(25/13)-
    smallShare 0*(∑ i,mindRelation smallInterior i 0))/(25/13)^2

def smallActivityLink : ℝ := tc7Levels 2*((25/13)-smallShare 0)/(25/13)^2

def smallWriterCross : ℝ := (writeGain : ℝ)*
  ((1/2)*(tc7Levels 2-mindRelation smallInterior 0 2)-
    (1/2)*tc7Levels 2*mindRelation smallInterior 0 0)

theorem smallActivityLink_nonneg : 0 ≤ smallActivityLink := by
  norm_num [smallActivityLink,smallShare,tc7Levels]

variable {ν lam : ℚ} (hν : 0<ν) (hlam : 0<lam) (ε : ℝ) (hε : 0<ε) (noise : ℝ)

/-- Every raw input includes its entire signed row, focus and shared residue. -/
theorem small_interior_raw (i : Fin 6) :
    rawInput (fun k ↦ (smallInstance hν hlam ε hε noise).drift.drive 0
      (heldMode (some 0) k) (mindValue smallInterior k))
      (fun k ↦ (smallInstance hν hlam ε hε noise).drift.residue (mindTrace smallInterior k))
      (mindRelation smallInterior) (mindActivity smallInterior) i=smallShare i/ε := by
  have hd : (fun k ↦ (smallInstance hν hlam ε hε noise).drift.drive 0
      (heldMode (some 0) k) (mindValue smallInterior k))=examinationDrives := by
    funext k
    simp [smallInstance,EquationInstance.drift,smallData,omissionData,RationalMind.toInstance,
      examinationDrives,heldMode,eq_comm]
  have hr : (fun k ↦ (smallInstance hν hlam ε hε noise).drift.residue
      (mindTrace smallInterior k))=
      tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives := by
    funext k
    exact (controlledResidue_spec ε).2.2.1 k
  rw [hd,hr]
  change rawInput examinationDrives
    (tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels examinationDrives)
    (fun k ↦ compensatedRow writeGain (1/2) tc7Levels (examinationDrives k) (tc7Levels k)
      (retainedPerturbation k) (1/2)) tc7Levels i=_
  rw [tc7_raw_input _ _ _ _ _ _ _ _ retainedPerturbation_cancels]
  norm_num [smallShare,tc7Levels,Fin.sum_univ_succ]
  field_simp

/-- The four actual derivatives for the constructed small-gain family. -/
theorem small_interior_derivatives :
    let d := (smallInstance hν hlam ε hε noise).drift
    let q := heldMode (some (0 : Fin 6))
    deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection smallInterior 0 x)
      (.inr (.inl 0))) (tc7Levels 0)=(ν : ℝ)*(ε*smallActivitySelf-1) ∧
    deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection smallInterior 0 2 w)
      (.inr (.inl 0))) (mindRelation smallInterior 0 2)=(ν : ℝ)*ε*smallActivityLink ∧
    deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection smallInterior 0 x)
      (.inl (0,2))) (tc7Levels 0)=smallWriterCross ∧
    deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection smallInterior 0 2 w)
      (.inl (0,2))) (mindRelation smallInterior 0 2)=-((writeGain : ℝ)*(79/1250)) := by
  intro d q
  have hJ (i : Fin 6) : ε*(smallShare i/ε)=smallShare i := by field_simp
  have hP : pool d.activity.σ (fun i ↦ ε*(smallShare i/ε))=(25/13 : ℝ) := by
    simp only [hJ]
    change pool (↑(1 : ℚ)) smallShare=_
    norm_num [pool,smallShare,tc7Levels,Fin.sum_univ_succ]
  have hI (i : Fin 6) : 0<smallShare i/ε := by
    have hx := tc7Levels_properties.1 i
    unfold smallShare
    positivity
  have hbranch : d.activity.g<ε*(smallShare 0/ε)/
      pool d.activity.σ (fun i ↦ ε*(smallShare i/ε)) := by
    rw [hJ,hP]
    norm_num [d,smallInstance,EquationInstance.drift,smallData,omissionData,
      RationalMind.toInstance,smallShare,tc7Levels]
  have hgain : ∀ z,d.gain z=(writeGain : ℝ) := by
    intro z
    simp [d,smallInstance,EquationInstance.drift,smallData,omissionData,RationalMind.toInstance]
  have hself := tc7_activity_self_derivative d 0 q smallInterior 0 ε hε rfl
    (fun i ↦ smallShare i/ε) (small_interior_raw hν hlam ε hε noise) hI
    (by rw [hP]; norm_num) hbranch
  have hlink := tc7_activity_link_derivative d 0 q smallInterior 0 2 ε hε rfl
    (fun i ↦ smallShare i/ε) (small_interior_raw hν hlam ε hε noise) hI
    (by rw [hP]; norm_num) hbranch
  have hcross := tc7_writer_activity_derivative d 0 q smallInterior 0 2 writeGain hgain
  have hloss := (examination_writer_link_derivative d 0 q smallInterior 0 2).2
  have hact : mindActivity smallInterior=tc7Levels := rfl
  have hβ : d.β=(1/2 : ℝ) := by
    norm_num [d,smallInstance,EquationInstance.drift,smallData,omissionData,RationalMind.toInstance]
  have hpr : d.presence (mindTrace smallInterior 2)=tc7Levels 2 := by
    simp [d,smallInstance,EquationInstance.drift,smallData,omissionData,RationalMind.toInstance,
      smallInterior,tc7State,mindTrace]
  rw [hact] at hself hlink hcross hloss
  rw [hβ,hpr] at hcross hloss
  refine ⟨?_,?_,?_,?_⟩
  · rw [hself.deriv,hP,hJ]
    change (ν : ℝ)*(ε*(mindRelation smallInterior 0 0*(25/13)-
      smallShare 0*(∑ j,mindRelation smallInterior j 0))/(25/13)^2-1)=_
    unfold smallActivitySelf
    ring
  · rw [hlink.deriv,hP,hJ]
    change (ν : ℝ)*(ε*tc7Levels 2*((25/13)-smallShare 0)/(25/13)^2)=_
    unfold smallActivityLink
    ring
  · rw [hcross.deriv]
    unfold smallWriterCross
    ring
  · rw [hloss.deriv]
    simp only [currentGain,hgain]
    norm_num [tc7Levels,writeGain]

/-- No choice of valid supercritical lower bounds can pass TC1 on an
enclosure containing this point. The conclusion is uniform in the later
activity and trace rate choices. It is a derivative obstruction, not yet
the response reversal required by 04.33.3. -/
theorem small_no_supercritical_test :
    ∃ ε0>0,∀ ε,∀ he : ε∈Ioc (0 : ℝ) ε0,∀ ν lam : ℚ,∀ hν : 0<ν,∀ hlam : 0<lam,
      ∀ noise : ℝ,∀ μ1 μ2 γ1 γ2 : ℝ,
      let d := (smallInstance hν hlam ε he.1 noise).drift
      let q := heldMode (some (0 : Fin 6))
      0<γ1 → 0<γ2 →
      -μ1 ≤ deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection smallInterior 0 x)
        (.inr (.inl 0))) (tc7Levels 0) →
      γ1 ≤ deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection smallInterior 0 2 w)
        (.inr (.inl 0))) (mindRelation smallInterior 0 2) →
      γ2 ≤ deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection smallInterior 0 x)
        (.inl (0,2))) (tc7Levels 0) →
      -μ2 ≤ deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection smallInterior 0 2 w)
        (.inl (0,2))) (mindRelation smallInterior 0 2) → ¬μ1*μ2<γ1*γ2 := by
  obtain ⟨ε0,h0,ho⟩ := tc7_small_transform_obstruction smallActivitySelf smallActivityLink
    smallWriterCross ((writeGain : ℝ)*(79/1250)) smallActivityLink_nonneg (by norm_num [writeGain])
  refine ⟨ε0,h0,?_⟩
  intro ε he ν lam hν hlam noise μ1 μ2 γ1 γ2 d q hγ1 hγ2 hx hw hcx hcw
  have hd := small_interior_derivatives hν hlam ε he.1 noise
  change _ ∧ _ ∧ _ ∧ _ at hd
  rw [hd.1] at hx
  rw [hd.2.1] at hw
  rw [hd.2.2.1] at hcx
  rw [hd.2.2.2] at hcw
  exact ho ε he ν (by exact_mod_cast hν) μ1 μ2 γ1 γ2 hγ1 hγ2 hx hw hcx hcw

end
end MindFormal.A695LogicPaper.TC7
