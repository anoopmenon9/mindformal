import MindFormal.Chapters.Ch04.OmissionTests.Derivatives
import MindFormal.Example.OmissionTests.TC7Mind

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The impossible TC1 test at an interior point of the admitted TC7
examination. All four derivatives are the actual assembled derivatives. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set
open scoped BigOperators

def tc7Interior : MindState (Fin 6) 1 Unit Unit :=
  tc7State 1 (1/2) tc7Levels tc7Drives tc7Perturbation (1/2)

def tc7Share (i : Fin 6) : ℝ := (tc7Levels i+1/100)*(25/13)

def tc7ActivitySelf : ℝ :=
  (mindRelation tc7Interior 0 0*(25/13)-tc7Share 0*(∑ i,mindRelation tc7Interior i 0))/(25/13)^2

def tc7ActivityLink : ℝ := tc7Levels 2*((25/13)-tc7Share 0)/(25/13)^2

def tc7WriterCross : ℝ :=
  (1/2)*(tc7Levels 2-mindRelation tc7Interior 0 2)-
    (1/2)*tc7Levels 2*mindRelation tc7Interior 0 0

theorem tc7ActivityLink_nonneg : 0 ≤ tc7ActivityLink := by
  norm_num [tc7ActivityLink,tc7Share,tc7Levels]

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε) (noise : ℝ)

/-- The actual primitive inputs at the interior point are the source's
positive prescribed pool shares, divided by the transform scale. -/
theorem tc7_interior_raw (i : Fin 6) :
    rawInput (fun k ↦ (tc7Instance hν hlam ε hε noise).drift.drive 0
      (heldMode (some 0) k) (mindValue tc7Interior k))
      (fun k ↦ (tc7Instance hν hlam ε hε noise).drift.residue (mindTrace tc7Interior k))
      (mindRelation tc7Interior) (mindActivity tc7Interior) i = tc7Share i/ε := by
  have hd : (fun k ↦ (tc7Instance hν hlam ε hε noise).drift.drive 0
      (heldMode (some 0) k) (mindValue tc7Interior k)) = tc7Drives := by
    funext k
    simp [tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance,
      tc7Drives,heldMode,eq_comm]
  have hr : (fun k ↦ (tc7Instance hν hlam ε hε noise).drift.residue (mindTrace tc7Interior k)) =
      tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels tc7Drives := by
    funext k
    exact (tc7Residue_spec ε).2.2.1 k
  rw [hd,hr]
  change rawInput tc7Drives (tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels tc7Drives)
    (fun i ↦ compensatedRow 1 (1/2) tc7Levels (tc7Drives i) (tc7Levels i)
      (tc7Perturbation i) (1/2)) tc7Levels i = _
  rw [tc7_raw_input _ _ _ _ _ _ _ _ tc7Perturbation_cancels]
  norm_num [tc7Share,tc7Levels,Fin.sum_univ_succ]
  field_simp

/-- All four actual partials, including the full outgoing column and pool,
are computed rather than supplied to the product comparison. -/
theorem tc7_interior_derivatives :
    let d := (tc7Instance hν hlam ε hε noise).drift
    let q := heldMode (some (0:Fin 6))
    deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection tc7Interior 0 x)
      (.inr (.inl 0))) (tc7Levels 0) = (ν:ℝ)*(ε*tc7ActivitySelf-1) ∧
    deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection tc7Interior 0 2 w)
      (.inr (.inl 0))) (mindRelation tc7Interior 0 2) = (ν:ℝ)*ε*tc7ActivityLink ∧
    deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection tc7Interior 0 x)
      (.inl (0,2))) (tc7Levels 0) = tc7WriterCross ∧
    deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection tc7Interior 0 2 w)
      (.inl (0,2))) (mindRelation tc7Interior 0 2) = -(79/1250:ℝ) := by
  intro d q
  have hJ (i : Fin 6) : ε*(tc7Share i/ε) = tc7Share i := by
    field_simp
  have hP : pool d.activity.σ (fun i ↦ ε*(tc7Share i/ε)) = (25/13:ℝ) := by
    simp only [hJ]
    change pool (↑(1:ℚ)) tc7Share = _
    norm_num [pool,tc7Share,tc7Levels,Fin.sum_univ_succ]
  have hI (i : Fin 6) : 0 < tc7Share i/ε := by
    have hx := tc7Levels_properties.1 i
    unfold tc7Share
    positivity
  have hbranch : d.activity.g < ε*(tc7Share 0/ε)/pool d.activity.σ
      (fun i ↦ ε*(tc7Share i/ε)) := by
    rw [hJ,hP]
    norm_num [d,tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance,
      tc7Share,tc7Levels]
  have hgain : ∀ z, d.gain z = 1 := by
    intro z
    simp [d,tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance]
  have hself := tc7_activity_self_derivative d 0 q tc7Interior 0 ε hε rfl
    (fun i ↦ tc7Share i/ε) (tc7_interior_raw hν hlam ε hε noise) hI
    (by rw [hP]; norm_num) hbranch
  have hlink := tc7_activity_link_derivative d 0 q tc7Interior 0 2 ε hε rfl
    (fun i ↦ tc7Share i/ε) (tc7_interior_raw hν hlam ε hε noise) hI
    (by rw [hP]; norm_num) hbranch
  have hcross := tc7_writer_activity_derivative d 0 q tc7Interior 0 2 1 hgain
  have hloss := (examination_writer_link_derivative d 0 q tc7Interior 0 2).2
  have hact : mindActivity tc7Interior = tc7Levels := rfl
  have hβ : d.β = (1/2:ℝ) := by
    norm_num [d,tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance]
  have hpr : d.presence (mindTrace tc7Interior 2) = tc7Levels 2 := by
    simp [d,tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance,
      tc7Interior,tc7State,mindTrace]
  rw [hact] at hself hlink hcross hloss
  rw [hβ,hpr] at hcross hloss
  refine ⟨?_,?_,?_,?_⟩
  · rw [hself.deriv,hP,hJ]
    change (ν:ℝ)*(ε*(mindRelation tc7Interior 0 0*(25/13)-
      tc7Share 0*(∑ j,mindRelation tc7Interior j 0))/(25/13)^2-1) = _
    unfold tc7ActivitySelf
    ring
  · rw [hlink.deriv,hP,hJ]
    change (ν:ℝ)*(ε*tc7Levels 2*((25/13)-tc7Share 0)/(25/13)^2) = _
    unfold tc7ActivityLink
    ring
  · rw [hcross.deriv]
    norm_num [tc7WriterCross]
  · rw [hloss.deriv]
    simp only [currentGain,hgain]
    norm_num [tc7Levels]

/-- Some positive transform scales defeat every valid TC1 product test
for every subsequent positive choice of activity and trace rates. The
obstruction is witnessed at the interior reference state, so an enclosure
containing that state cannot obtain TC1 by tightening its derivative bounds. -/
theorem tc7_no_supercritical_test :
    ∃ ε0 > 0, ∀ ε, ∀ he : ε ∈ Ioc (0:ℝ) ε0, ∀ ν lam : ℚ, ∀ hν : 0 < ν, ∀ hlam : 0 < lam,
      ∀ noise : ℝ, ∀ μ1 μ2 γ1 γ2 : ℝ,
      let d := (tc7Instance hν hlam ε he.1 noise).drift
      let q := heldMode (some (0:Fin 6))
      0 < γ1 → 0 < γ2 →
      -μ1 ≤ deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection tc7Interior 0 x)
        (.inr (.inl 0))) (tc7Levels 0) →
      γ1 ≤ deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection tc7Interior 0 2 w)
        (.inr (.inl 0))) (mindRelation tc7Interior 0 2) →
      γ2 ≤ deriv (fun x ↦ assembledDrift d 0 q (examinationActivitySection tc7Interior 0 x)
        (.inl (0,2))) (tc7Levels 0) →
      -μ2 ≤ deriv (fun w ↦ assembledDrift d 0 q (examinationRelationSection tc7Interior 0 2 w)
        (.inl (0,2))) (mindRelation tc7Interior 0 2) → ¬ μ1*μ2 < γ1*γ2 := by
  obtain ⟨ε0,h0,ho⟩ := tc7_small_transform_obstruction tc7ActivitySelf tc7ActivityLink
    tc7WriterCross (79/1250) tc7ActivityLink_nonneg (by norm_num)
  refine ⟨ε0,h0,?_⟩
  intro ε he ν lam hν hlam noise μ1 μ2 γ1 γ2 d q hγ1 hγ2 hx hw hcx hcw
  have hd := tc7_interior_derivatives hν hlam ε he.1 noise
  change _ ∧ _ ∧ _ ∧ _ at hd
  rw [hd.1] at hx
  rw [hd.2.1] at hw
  rw [hd.2.2.1] at hcx
  rw [hd.2.2.2] at hcw
  exact ho ε he ν (by exact_mod_cast hν) μ1 μ2 γ1 γ2 hγ1 hγ2 hx hw hcx hcw

end
end MindFormal.OmissionTests
